import OMAReductions.R_oeis_a121571_R1_H2_R1
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Eval
import Mathlib.Data.Nat.ModEq
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic
-- Step oeis-a121571.R1.H2.R1.H3: hypothesis H3 of reduction oeis-a121571.R1.H2.R1
-- adapted from proofs/oeis-a121571.R1.H2.lean by @psufka: its window development, unchanged, minus its own
-- copies of the hypotheses H1-H3 and its main (the reduction import supplies those), plus one line of transfer.
-- Credit: @psufka for the mathematics; @theopavlove for this wrapper.


/-!

The infinite assertion reduces to three finite claims with explicit endpoints.
First, a consecutive interval of length 827^4 can be represented using primes
at most 823. For primes above 823 a chain of 225 Lucas certificates supplies
enough earlier fourth powers to double or overlap that interval. Above 2^65
an elementary dyadic bound for primes gives the same extension indefinitely.

Two disjoint finite checks reach down to the last proposed exception. In eight
residue classes there is a choice between cardinalities k and k+65, because
3^4-2^4=65 and the same exchange works after adding 5^4. Describing those
cases in the quotient by 240 gives four shorter windows. Outside the windows
the last finite check concerns only primes at most 827.

Original conjecture: https://oeis.org/A121571.
-/

namespace OMA.R_oeis_a121571_R1_H2_R1

open Finset
open OMA.S_oeis_a121571 (Rep)

private theorem join_early {S : Finset ℕ} (pr : ∀ p ∈ S, p.Prime ∧ 7 ≤ p)
    {e : ℕ} (he : e=16 ∨ e=81 ∨ e=641 ∨ e=706) : Rep ((∑ p ∈ S,p^4)+e) := by
  obtain ⟨T,ht,wt⟩ : ∃ T ⊆ ({2,3,5} : Finset ℕ), (∑ p ∈ T,p^4)=e := by
    rcases he with rfl | rfl | rfl | rfl
    · exact ⟨{2},by decide,by decide⟩
    · exact ⟨{3},by decide,by decide⟩
    · exact ⟨{2,5},by decide,by decide⟩
    · exact ⟨{3,5},by decide,by decide⟩
  have small : ({2,3,5} : Finset ℕ) ⊆ (5 : ℕ).primesLE := by decide
  have separate : Disjoint S T := Finset.disjoint_left.mpr fun p hp hp' => by
    have h := (pr p hp).2
    have h' := Nat.le_of_mem_primesLE (small (ht hp'))
    omega
  refine ⟨S ∪ T, ?_, ?_⟩
  · intro p hp
    rcases Finset.mem_union.mp hp with h | h
    · exact (pr p h).1
    · exact Nat.prime_of_mem_primesLE (small (ht h))
  · rw [Finset.sum_union separate,wt]

private theorem bounded_window (windows : ∀ k q : ℕ, 5 ≤ k → k ≤ 8 → (if k ≤ 6 then 1417710522 else 1417710521) ≤ q →
    q ≤ (if k=5 then 1528486176 else if k=6 then 1659379393 else if k=7 then 1803159181 else 1949626369) →
    ∃ s : Finset ℕ, (∀ p ∈ s,p.Prime ∧ 7 ≤ p) ∧ (s.card=k ∨ s.card=k+65) ∧
       (∑ p ∈ s,p^4)=240*q+s.card) (m : ℕ) (hit : ∃ k q e : ℕ, 5 ≤ k ∧ k ≤ 8 ∧ (e=81 ∨ e=706) ∧
      (if k ≤ 6 then 1417710522 else 1417710521) ≤ q ∧ q ≤ (if k=5 then 1528486176 else if k=6 then 1659379393 else if k=7 then 1803159181 else 1949626369) ∧ m=240*q+k+e) : Rep m := by
  obtain ⟨k,q,e,lo,hi,choice,ql,qh,rfl⟩ := hit
  obtain ⟨S,pr,card,eq⟩ := windows k q lo hi ql qh
  rcases card with card | card
  · have h := join_early pr (e := e) (by omega)
    rwa [eq,card] at h
  · have h := join_early pr (e := e-65) (by omega)
    rw [eq,card] at h
    have switch : 240*q+(k+65)+(e-65)=240*q+k+e := by omega
    rwa [switch] at h


private theorem fourth_lcm_bound {n : ℕ} (hn : n ≠ 0) :
    Nat.lcmUpto n ≤ n ^ n.primesLE.card := by
  rw [Nat.lcmUpto_eq_prod_pow_log]
  calc
    ∏ p ∈ n.primesLE, p ^ p.log n ≤ ∏ _p ∈ n.primesLE, n :=
      Finset.prod_le_prod' (fun p _ => Nat.pow_log_le_self p hn)
    _ = _ := by simp

private theorem fourth_dyadic_prime_count (k : ℕ) :
    2 ^ k ≤ (k + 1) * ((2 ^ k : ℕ).primesLE.card + 1) := by
  have hpos : 0 < 2 ^ k := pow_pos (by decide) _
  have hn : 2 ^ k + 1 ≤ 2 ^ (k + 1) := by rw [pow_succ]; omega
  have hlcm := fourth_lcm_bound (n := 2^k) (by positivity)
  have h : 2 ^ (2 ^ k) ≤ (2 : ℕ) ^ ((k+1) + k * (2^k : ℕ).primesLE.card) := calc
    2 ^ (2 ^ k) ≤ (2 ^ k + 1) * Nat.lcmUpto (2 ^ k) := Chebyshev.two_pow_le_mul_lcmUpto _
    _ ≤ 2 ^ (k+1) * (2 ^ k) ^ (2 ^ k : ℕ).primesLE.card := Nat.mul_le_mul hn hlcm
    _ = _ := by rw [pow_add (2 : ℕ) (k+1) (k * (2^k : ℕ).primesLE.card), pow_mul]
  have hz := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h
  nlinarith

private theorem fourth_many_big_primes {t n : ℕ} (hc : 2*t ≤ n.primesLE.card) :
    t ≤ (n.primesLE.filter (fun p => t ≤ p)).card := by
  have hsub : (n.primesLE.filter (fun p => p < t)) ⊆ Finset.range t := by
    intro p hm
    exact Finset.mem_range.mpr (Finset.mem_filter.mp hm).2
  have hsmall : (n.primesLE.filter (fun p => p < t)).card ≤ t := by
    simpa using Finset.card_le_card hsub
  have hpartition := Finset.card_filter_add_card_filter_not (s := n.primesLE) (fun p => t ≤ p)
  simp only [not_le] at hpartition
  omega

private theorem fourth_exponent_margin (l : ℕ) (hl : 13 ≤ l) :
    64 * (5*l + 1) ≤ 2^l := by
  induction l, hl using Nat.le_induction with
  | base => decide
  | succ l hl ih => rw [pow_succ]; omega

private theorem fourth_dyadic_mass {p : ℕ} (hp : 2^65 < p) :
    ∃ T : Finset ℕ, (∀ q ∈ T, q.Prime ∧ 4096 < q ∧ q < p) ∧
      p^4 ≤ ∑ q ∈ T, q^4 := by
  let k := Nat.log 2 (p-1)
  let l := k / 5
  have hk : 65 ≤ k := Nat.le_log_of_pow_le (by decide) (by omega)
  have hl : 13 ≤ l := by dsimp [l]; omega
  have hlk : 5*l ≤ k := by dsimp [l]; omega
  have hku : k+1 ≤ 5*l+5 := by dsimp [l]; omega
  have hsmall : 2^(5*l) ≤ p-1 :=
    (Nat.pow_le_pow_right (by decide) hlk).trans (Nat.pow_log_le_self _ (by omega))
  have hpmax : p ≤ 2^(5*l+5) := by
    have ht := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (p-1)
    change p-1 < 2^(k+1) at ht
    have he := Nat.pow_le_pow_right (by decide : 0 < 2) hku
    omega
  let t := 2^(4*l+4)
  have ht : 4096 < t := by
    have h := Nat.pow_le_pow_right (by decide : 0 < 2) (show 13 ≤ 4*l+4 by omega)
    change 4096 < 2^(4*l+4)
    omega
  have cnt := fourth_dyadic_prime_count (5*l)
  have hg := fourth_exponent_margin l hl
  have hh : (5*l+1)*(2*t+1) ≤ 2^(5*l) := by
    have hi : 1 ≤ (2 : ℕ)^(4*l) := Nat.one_le_pow _ _ (by decide)
    have hi' : 2 * t + 1 ≤ 64 * 2^(4*l) := by
      dsimp [t]; rw [pow_add]; norm_num; omega
    calc
      _ ≤ (5*l+1) * (64 * 2^(4*l)) := Nat.mul_le_mul_left _ hi'
      _ = (64*(5*l+1))*2^(4*l) := by ring
      _ ≤ 2^l * 2^(4*l) := Nat.mul_le_mul_right _ hg
      _ = 2^(5*l) := by rw [← pow_add]; congr 1; omega
  have hCard : 2*t ≤ (2^(5*l) : ℕ).primesLE.card := by
    have hcomp := hh.trans cnt
    exact Nat.le_of_succ_le_succ ((Nat.le_of_mul_le_mul_left hcomp (by omega)))
  let T := (2^(5*l) : ℕ).primesLE.filter fun p => t ≤ p
  have hmany : t ≤ T.card := fourth_many_big_primes hCard
  refine ⟨T, ?_, ?_⟩
  · intro q hq
    obtain ⟨hqmem, hqt⟩ := Finset.mem_filter.mp hq
    exact ⟨Nat.prime_of_mem_primesLE hqmem, ht.trans_le hqt,
      by have := Nat.le_of_mem_primesLE hqmem; omega⟩
  · calc
      p^4 ≤ (2^(5*l+5))^4 := Nat.pow_le_pow_left hpmax _
      _ = t^5 := by dsimp [t]; rw [← pow_mul, ← pow_mul]; congr 1; omega
      _ = t * t^4 := by ring
      _ ≤ T.card * t^4 := Nat.mul_le_mul_right _ hmany
      _ = ∑ _q ∈ T, t^4 := by simp
      _ ≤ ∑ q ∈ T, q^4 := Finset.sum_le_sum fun q hq =>
        Nat.pow_le_pow_left (Finset.mem_filter.mp hq).2 _

private theorem fourth_fast_pow {M : Type*} [Monoid M] (a : M) (k : ℕ) :
    npowBinRec k a = a^k := by
  induction k with
  | zero => simp [npowBinRec_zero]
  | succ k ih => rw [npowBinRec_succ, ih, pow_succ]

private theorem fourth_test_prime (p a b c : ℕ)
    (cert : p - 1 = 2^b*c ∧ c ≠ 0 ∧
      npowBinRec (p-1) (a : ZMod p) = 1 ∧
      npowBinRec ((p-1)/2) (a : ZMod p) ≠ 1 ∧
      ∀ q ∈ c.primeFactors, npowBinRec ((p-1)/q) (a : ZMod p) ≠ 1) : p.Prime := by
  obtain ⟨hf, hc, ha, ht, H⟩ := cert
  apply lucas_primality p (a : ZMod p) (by simpa only [fourth_fast_pow] using ha)
  intro q hq hdiv
  rw [hf] at hdiv
  rcases hq.dvd_mul.mp hdiv with two | odd
  · have h2 : q = 2 := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow two)
    subst q
    simpa only [fourth_fast_pow] using ht
  · simpa only [fourth_fast_pow] using H q (Nat.mem_primeFactors.mpr ⟨hq,odd,hc⟩)


private theorem fourth_finite_budget (L : List ℕ) (t c w : ℕ)
    (pr : ∀ q ∈ L, q.Prime)
    (chain : (L.foldr (fun q f (c w : ℕ) => (decide (c < q) && decide (q^4 ≤ w)) && f q (w+q^4))
      (fun _ w => decide (t^4 ≤ w))) c w = true) :
    ∀ p, c < p → p ≤ t → p^4 ≤ w + ∑ q ∈ ((p-1).primesLE \ c.primesLE), q^4 := by
  induction L generalizing c w with
  | nil =>
    intro p _ hpt
    exact le_trans ((Nat.pow_le_pow_left hpt 4).trans (of_decide_eq_true chain)) (Nat.le_add_right _ _)
  | cons q tail ih =>
    change (decide (c < q) && decide (q^4 ≤ w) && _) = true at chain
    simp only [Bool.and_eq_true, decide_eq_true_eq] at chain
    obtain ⟨⟨hcq, hwq⟩, htail⟩ := chain
    intro p hp hpt
    by_cases hpq : p ≤ q
    · exact ((Nat.pow_le_pow_left hpq 4).trans hwq).trans (Nat.le_add_right _ _)
    have hqp : q < p := by omega
    have hind :=  ih q (w+q^4) (fun r hr => pr r (List.mem_cons_of_mem q hr)) htail p hqp hpt
    let U := (p-1).primesLE \ q.primesLE
    have hqU : q ∉ U := by
      intro member
      exact (Finset.mem_sdiff.mp member).2 (Nat.mem_primesLE.mpr ⟨le_rfl, pr q (by simp)⟩)
    have sub : insert q U ⊆ (p-1).primesLE \ c.primesLE := by
      intro r hr
      rcases Finset.mem_insert.mp hr with eq | hu
      · subst r
        apply Finset.mem_sdiff.mpr
        exact ⟨Nat.mem_primesLE.mpr ⟨by omega, pr q (by simp)⟩,
          fun hc => (Nat.le_of_mem_primesLE hc).not_gt hcq⟩
      · rw [Finset.mem_sdiff] at hu ⊢
        exact ⟨hu.1, fun h => hu.2 (Nat.primesLE_mono hcq.le h)⟩
    have mass := Finset.sum_le_sum_of_subset_of_nonneg (f := fun r : ℕ => r^4) sub
      (fun _ _ _ => Nat.zero_le _)
    rw [Finset.sum_insert hqU] at mass
    change p^4 ≤ w + q^4 + ∑ r ∈ U, r^4 at hind
    omega

private theorem fourth_extend_block (P : Finset ℕ) (q a b : ℕ) (fresh : q ∉ P)
    (fits : a + q^4 ≤ b+1)
    (old : ∀ m, a ≤ m → m ≤ b → ∃ s ⊆ P, m = ∑ p ∈ s, p^4) :
    ∀ m, a ≤ m → m ≤ b+q^4 → ∃ s ⊆ insert q P, m = ∑ p ∈ s, p^4 := by
  intro m hlo hhi
  by_cases hm : m ≤ b
  · obtain ⟨s,hs,eq⟩ := old m hlo hm
    exact ⟨s, hs.trans (Finset.subset_insert _ _), eq⟩
  · obtain ⟨s,hs,eq⟩ := old (m-q^4) (by omega) (by omega)
    have hq : q ∉ s := fun h => fresh (hs h)
    exact ⟨insert q s, Finset.insert_subset_insert q hs, by rw [Finset.sum_insert hq, ← eq]; omega⟩

private theorem fourth_unbounded_coverage (c a b : ℕ) (hab : a ≤ b)
    (base : ∀ m, a ≤ m → m ≤ b → ∃ s ⊆ c.primesLE, m = ∑ p ∈ s, p^4)
    (budget : ∀ q, c < q → q.Prime →
      a + q^4 ≤ b+1 + ∑ p ∈ ((q-1).primesLE \ c.primesLE), p^4) :
    ∀ m, a ≤ m → ∃ s : Finset ℕ, (∀ p ∈ s, p.Prime) ∧ m = ∑ p ∈ s, p^4 := by
  have finite : ∀ n, c ≤ n → ∀ m, a ≤ m →
      m ≤ b + ∑ p ∈ (n.primesLE \ c.primesLE), p^4 →
      ∃ s ⊆ n.primesLE, m = ∑ p ∈ s, p^4 := by
    intro n hcn
    induction n, hcn using Nat.le_induction with
    | base => simpa using base
    | succ n hn ih =>
      by_cases hq : (n+1).Prime
      · have qold : n+1 ∉ n.primesLE := Nat.notMem_primesLE _
        have qc : n+1 ∉ c.primesLE := fun h => (Nat.le_of_mem_primesLE h).not_gt (by omega)
        have fits := budget (n+1) (by omega) hq
        simp only [Nat.add_sub_cancel] at fits
        have hext := fourth_extend_block n.primesLE (n+1) a
          (b + ∑ p ∈ (n.primesLE \ c.primesLE), p^4) qold (by omega) ih
        rw [Nat.primesLE_succ, if_pos hq]
        have hdiff : insert (n+1) n.primesLE \ c.primesLE =
            insert (n+1) (n.primesLE \ c.primesLE) := by
          ext x; simp only [Finset.mem_sdiff, Finset.mem_insert]; grind
        rw [hdiff, Finset.sum_insert (fun h => qold (Finset.mem_sdiff.mp h).1)]
        simpa only [add_assoc, add_left_comm, add_comm] using hext
      · simpa only [Nat.primesLE_succ, if_neg hq] using ih
  intro m ham
  obtain ⟨p,hpl,hprime⟩ := Nat.exists_infinite_primes (max (c+1) m)
  have cp : c < p := by omega
  have mp : m ≤ p := by omega
  have mem : p ∈ p.primesLE \ c.primesLE := Finset.mem_sdiff.mpr
    ⟨Nat.mem_primesLE.mpr ⟨le_rfl,hprime⟩, fun h => (Nat.le_of_mem_primesLE h).not_gt cp⟩
  have hmass := Finset.single_le_sum (f := fun p : ℕ => p^4) (fun r _ => Nat.zero_le _) mem
  have pm : p ≤ p^4 := Nat.le_self_pow (by decide) _
  obtain ⟨s,hs,eq⟩ := finite p cp.le m ham (by omega)
  exact ⟨s, fun q hq => Nat.prime_of_mem_primesLE (hs hq), eq⟩


private theorem fourth_certified_rows (xs : List (ℕ × ℕ × ℕ × ℕ))
    (h : ∀ x ∈ xs, let p := x.1; let a := x.2.1; let b := x.2.2.1; let c := x.2.2.2
      p - 1 = 2^b*c ∧ c ≠ 0 ∧
      npowBinRec (p-1) (a : ZMod p) = 1 ∧
      npowBinRec ((p-1)/2) (a : ZMod p) ≠ 1 ∧
      ∀ q ∈ c.primeFactors, npowBinRec ((p-1)/q) (a : ZMod p) ≠ 1) :
    ∀ p ∈ xs.map Prod.fst, p.Prime := by
  intro p hp
  obtain ⟨⟨q,g,b,c⟩,hrow,rfl⟩ := List.mem_map.mp hp
  exact fourth_test_prime q g b c (h _ hrow)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem fourth_concrete_budget :
    ∀ p, 823 < p → p ≤ 2^65 →
      p^4 ≤ 467758877041 + ∑ q ∈ ((p-1).primesLE \ (823 : ℕ).primesLE), q^4 := by
  let rows : List (ℕ × ℕ × ℕ × ℕ) := [
    (827,2,1,413),
    (983,5,1,491),
    (1163,5,1,581),
    (1381,2,2,345),
    (1637,2,2,409),
    (1951,3,1,975),
    (2311,3,1,1155),
    (2753,3,6,43),
    (3271,3,1,1635),
    (3889,11,4,243),
    (4621,2,2,1155),
    (5483,2,1,2741),
    (6529,7,7,51),
    (7759,3,1,3879),
    (9221,2,2,2305),
    (10957,5,2,2739),
    (13037,2,2,3259),
    (15497,3,3,1937),
    (18433,5,11,9),
    (21881,3,3,2735),
    (26041,13,3,3255),
    (30937,15,3,3867),
    (36721,37,4,2295),
    (43649,3,7,341),
    (51713,3,9,101),
    (61553,3,4,3847),
    (73121,3,5,2285),
    (86753,3,5,2711),
    (102913,5,9,201),
    (122561,3,6,1915),
    (145601,23,6,2275),
    (173249,3,6,2707),
    (205633,5,6,3213),
    (244481,3,8,955),
    (288257,3,9,563),
    (344321,3,8,1345),
    (409217,3,7,3197),
    (484609,19,8,1893),
    (577537,5,12,141),
    (686593,5,9,1341),
    (814337,3,8,3181),
    (967937,3,8,3781),
    (1146881,3,15,35),
    (1366529,3,9,2669),
    (1623553,10,9,3171),
    (1923073,5,11,939),
    (2288641,14,10,2235),
    (2721793,5,11,1329),
    (3237889,13,11,1581),
    (3850241,3,14,235),
    (4550657,3,12,1111),
    (5425153,5,11,2649),
    (6402049,7,12,1563),
    (7643137,5,13,933),
    (9080833,7,12,2217),
    (10780673,3,15,329),
    (12820481,3,13,1565),
    (15228929,3,13,1859),
    (18063361,11,13,2205),
    (21495809,3,19,41),
    (25550849,3,13,3119),
    (30375937,10,15,927),
    (35946497,3,15,1097),
    (42811393,5,14,2613),
    (50839553,5,14,3103),
    (60506113,5,14,3693),
    (71729153,3,15,2189),
    (85426177,5,15,2607),
    (101253121,11,16,1545),
    (120586241,6,20,115),
    (142344193,7,18,543),
    (169869313,5,21,81),
    (201916417,5,16,3081),
    (239861761,11,18,915),
    (284950529,3,18,1087),
    (337248257,3,17,2573),
    (401473537,5,17,3063),
    (475267073,3,18,1813),
    (564658177,5,19,1077),
    (666894337,5,22,159),
    (795082753,5,18,3033),
    (946339841,3,19,1805),
    (1122500609,3,19,2141),
    (1336410113,3,19,2549),
    (1583874049,17,19,3021),
    (1874329601,3,19,3575),
    (2233466881,11,21,1065),
    (2656043009,3,20,2533),
    (3140485121,3,20,2995),
    (3738173441,6,20,3565),
    (4410310657,10,21,2103),
    (5251268609,3,24,313),
    (6247415809,7,21,2979),
    (7430209537,10,21,3543),
    (8837398529,3,22,2107),
    (10485760001,3,24,625),
    (12457082881,7,23,1485),
    (14822670337,10,23,1767),
    (17356029953,3,23,2069),
    (20602421249,3,26,307),
    (24536678401,17,23,2925),
    (29158801409,3,25,869),
    (34527510529,13,25,1029),
    (41137733633,3,26,613),
    (48687480833,3,25,1451),
    (57898172417,3,24,3451),
    (68400709633,5,24,4077),
    (81637933057,5,25,2433),
    (96905199617,5,28,361),
    (114756157441,11,27,855),
    (136197439489,7,25,4059),
    (161732362241,3,27,1205),
    (192535330817,3,26,2869),
    (228975443969,3,28,853),
    (272260661249,3,26,4057),
    (320914587649,7,27,2391),
    (382386307073,6,27,2849),
    (454998097921,7,28,1695),
    (538347307009,13,27,4011),
    (641829175297,5,28,2391),
    (761014517761,23,28,2835),
    (906238099457,3,32,211),
    (1076963049473,3,30,1003),
    (1279900254209,3,33,149),
    (1518270939137,3,31,707),
    (1805496877057,7,29,3363),
    (2131914391553,3,29,3971),
    (2515777093633,5,30,2343),
    (3006477107201,12,34,175),
    (3570191564801,6,30,3325),
    (4246648913921,3,30,3955),
    (5022964252673,3,31,2339),
    (5937792286721,3,31,2765),
    (7080253587457,11,31,3297),
    (8426725834753,5,33,981),
    (9985798963201,7,32,2325),
    (11832634900481,3,32,2755),
    (14100377632769,3,32,3283),
    (16612933500929,3,34,967),
    (19756849561601,3,35,575),
    (23527830847489,7,33,2739),
    (27874337751041,6,33,3245),
    (33114197852161,7,33,3855),
    (39290360823809,3,34,2287),
    (46540265619457,20,34,2709),
    (55061480734721,3,34,3205),
    (65008624992257,3,37,473),
    (75969381531649,13,35,2211),
    (90881507983361,3,35,2645),
    (108198816120833,3,35,3149),
    (128711579926529,3,36,1873),
    (152625957830657,3,36,2221),
    (181488138059777,3,36,2641),
    (215504279044097,3,42,49),
    (256529806655489,3,36,3733),
    (302228258684929,7,37,2199),
    (359402863329281,3,37,2615),
    (423861732507649,13,39,771),
    (506325104590849,13,39,921),
    (600333348765697,17,41,273),
    (712758412705793,3,38,2593),
    (847173709201409,3,39,1541),
    (986261930115073,5,40,897),
    (1178676464975873,3,44,67),
    (1358446616117249,6,39,2471),
    (1636073302130689,17,44,93),
    (1947235092791297,3,40,1771),
    (2303476860190721,6,40,2095),
    (2728987860140033,3,41,1241),
    (3250156371705857,3,42,739),
    (3860385325121537,3,40,3511),
    (4480509883187201,3,40,4075),
    (5354621627269121,3,41,2435),
    (6377167441100801,3,43,725),
    (7505266371198977,3,41,3413),
    (8958820743118849,19,42,2037),
    (10652068649893889,3,43,1211),
    (12591607161290753,5,42,2863),
    (15006134695886849,3,44,853),
    (17710933300215809,3,42,4027),
    (20846740462632961,11,44,1185),
    (24954515904004097,3,43,2837),
    (29238213205819393,5,45,831),
    (35017246321410049,13,43,3981),
    (41130530971844609,3,45,1169),
    (48923869389520897,5,44,2781),
    (58159767062839297,5,45,1653),
    (68838223991799809,3,44,3913),
    (80431474595069953,5,46,1143),
    (96053335802511361,11,46,1365),
    (114384393660792833,3,45,3251),
    (135600570030358529,3,46,1927),
    (159033361841520641,3,48,565),
    (189784503047159809,7,46,2697),
    (223631868996616193,3,47,1589),
    (267260490386767873,10,47,1899),
    (316518611311132673,3,47,2249),
    (374924668978593793,7,50,333),
    (446700788039811073,5,48,1587),
    (529313693704388609,3,47,3761),
    (626844773134630913,3,48,2227),
    (744782788376395777,5,49,1323),
    (882705526964617217,5,54,49),
    (1052153462944432129,11,49,1869),
    (1246371196874784769,7,50,1107),
    (1458603329314619393,3,49,2591),
    (1749648455233437697,5,51,777),
    (2076722378171219969,3,49,3689),
    (2465720795985346561,19,51,1095),
    (2867667062728163329,11,50,2547),
    (3445253714938429441,13,52,765),
    (4097149761000308737,5,50,3639),
    (4854880398305394689,3,53,539),
    (5606981536076267521,13,52,1245),
    (6606780653352517633,10,52,1467),
    (7908320945662590977,3,54,439),
    (9380998023812743169,3,52,2083),
    (11177934275133571073,3,53,1241),
    (13177532509686071297,3,53,1463),
    (15717562699523031041,3,53,1745),
    (18698945652842299393,5,55,519),
    (21941537384549056513,5,55,609),
    (26120877838748876801,3,55,725),
    (30768592654195228673,3,56,427),
    (36749372959343247361,26,57,255)]
  have primes : ∀ q ∈ rows.map Prod.fst, q.Prime :=
    fourth_certified_rows rows (by dsimp only [rows]; decide +kernel)
  apply fourth_finite_budget (rows.map Prod.fst) (2^65) 823 467758877041 primes
  dsimp only [rows]
  decide +kernel


end OMA.R_oeis_a121571_R1_H2_R1

namespace OMA.FourthBoundary

open Finset

abbrev w (p : ℕ) := p ^ 4 / 240

def Hits (P : Finset ℕ) (k q : ℕ) : Prop :=
  ∃ s ⊆ P, s.card = k ∧ (∑ p ∈ s, w p) = q

/-- A row stores the attainable sums from `origin` onwards, one bit per quotient. -/
structure Row where
  origin : ℕ
  bits : ℕ
deriving Repr

def mask (len : ℕ) : ℕ := (1 <<< len) - 1

private theorem bit_mask (len i : ℕ) : (mask len).testBit i = decide (i < len) := by
  simpa [mask, Nat.shiftLeft_eq] using (Nat.testBit_two_pow_sub_one len i)

def cut (v len : ℕ) : ℕ := v &&& mask len

private theorem bit_cut {v len i : ℕ} (h : (cut v len).testBit i = true) :
    v.testBit i = true ∧ i < len := by
  simpa [cut, Nat.testBit_and, bit_mask] using h

/-- Align a row shifted by an additional weight with a new finite output window. -/
def align (src : Row) (delta dst len : ℕ) : ℕ :=
  let a := src.origin + delta
  if dst ≤ a then
    let d := a - dst
    if len ≤ d then 0
    else (cut src.bits (len-d)) <<< d
  else cut (src.bits >>> (dst-a)) len

theorem bit_align {r : Row} {delta dst len i : ℕ}
    (h : (align r delta dst len).testBit i = true) :
    ∃ j, r.bits.testBit j = true ∧ dst+i = r.origin+delta+j := by
  unfold align at h
  dsimp only at h
  split at h
  next H =>
    split at h
    · simp at h
    · rw [Nat.testBit_shiftLeft, Bool.and_eq_true] at h
      have hle := of_decide_eq_true h.1
      exact ⟨_,(bit_cut h.2).1,by omega⟩
  next H =>
    obtain ⟨hb,_⟩ := bit_cut h
    rw [Nat.testBit_shiftRight] at hb
    exact ⟨_,hb,by omega⟩

def Good (P : Finset ℕ) (k : ℕ) (r : Row) : Prop :=
  ∀ i, r.bits.testBit i = true → Hits P k (r.origin+i)

private theorem hits_weaken {P Q : Finset ℕ} {k q : ℕ} (h : Hits P k q) (sub : P ⊆ Q) :
    Hits Q k q := by
  obtain ⟨s,hs,hk,hq⟩ := h
  exact ⟨s,hs.trans sub,hk,hq⟩

private theorem hits_add {P : Finset ℕ} {k q p : ℕ} (h : Hits P k q) (fresh : p ∉ P) :
    Hits (insert p P) (k+1) (w p+q) := by
  obtain ⟨s,hs,hk,hq⟩ := h
  have hn : p ∉ s := fun hp => fresh (hs hp)
  refine ⟨insert p s,insert_subset_insert p hs,?_,?_⟩
  · rw [card_insert_of_notMem hn,hk]
  · rw [sum_insert hn,hq]

def zeroRow : Row := ⟨0,0⟩
def unitRow : Row := ⟨0,1⟩

private theorem good_zero (P : Finset ℕ) (k : ℕ) (o : ℕ) : Good P k ⟨o,0⟩ := by
  intro i h
  simp at h

private theorem good_unit : Good ∅ 0 unitRow := by
  intro i h
  have hi : i = 0 := Nat.testBit_one_eq_true_iff_self_eq_zero.mp h
  subst i
  exact ⟨∅,by simp,by simp,by simp [unitRow]⟩

def merge (p k o len : ℕ) (old : ℕ → Row) : Row :=
  if len = 0 then ⟨o,0⟩ else
  ⟨o,align (old k) 0 o len |||
    (match k with | 0 => 0 | j+1 => align (old j) (w p) o len)⟩

private theorem good_merge (p k o len : ℕ) {P : Finset ℕ} (fresh : p ∉ P)
    (old : ℕ → Row) (good : ∀ j, Good P j (old j)) : Good (insert p P) k (merge p k o len old) := by
  by_cases z : len=0
  · simpa [merge,z] using good_zero (insert p P) k o
  intro i hi
  simp only [merge,z,if_false,Nat.testBit_or,Bool.or_eq_true] at hi
  simp only [merge,z,if_false]
  rcases hi with h|h
  · obtain ⟨j,hj,eq⟩:=bit_align h
    simp only [Nat.add_zero] at eq
    rw [eq]
    exact hits_weaken (good k j hj) (subset_insert p P)
  · cases k with
    | zero => simp at h
    | succ k =>
      obtain ⟨j,hj,eq⟩:=bit_align h
      have hx:=hits_add (good k j hj) fresh
      rw [eq]
      convert hx using 1 <;> omega

/-- Each prime is new at its step. Empty windows skip states outside the prescribed band. -/
def table (window : ℕ → ℕ → ℕ × ℕ) : List ℕ → ℕ → Row
  | [], k => if k=0 then unitRow else zeroRow
  | p::ps, k => let bounds:=window (ps.length+1) k
                merge p k bounds.1 bounds.2 (table window ps)

theorem good_table (window : ℕ → ℕ → ℕ × ℕ) (ps : List ℕ) (nodup : ps.Nodup) :
    ∀ k, Good ps.toFinset k (table window ps k) := by
  induction ps with
  | nil =>
    intro k
    by_cases h:k=0
    · simpa [table,h] using good_unit
    · simpa [table,h,zeroRow] using good_zero ∅ k 0
  | cons p l ih =>
    obtain ⟨fresh,no⟩:=List.nodup_cons.mp nodup
    intro k
    let bd:=window (l.length+1) k
    simpa only [table,List.toFinset_cons] using
      good_merge p k bd.1 bd.2 (P:=l.toFinset) (by simpa) (table window l) (ih no)

theorem full_row {P k r} (good : Good P k r) {len : ℕ} (eq : r.bits = mask len)
    {q : ℕ} (lo : r.origin ≤ q) (hi : q < r.origin+len) : Hits P k q := by
  have hbit : r.bits.testBit (q-r.origin) = true := by rw [eq,bit_mask]; simp; omega
  simpa only [Nat.add_sub_of_le lo] using good _ hbit

end OMA.FourthBoundary

namespace OMA.FourthBoundary

def GoodStride (M r : ℕ) (P : Finset ℕ) (k : ℕ) (row : Row) : Prop :=
  ∀ i, row.bits.testBit i = true → Hits P k (M*(row.origin+i)+r)

private theorem zero_stride (M r o k : ℕ) (P : Finset ℕ) : GoodStride M r P k ⟨o,0⟩ := by
  intro i h
  simp at h

private theorem unit_stride (M : ℕ) : GoodStride M 0 ∅ 0 unitRow := by
  intro i hi
  have h : i=0 := Nat.testBit_one_eq_true_iff_self_eq_zero.mp hi
  subst i
  exact ⟨∅,by simp,by simp,by simp [unitRow]⟩

def srcResidue (M r p : ℕ) : ℕ := (r+M-w p%M)%M

def strideStep (M p k r o len : ℕ) (old : ℕ → ℕ → Row) : Row :=
  if len=0 then ⟨o,0⟩ else
  let sr := srcResidue M r p
  let z := (sr+w p)/M
  let take := match k with
              | 0 => 0
              | j+1 => if sr+w p=M*z+r then align (old j sr) z o len else 0
  ⟨o,align (old k r) 0 o len ||| take⟩

private theorem good_strideStep (M p k r o len : ℕ) {P : Finset ℕ} (fresh : p ∉ P)
    (old : ℕ → ℕ → Row) (good : ∀ j s, GoodStride M s P j (old j s)) :
    GoodStride M r (insert p P) k (strideStep M p k r o len old) := by
  by_cases empty : len=0
  · simpa [strideStep,empty] using zero_stride M r o k (insert p P)
  intro i hi
  simp only [strideStep,empty,if_false,Nat.testBit_or,Bool.or_eq_true] at hi
  simp only [strideStep,empty,if_false]
  rcases hi with skip|add
  · obtain ⟨j,hj,eq⟩:=bit_align skip
    simp only [Nat.add_zero] at eq
    obtain ⟨s,hs,hk,hw⟩:=good k r j hj
    exact ⟨s,hs.trans (Finset.subset_insert p P),hk,by rwa [eq]⟩
  · cases k with
    | zero => simp at add
    | succ k =>
      dsimp only at add
      split at add
      next eq =>
        obtain ⟨j,hj,ofst⟩:=bit_align add
        obtain ⟨s,hs,hk,hw⟩:=good k (srcResidue M r p) j hj
        have no : p ∉ s := fun h => fresh (hs h)
        refine ⟨insert p s,Finset.insert_subset_insert p hs,?_,?_⟩
        · rw [Finset.card_insert_of_notMem no,hk]
        · rw [Finset.sum_insert no,hw,ofst]
          simp only [Nat.mul_add] at *
          omega
      next _ => simp at add

def strides (M : ℕ) (wind : ℕ → ℕ → ℕ → ℕ × ℕ) : List ℕ → ℕ → ℕ → Row
  | [], k,r => if k=0 ∧ r=0 then unitRow else zeroRow
  | p::l,k,r => let b:=wind (l.length+1) k r
                strideStep M p k r b.1 b.2 (strides M wind l)

theorem strides_good (M : ℕ) (wind : ℕ → ℕ → ℕ → ℕ × ℕ) (ps : List ℕ) (nd : ps.Nodup) :
    ∀ k r, GoodStride M r ps.toFinset k (strides M wind ps k r) := by
  induction ps with
  | nil =>
    intro k r
    by_cases z : k=0 ∧ r=0
    · obtain ⟨rfl,rfl⟩:=z
      simpa [strides] using unit_stride M
    · simpa [strides,z,zeroRow] using zero_stride M r 0 k ∅
  | cons p l ih =>
    obtain ⟨fresh,no⟩:=List.nodup_cons.mp nd
    intro k r
    let bd:=wind (l.length+1) k r
    simpa only [strides,List.toFinset_cons] using
      good_strideStep M p k r bd.1 bd.2 (P:=l.toFinset) (by simpa) (strides M wind l) (ih no)

theorem all_stride {M residue P k row} (good : GoodStride M residue P k row)
    {len : ℕ} (eq : row.bits = mask len) {t : ℕ}
    (lo : row.origin ≤ t) (hi : t < row.origin+len) : Hits P k (M*t+residue) := by
  have h : Nat.testBit (mask len) (t-row.origin) = true := by
    simp [mask,Nat.shiftLeft_eq,Nat.testBit_two_pow_sub_one]; omega
  have ans:=good (t-row.origin) (eq ▸ h)
  simpa only [Nat.add_sub_of_le lo] using ans

end OMA.FourthBoundary

namespace OMA.FourthBoundary

def QRep (k q : ℕ) : Prop :=
  ∃ s : Finset ℕ, (∀ p ∈ s, p.Prime ∧ 7 ≤ p) ∧ s.card=k ∧ (∑ p ∈ s, w p) = q

theorem hits_to_QRep {ps : List ℕ} {k q : ℕ}
    (pr : ∀ p ∈ ps, p.Prime ∧ 7≤p) (h : Hits ps.toFinset k q) : QRep k q := by
  obtain ⟨s,hs,hk,hq⟩:=h
  exact ⟨s,fun p hp => pr p (List.mem_toFinset.mp (hs hp)),hk,hq⟩

private theorem prime11 : Nat.Prime 11 ∧ 7 ≤ 11 := by norm_num
private theorem prime13 : Nat.Prime 13 ∧ 7 ≤ 13 := by norm_num
private theorem prime17 : Nat.Prime 17 ∧ 7 ≤ 17 := by norm_num
private theorem prime23 : Nat.Prime 23 ∧ 7 ≤ 23 := by norm_num
private theorem prime29 : Nat.Prime 29 ∧ 7 ≤ 29 := by norm_num
private theorem prime31 : Nat.Prime 31 ∧ 7 ≤ 31 := by norm_num
private theorem prime41 : Nat.Prime 41 ∧ 7 ≤ 41 := by norm_num
private theorem prime43 : Nat.Prime 43 ∧ 7 ≤ 43 := by norm_num
private theorem prime53 : Nat.Prime 53 ∧ 7 ≤ 53 := by norm_num
private theorem prime59 : Nat.Prime 59 ∧ 7 ≤ 59 := by norm_num
private theorem prime61 : Nat.Prime 61 ∧ 7 ≤ 61 := by norm_num
private theorem prime67 : Nat.Prime 67 ∧ 7 ≤ 67 := by norm_num
private theorem prime71 : Nat.Prime 71 ∧ 7 ≤ 71 := by norm_num
private theorem prime73 : Nat.Prime 73 ∧ 7 ≤ 73 := by norm_num
private theorem prime79 : Nat.Prime 79 ∧ 7 ≤ 79 := by norm_num
private theorem prime83 : Nat.Prime 83 ∧ 7 ≤ 83 := by norm_num
private theorem prime89 : Nat.Prime 89 ∧ 7 ≤ 89 := by norm_num
private theorem prime97 : Nat.Prime 97 ∧ 7 ≤ 97 := by norm_num
private theorem prime101 : Nat.Prime 101 ∧ 7 ≤ 101 := by norm_num
private theorem prime103 : Nat.Prime 103 ∧ 7 ≤ 103 := by norm_num
private theorem prime107 : Nat.Prime 107 ∧ 7 ≤ 107 := by norm_num
private theorem prime113 : Nat.Prime 113 ∧ 7 ≤ 113 := by norm_num
private theorem prime127 : Nat.Prime 127 ∧ 7 ≤ 127 := by norm_num
private theorem prime131 : Nat.Prime 131 ∧ 7 ≤ 131 := by norm_num
private theorem prime137 : Nat.Prime 137 ∧ 7 ≤ 137 := by norm_num
private theorem prime139 : Nat.Prime 139 ∧ 7 ≤ 139 := by norm_num
private theorem prime149 : Nat.Prime 149 ∧ 7 ≤ 149 := by norm_num
private theorem prime151 : Nat.Prime 151 ∧ 7 ≤ 151 := by norm_num
private theorem prime167 : Nat.Prime 167 ∧ 7 ≤ 167 := by norm_num
private theorem prime179 : Nat.Prime 179 ∧ 7 ≤ 179 := by norm_num
private theorem prime181 : Nat.Prime 181 ∧ 7 ≤ 181 := by norm_num
private theorem prime191 : Nat.Prime 191 ∧ 7 ≤ 191 := by norm_num
private theorem prime193 : Nat.Prime 193 ∧ 7 ≤ 193 := by norm_num
private theorem prime197 : Nat.Prime 197 ∧ 7 ≤ 197 := by norm_num
private theorem prime199 : Nat.Prime 199 ∧ 7 ≤ 199 := by norm_num
private theorem prime211 : Nat.Prime 211 ∧ 7 ≤ 211 := by norm_num
private theorem prime223 : Nat.Prime 223 ∧ 7 ≤ 223 := by norm_num
private theorem prime229 : Nat.Prime 229 ∧ 7 ≤ 229 := by norm_num
private theorem prime233 : Nat.Prime 233 ∧ 7 ≤ 233 := by norm_num
private theorem prime239 : Nat.Prime 239 ∧ 7 ≤ 239 := by norm_num
private theorem prime241 : Nat.Prime 241 ∧ 7 ≤ 241 := by norm_num
private theorem prime251 : Nat.Prime 251 ∧ 7 ≤ 251 := by norm_num
private theorem prime257 : Nat.Prime 257 ∧ 7 ≤ 257 := by norm_num
private theorem prime269 : Nat.Prime 269 ∧ 7 ≤ 269 := by norm_num
private theorem prime277 : Nat.Prime 277 ∧ 7 ≤ 277 := by norm_num
private theorem prime283 : Nat.Prime 283 ∧ 7 ≤ 283 := by norm_num
private theorem prime293 : Nat.Prime 293 ∧ 7 ≤ 293 := by norm_num
private theorem prime307 : Nat.Prime 307 ∧ 7 ≤ 307 := by norm_num
private theorem prime317 : Nat.Prime 317 ∧ 7 ≤ 317 := by norm_num
private theorem prime331 : Nat.Prime 331 ∧ 7 ≤ 331 := by norm_num
private theorem prime347 : Nat.Prime 347 ∧ 7 ≤ 347 := by norm_num
private theorem prime349 : Nat.Prime 349 ∧ 7 ≤ 349 := by norm_num
private theorem prime353 : Nat.Prime 353 ∧ 7 ≤ 353 := by norm_num
private theorem prime359 : Nat.Prime 359 ∧ 7 ≤ 359 := by norm_num
private theorem prime367 : Nat.Prime 367 ∧ 7 ≤ 367 := by norm_num
private theorem prime383 : Nat.Prime 383 ∧ 7 ≤ 383 := by norm_num
private theorem prime389 : Nat.Prime 389 ∧ 7 ≤ 389 := by norm_num
private theorem prime397 : Nat.Prime 397 ∧ 7 ≤ 397 := by norm_num
private theorem prime401 : Nat.Prime 401 ∧ 7 ≤ 401 := by norm_num
private theorem prime419 : Nat.Prime 419 ∧ 7 ≤ 419 := by norm_num
private theorem prime431 : Nat.Prime 431 ∧ 7 ≤ 431 := by norm_num
private theorem prime433 : Nat.Prime 433 ∧ 7 ≤ 433 := by norm_num
private theorem prime439 : Nat.Prime 439 ∧ 7 ≤ 439 := by norm_num
private theorem prime457 : Nat.Prime 457 ∧ 7 ≤ 457 := by norm_num
private theorem prime467 : Nat.Prime 467 ∧ 7 ≤ 467 := by norm_num
private theorem prime479 : Nat.Prime 479 ∧ 7 ≤ 479 := by norm_num
private theorem prime503 : Nat.Prime 503 ∧ 7 ≤ 503 := by norm_num
private theorem prime509 : Nat.Prime 509 ∧ 7 ≤ 509 := by norm_num
private theorem prime521 : Nat.Prime 521 ∧ 7 ≤ 521 := by norm_num
private theorem prime523 : Nat.Prime 523 ∧ 7 ≤ 523 := by norm_num
private theorem prime541 : Nat.Prime 541 ∧ 7 ≤ 541 := by norm_num
private theorem prime557 : Nat.Prime 557 ∧ 7 ≤ 557 := by norm_num
private theorem prime569 : Nat.Prime 569 ∧ 7 ≤ 569 := by norm_num
private theorem prime577 : Nat.Prime 577 ∧ 7 ≤ 577 := by norm_num
private theorem prime593 : Nat.Prime 593 ∧ 7 ≤ 593 := by norm_num
private theorem prime613 : Nat.Prime 613 ∧ 7 ≤ 613 := by norm_num
private theorem prime617 : Nat.Prime 617 ∧ 7 ≤ 617 := by norm_num
private theorem prime631 : Nat.Prime 631 ∧ 7 ≤ 631 := by norm_num
private theorem prime641 : Nat.Prime 641 ∧ 7 ≤ 641 := by norm_num
private theorem prime653 : Nat.Prime 653 ∧ 7 ≤ 653 := by norm_num
private theorem prime659 : Nat.Prime 659 ∧ 7 ≤ 659 := by norm_num
private theorem prime661 : Nat.Prime 661 ∧ 7 ≤ 661 := by norm_num
private theorem prime673 : Nat.Prime 673 ∧ 7 ≤ 673 := by norm_num
private theorem prime677 : Nat.Prime 677 ∧ 7 ≤ 677 := by norm_num
private theorem prime683 : Nat.Prime 683 ∧ 7 ≤ 683 := by norm_num
private theorem prime691 : Nat.Prime 691 ∧ 7 ≤ 691 := by norm_num
private theorem prime701 : Nat.Prime 701 ∧ 7 ≤ 701 := by norm_num
private theorem prime719 : Nat.Prime 719 ∧ 7 ≤ 719 := by norm_num
private theorem prime727 : Nat.Prime 727 ∧ 7 ≤ 727 := by norm_num
private theorem prime733 : Nat.Prime 733 ∧ 7 ≤ 733 := by norm_num
private theorem prime751 : Nat.Prime 751 ∧ 7 ≤ 751 := by norm_num
private theorem prime761 : Nat.Prime 761 ∧ 7 ≤ 761 := by norm_num

private theorem six0 : QRep 6 1417716233 := by
  refine ⟨([17,193,389,439,521,673] : List ℕ).toFinset,?_,?_,?_⟩
  · intro p hp
    simp only [List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl
    · exact prime17
    · exact prime193
    · exact prime389
    · exact prime439
    · exact prime521
    · exact prime673
  · decide +kernel
  · decide +kernel

private theorem six1 : QRep 6 1417730870 := by
  refine ⟨([11,79,139,149,251,761] : List ℕ).toFinset,?_,?_,?_⟩
  · intro p hp
    simp only [List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl
    · exact prime11
    · exact prime79
    · exact prime139
    · exact prime149
    · exact prime251
    · exact prime761
  · decide +kernel
  · decide +kernel

private theorem six2 : QRep 6 1417876485 := by
  refine ⟨([11,251,353,359,397,727] : List ℕ).toFinset,?_,?_,?_⟩
  · intro p hp
    simp only [List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl
    · exact prime11
    · exact prime251
    · exact prime353
    · exact prime359
    · exact prime397
    · exact prime727
  · decide +kernel
  · decide +kernel

private theorem six3 : QRep 6 1417952935 := by
  refine ⟨([71,107,331,347,541,691] : List ℕ).toFinset,?_,?_,?_⟩
  · intro p hp
    simp only [List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl
    · exact prime71
    · exact prime107
    · exact prime331
    · exact prime347
    · exact prime541
    · exact prime691
  · decide +kernel
  · decide +kernel

private theorem six4 : QRep 6 1417973420 := by
  refine ⟨([59,67,241,431,433,719] : List ℕ).toFinset,?_,?_,?_⟩
  · intro p hp
    simp only [List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl
    · exact prime59
    · exact prime67
    · exact prime241
    · exact prime431
    · exact prime433
    · exact prime719
  · decide +kernel
  · decide +kernel

private theorem six5 : QRep 6 1418000592 := by
  refine ⟨([41,89,103,193,241,761] : List ℕ).toFinset,?_,?_,?_⟩
  · intro p hp
    simp only [List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl
    · exact prime41
    · exact prime89
    · exact prime103
    · exact prime193
    · exact prime241
    · exact prime761
  · decide +kernel
  · decide +kernel

private theorem six6 : QRep 6 1418166954 := by
  refine ⟨([61,137,149,239,367,751] : List ℕ).toFinset,?_,?_,?_⟩
  · intro p hp
    simp only [List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl
    · exact prime61
    · exact prime137
    · exact prime149
    · exact prime239
    · exact prime367
    · exact prime751
  · decide +kernel
  · decide +kernel

private theorem six7 : QRep 6 1418269328 := by
  refine ⟨([67,239,293,503,523,661] : List ℕ).toFinset,?_,?_,?_⟩
  · intro p hp
    simp only [List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl
    · exact prime67
    · exact prime239
    · exact prime293
    · exact prime503
    · exact prime523
    · exact prime661
  · decide +kernel
  · decide +kernel

private theorem six8 : QRep 6 1418350371 := by
  refine ⟨([43,211,277,317,569,683] : List ℕ).toFinset,?_,?_,?_⟩
  · intro p hp
    simp only [List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl
    · exact prime43
    · exact prime211
    · exact prime277
    · exact prime317
    · exact prime569
    · exact prime683
  · decide +kernel
  · decide +kernel

private theorem six9 : QRep 6 1418621466 := by
  refine ⟨([167,181,233,241,457,733] : List ℕ).toFinset,?_,?_,?_⟩
  · intro p hp
    simp only [List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl
    · exact prime167
    · exact prime181
    · exact prime233
    · exact prime241
    · exact prime457
    · exact prime733
  · decide +kernel
  · decide +kernel

private theorem six10 : QRep 6 1418799575 := by
  refine ⟨([103,149,197,283,479,727] : List ℕ).toFinset,?_,?_,?_⟩
  · intro p hp
    simp only [List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl
    · exact prime103
    · exact prime149
    · exact prime197
    · exact prime283
    · exact prime479
    · exact prime727
  · decide +kernel
  · decide +kernel

private theorem six11 : QRep 6 1418851221 := by
  refine ⟨([71,101,127,151,383,751] : List ℕ).toFinset,?_,?_,?_⟩
  · intro p hp
    simp only [List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl
    · exact prime71
    · exact prime101
    · exact prime127
    · exact prime151
    · exact prime383
    · exact prime751
  · decide +kernel
  · decide +kernel

private theorem six12 : QRep 6 1419141632 := by
  refine ⟨([41,79,251,439,577,659] : List ℕ).toFinset,?_,?_,?_⟩
  · intro p hp
    simp only [List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl
    · exact prime41
    · exact prime79
    · exact prime251
    · exact prime439
    · exact prime577
    · exact prime659
  · decide +kernel
  · decide +kernel

private theorem six13 : QRep 6 1419672100 := by
  refine ⟨([71,73,89,257,467,733] : List ℕ).toFinset,?_,?_,?_⟩
  · intro p hp
    simp only [List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl
    · exact prime71
    · exact prime73
    · exact prime89
    · exact prime257
    · exact prime467
    · exact prime733
  · decide +kernel
  · decide +kernel

private theorem six14 : QRep 6 1419857723 := by
  refine ⟨([41,167,179,269,593,677] : List ℕ).toFinset,?_,?_,?_⟩
  · intro p hp
    simp only [List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl
    · exact prime41
    · exact prime167
    · exact prime179
    · exact prime269
    · exact prime593
    · exact prime677
  · decide +kernel
  · decide +kernel

private theorem six15 : QRep 6 1420047596 := by
  refine ⟨([97,113,139,257,617,661] : List ℕ).toFinset,?_,?_,?_⟩
  · intro p hp
    simp only [List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl
    · exact prime97
    · exact prime113
    · exact prime139
    · exact prime257
    · exact prime617
    · exact prime661
  · decide +kernel
  · decide +kernel

private theorem six16 : QRep 6 1420156906 := by
  refine ⟨([67,73,113,211,239,761] : List ℕ).toFinset,?_,?_,?_⟩
  · intro p hp
    simp only [List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl
    · exact prime67
    · exact prime73
    · exact prime113
    · exact prime211
    · exact prime239
    · exact prime761
  · decide +kernel
  · decide +kernel

private theorem six17 : QRep 6 1420220956 := by
  refine ⟨([53,89,107,131,631,653] : List ℕ).toFinset,?_,?_,?_⟩
  · intro p hp
    simp only [List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl
    · exact prime53
    · exact prime89
    · exact prime107
    · exact prime131
    · exact prime631
    · exact prime653
  · decide +kernel
  · decide +kernel

private theorem six18 : QRep 6 1420518667 := by
  refine ⟨([31,89,257,269,503,719] : List ℕ).toFinset,?_,?_,?_⟩
  · intro p hp
    simp only [List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl
    · exact prime31
    · exact prime89
    · exact prime257
    · exact prime269
    · exact prime503
    · exact prime719
  · decide +kernel
  · decide +kernel

private theorem six19 : QRep 6 1420681520 := by
  refine ⟨([13,89,113,193,251,761] : List ℕ).toFinset,?_,?_,?_⟩
  · intro p hp
    simp only [List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl
    · exact prime13
    · exact prime89
    · exact prime113
    · exact prime193
    · exact prime251
    · exact prime761
  · decide +kernel
  · decide +kernel

private theorem six20 : QRep 6 1421126705 := by
  refine ⟨([53,67,191,211,557,701] : List ℕ).toFinset,?_,?_,?_⟩
  · intro p hp
    simp only [List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl
    · exact prime53
    · exact prime67
    · exact prime191
    · exact prime211
    · exact prime557
    · exact prime701
  · decide +kernel
  · decide +kernel

private theorem six21 : QRep 6 1421529367 := by
  refine ⟨([23,59,73,107,389,751] : List ℕ).toFinset,?_,?_,?_⟩
  · intro p hp
    simp only [List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl
    · exact prime23
    · exact prime59
    · exact prime73
    · exact prime107
    · exact prime389
    · exact prime751
  · decide +kernel
  · decide +kernel

private theorem six22 : QRep 6 1421693009 := by
  refine ⟨([59,199,229,439,613,631] : List ℕ).toFinset,?_,?_,?_⟩
  · intro p hp
    simp only [List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl
    · exact prime59
    · exact prime199
    · exact prime229
    · exact prime439
    · exact prime613
    · exact prime631
  · decide +kernel
  · decide +kernel

private theorem six23 : QRep 6 1421719149 := by
  refine ⟨([29,67,167,401,593,661] : List ℕ).toFinset,?_,?_,?_⟩
  · intro p hp
    simp only [List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl
    · exact prime29
    · exact prime67
    · exact prime167
    · exact prime401
    · exact prime593
    · exact prime661
  · decide +kernel
  · decide +kernel

private theorem six24 : QRep 6 1422349107 := by
  refine ⟨([11,17,43,317,503,719] : List ℕ).toFinset,?_,?_,?_⟩
  · intro p hp
    simp only [List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl
    · exact prime11
    · exact prime17
    · exact prime43
    · exact prime317
    · exact prime503
    · exact prime719
  · decide +kernel
  · decide +kernel

private theorem six25 : QRep 6 1422743263 := by
  refine ⟨([83,257,307,521,541,641] : List ℕ).toFinset,?_,?_,?_⟩
  · intro p hp
    simp only [List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl
    · exact prime83
    · exact prime257
    · exact prime307
    · exact prime521
    · exact prime541
    · exact prime641
  · decide +kernel
  · decide +kernel

private theorem six26 : QRep 6 1426401544 := by
  refine ⟨([43,71,197,223,233,761] : List ℕ).toFinset,?_,?_,?_⟩
  · intro p hp
    simp only [List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl
    · exact prime43
    · exact prime71
    · exact prime197
    · exact prime223
    · exact prime233
    · exact prime761
  · decide +kernel
  · decide +kernel

private theorem six27 : QRep 6 1427887554 := by
  refine ⟨([29,233,317,349,467,719] : List ℕ).toFinset,?_,?_,?_⟩
  · intro p hp
    simp only [List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl
    · exact prime29
    · exact prime233
    · exact prime317
    · exact prime349
    · exact prime467
    · exact prime719
  · decide +kernel
  · decide +kernel

private theorem six28 : QRep 6 1429393023 := by
  refine ⟨([101,367,419,509,541,613] : List ℕ).toFinset,?_,?_,?_⟩
  · intro p hp
    simp only [List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl
    · exact prime101
    · exact prime367
    · exact prime419
    · exact prime509
    · exact prime541
    · exact prime613
  · decide +kernel
  · decide +kernel

def sixQs : List ℕ := [1417716233,1417730870,1417876485,1417952935,1417973420,1418000592,1418166954,1418269328,1418350371,1418621466,1418799575,1418851221,1419141632,1419672100,1419857723,1420047596,1420156906,1420220956,1420518667,1420681520,1421126705,1421529367,1421693009,1421719149,1422349107,1422743263,1426401544,1427887554,1429393023]
theorem six_exceptions (q : ℕ) (h : q ∈ sixQs) : QRep 6 q := by
  simp only [sixQs,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact six0
  · exact six1
  · exact six2
  · exact six3
  · exact six4
  · exact six5
  · exact six6
  · exact six7
  · exact six8
  · exact six9
  · exact six10
  · exact six11
  · exact six12
  · exact six13
  · exact six14
  · exact six15
  · exact six16
  · exact six17
  · exact six18
  · exact six19
  · exact six20
  · exact six21
  · exact six22
  · exact six23
  · exact six24
  · exact six25
  · exact six26
  · exact six27
  · exact six28
end OMA.FourthBoundary

namespace OMA.FourthBoundary
def listedBits (o : ℕ) : List ℕ → ℕ
  | [] => 0
  | q::qs => (if o ≤ q then 1 <<< (q-o) else 0) ||| listedBits o qs

theorem listedBits_mem {o i : ℕ} (qs : List ℕ) (bit : (listedBits o qs).testBit i = true) :
    o+i ∈ qs := by
  induction qs with
  | nil => simp [listedBits] at bit
  | cons q l ih =>
    rw [listedBits,Nat.testBit_or,Bool.or_eq_true] at bit
    rcases bit with here|there
    · split at here
      next h =>
        rw [Nat.testBit_shiftLeft,Bool.and_eq_true] at here
        have t := of_decide_eq_true here.1
        have u := Nat.testBit_one_eq_true_iff_self_eq_zero.mp here.2
        exact List.mem_cons.mpr (Or.inl (by omega))
      next _ => simp at here
    · exact List.mem_cons_of_mem q (ih there)

def boundsAt (data : Array (ℕ × Array (ℕ × ℕ))) (n k : ℕ) : ℕ × ℕ :=
  let d := data[n]?.getD (0,#[])
  if k < d.1 then (0,0) else d.2[k-d.1]?.getD (0,0)

end OMA.FourthBoundary

namespace OMA.FourthBoundary
set_option maxRecDepth 4096 in
def supply : List ℕ := [7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509,521,523,541,547,557,563,569,571,577,587,593,599,601,607,613,617,619,631,641,643,647,653,659,661,673,677,683,691,701,709,719,727,733,739,743,751,757,761,769,773,787,797,809,811,821,823,827]
set_option maxRecDepth 4096 in
private def primeFlag (p : ℕ) : Bool :=
  decide (7≤p ∧ p<841) &&
    (List.range 29).all fun d => decide (d<2 ∨ p<d*d ∨ p%d≠0)

set_option maxRecDepth 4096 in
private theorem primeFlag_sound {p : ℕ} (ok : primeFlag p = true) : p.Prime ∧ 7≤p := by
  simp only [primeFlag, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨bounds',checks⟩ := ok
  refine ⟨Nat.prime_def_le_sqrt.mpr ⟨by omega,?_⟩,bounds'.1⟩
  intro d two limit dvd
  have square : d*d ≤ p := Nat.le_sqrt.mp limit
  have small : d<29 := by
    by_contra! h
    have hi : 29*29 ≤ d*d := Nat.mul_le_mul h h
    omega
  have row : d<2 ∨ p<d*d ∨ p%d≠0 :=
    of_decide_eq_true (List.all_eq_true.mp checks d (List.mem_range.mpr small))
  rcases row with low | high | rest
  · omega
  · omega
  · exact rest (Nat.mod_eq_zero_of_dvd dvd)

set_option maxRecDepth 4096 in
private def sp0 : List ℕ := [7,11,13,17,19,23]
set_option maxRecDepth 4096 in
private theorem sc0 : sp0.all primeFlag = true := by decide +kernel
set_option maxRecDepth 4096 in
private def sp1 : List ℕ := [29,31,37,41,43,47]
set_option maxRecDepth 4096 in
private theorem sc1 : sp1.all primeFlag = true := by decide +kernel
set_option maxRecDepth 4096 in
private def sp2 : List ℕ := [53,59,61,67,71,73]
set_option maxRecDepth 4096 in
private theorem sc2 : sp2.all primeFlag = true := by decide +kernel
set_option maxRecDepth 4096 in
private def sp3 : List ℕ := [79,83,89,97,101,103]
set_option maxRecDepth 4096 in
private theorem sc3 : sp3.all primeFlag = true := by decide +kernel
set_option maxRecDepth 4096 in
private def sp4 : List ℕ := [107,109,113,127,131,137]
set_option maxRecDepth 4096 in
private theorem sc4 : sp4.all primeFlag = true := by decide +kernel
set_option maxRecDepth 4096 in
private def sp5 : List ℕ := [139,149,151,157,163,167]
set_option maxRecDepth 4096 in
private theorem sc5 : sp5.all primeFlag = true := by decide +kernel
set_option maxRecDepth 4096 in
private def sp6 : List ℕ := [173,179,181,191,193,197]
set_option maxRecDepth 4096 in
private theorem sc6 : sp6.all primeFlag = true := by decide +kernel
set_option maxRecDepth 4096 in
private def sp7 : List ℕ := [199,211,223,227,229,233]
set_option maxRecDepth 4096 in
private theorem sc7 : sp7.all primeFlag = true := by decide +kernel
set_option maxRecDepth 4096 in
private def sp8 : List ℕ := [239,241,251,257,263,269]
set_option maxRecDepth 4096 in
private theorem sc8 : sp8.all primeFlag = true := by decide +kernel
set_option maxRecDepth 4096 in
private def sp9 : List ℕ := [271,277,281,283,293,307]
set_option maxRecDepth 4096 in
private theorem sc9 : sp9.all primeFlag = true := by decide +kernel
set_option maxRecDepth 4096 in
private def sp10 : List ℕ := [311,313,317,331,337,347]
set_option maxRecDepth 4096 in
private theorem sc10 : sp10.all primeFlag = true := by decide +kernel
set_option maxRecDepth 4096 in
private def sp11 : List ℕ := [349,353,359,367,373,379]
set_option maxRecDepth 4096 in
private theorem sc11 : sp11.all primeFlag = true := by decide +kernel
set_option maxRecDepth 4096 in
private def sp12 : List ℕ := [383,389,397,401,409,419]
set_option maxRecDepth 4096 in
private theorem sc12 : sp12.all primeFlag = true := by decide +kernel
set_option maxRecDepth 4096 in
private def sp13 : List ℕ := [421,431,433,439,443,449]
set_option maxRecDepth 4096 in
private theorem sc13 : sp13.all primeFlag = true := by decide +kernel
set_option maxRecDepth 4096 in
private def sp14 : List ℕ := [457,461,463,467,479,487]
set_option maxRecDepth 4096 in
private theorem sc14 : sp14.all primeFlag = true := by decide +kernel
set_option maxRecDepth 4096 in
private def sp15 : List ℕ := [491,499,503,509,521,523]
set_option maxRecDepth 4096 in
private theorem sc15 : sp15.all primeFlag = true := by decide +kernel
set_option maxRecDepth 4096 in
private def sp16 : List ℕ := [541,547,557,563,569,571]
set_option maxRecDepth 4096 in
private theorem sc16 : sp16.all primeFlag = true := by decide +kernel
set_option maxRecDepth 4096 in
private def sp17 : List ℕ := [577,587,593,599,601,607]
set_option maxRecDepth 4096 in
private theorem sc17 : sp17.all primeFlag = true := by decide +kernel
set_option maxRecDepth 4096 in
private def sp18 : List ℕ := [613,617,619,631,641,643]
set_option maxRecDepth 4096 in
private theorem sc18 : sp18.all primeFlag = true := by decide +kernel
set_option maxRecDepth 4096 in
private def sp19 : List ℕ := [647,653,659,661,673,677]
set_option maxRecDepth 4096 in
private theorem sc19 : sp19.all primeFlag = true := by decide +kernel
set_option maxRecDepth 4096 in
private def sp20 : List ℕ := [683,691,701,709,719,727]
set_option maxRecDepth 4096 in
private theorem sc20 : sp20.all primeFlag = true := by decide +kernel
set_option maxRecDepth 4096 in
private def sp21 : List ℕ := [733,739,743,751,757,761]
set_option maxRecDepth 4096 in
private theorem sc21 : sp21.all primeFlag = true := by decide +kernel
set_option maxRecDepth 4096 in
private def sp22 : List ℕ := [769,773,787,797,809,811]
set_option maxRecDepth 4096 in
private theorem sc22 : sp22.all primeFlag = true := by decide +kernel
set_option maxRecDepth 4096 in
private def sp23 : List ℕ := [821,823,827]
set_option maxRecDepth 4096 in
private theorem sc23 : sp23.all primeFlag = true := by decide +kernel
set_option maxRecDepth 4096 in
private theorem supply_ok : supply.all primeFlag = true := by
  change (sp0 ++ sp1 ++ sp2 ++ sp3 ++ sp4 ++ sp5 ++ sp6 ++ sp7 ++ sp8 ++ sp9 ++ sp10 ++ sp11 ++ sp12 ++ sp13 ++ sp14 ++ sp15 ++ sp16 ++ sp17 ++ sp18 ++ sp19 ++ sp20 ++ sp21 ++ sp22 ++ sp23).all primeFlag = true
  simp only [List.all_append,sc0,sc1,sc2,sc3,sc4,sc5,sc6,sc7,sc8,sc9,sc10,sc11,sc12,sc13,sc14,sc15,sc16,sc17,sc18,sc19,sc20,sc21,sc22,sc23,Bool.true_and]
set_option maxRecDepth 4096 in
theorem supply_prime {p : ℕ} (h : p∈supply) : p.Prime ∧ 7≤p := primeFlag_sound (List.all_eq_true.mp supply_ok p h)
set_option maxRecDepth 4096 in
theorem supply_nodup : supply.Nodup := by decide +kernel

set_option maxRecDepth 4096 in
def primePool (n : ℕ) : List ℕ := (supply.take n).reverse

set_option maxRecDepth 4096 in
theorem primePool_prime (n : ℕ) : ∀ p ∈ primePool n, p.Prime ∧ 7≤p := by
  intro p hp
  apply supply_prime
  exact List.mem_of_mem_take (List.mem_reverse.mp hp)

set_option maxRecDepth 4096 in
theorem primePool_nodup (n : ℕ) : (primePool n).Nodup := by
  change (supply.take n).reverse.Nodup
  exact List.nodup_reverse.mpr (supply_nodup.take)
end OMA.FourthBoundary

namespace OMA.FourthBoundary

/-- Every variable prime avoids the finite set used for the later translation. -/
def AvoidRep (reserved : Finset ℕ) (k q : ℕ) : Prop :=
  ∃ s : Finset ℕ, (∀ p∈s,p.Prime ∧ 7≤p) ∧ s.card=k ∧ (∑ p∈s,w p)=q ∧ Disjoint s reserved

theorem forget_avoid {R k q} (h : AvoidRep R k q) : QRep k q := by
  obtain ⟨s,hp,hc,hw,_⟩:=h
  exact ⟨s,hp,hc,hw⟩

theorem add_reserved {R k q : _} (h : AvoidRep R k q) {t : Finset ℕ} (sub : t ⊆ R)
    (pr : ∀ p∈t,p.Prime ∧ 7≤p) : QRep (k+t.card) (q+∑ p∈t,w p) := by
  obtain ⟨s,hp,hc,hw,ds⟩:=h
  have disj : Disjoint s t := ds.mono_right sub
  refine ⟨s∪t,?_,?_,?_⟩
  · intro p h
    rcases Finset.mem_union.mp h with hs|ht
    · exact hp p hs
    · exact pr p ht
  · rw [Finset.card_union_of_disjoint disj,hc]
  · rw [Finset.sum_union disj,hw]

theorem add_one_reserved {R k q p} (h : AvoidRep R k q) (mem : p∈R)
    (prime : p.Prime ∧ 7≤p) : QRep (k+1) (q+w p) := by
  have res:=add_reserved h (t:={p}) (Finset.singleton_subset_iff.mpr mem)
    (fun a ha => (Finset.mem_singleton.mp ha) ▸ prime)
  simpa only [Finset.card_singleton,Finset.sum_singleton] using res

end OMA.FourthBoundary

namespace OMA.FourthBoundary.ReservedHigh69
open OMA.FourthBoundary

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
def reserve : Finset ℕ := ([7,373,439,487,523] : List ℕ).toFinset
set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
def Seed := ∀ q : ℕ,1364353303≤q → q≤1445007302 → AvoidRep reserve 69 q
set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private theorem p7 : Nat.Prime 7 ∧ 7≤7 := by norm_num
set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private theorem p373 : Nat.Prime 373 ∧ 7≤373 := by norm_num
set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private theorem p439 : Nat.Prime 439 ∧ 7≤439 := by norm_num
set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private theorem p487 : Nat.Prime 487 ∧ 7≤487 := by norm_num
set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private theorem p523 : Nat.Prime 523 ∧ 7≤523 := by norm_num
set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def set70_0 : Finset ℕ := ([7] : List ℕ).toFinset
set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private theorem pick70_0 (seed : Seed) {q : ℕ} (h : 1364353313≤q ∧ q≤1445007312) : QRep 70 q := by
  have good:=seed (q-10) (by omega) (by omega)
  have sub : set70_0 ⊆ reserve := by decide +kernel
  have pr : ∀ p∈set70_0,p.Prime ∧ 7≤p := by
    intro p hp
    simp only [set70_0,List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl
    · exact p7
  have got:=add_reserved good sub pr
  have card : set70_0.card=1 := by decide +kernel
  have price : (∑ p∈set70_0,w p)=10 := by decide +kernel
  rw [card,price,Nat.sub_add_cancel (by omega)] at got
  exact got
set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def set70_1 : Finset ℕ := ([373] : List ℕ).toFinset
set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private theorem pick70_1 (seed : Seed) {q : ℕ} (h : 1445006964≤q ∧ q≤1525660963) : QRep 70 q := by
  have good:=seed (q-80653661) (by omega) (by omega)
  have sub : set70_1 ⊆ reserve := by decide +kernel
  have pr : ∀ p∈set70_1,p.Prime ∧ 7≤p := by
    intro p hp
    simp only [set70_1,List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl
    · exact p373
  have got:=add_reserved good sub pr
  have card : set70_1.card=1 := by decide +kernel
  have price : (∑ p∈set70_1,w p)=80653661 := by decide +kernel
  rw [card,price,Nat.sub_add_cancel (by omega)] at got
  exact got
set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def set70_2 : Finset ℕ := ([439] : List ℕ).toFinset
set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private theorem pick70_2 (seed : Seed) {q : ℕ} (h : 1519109069≤q ∧ q≤1599763068) : QRep 70 q := by
  have good:=seed (q-154755766) (by omega) (by omega)
  have sub : set70_2 ⊆ reserve := by decide +kernel
  have pr : ∀ p∈set70_2,p.Prime ∧ 7≤p := by
    intro p hp
    simp only [set70_2,List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl
    · exact p439
  have got:=add_reserved good sub pr
  have card : set70_2.card=1 := by decide +kernel
  have price : (∑ p∈set70_2,w p)=154755766 := by decide +kernel
  rw [card,price,Nat.sub_add_cancel (by omega)] at got
  exact got
set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
theorem coverage70 (seed : Seed) (q : ℕ) (lo : 1417710522≤q) (hi : q≤1528486176) : QRep 70 q := by
  have ranges : (1364353313≤q ∧ q≤1445007312) ∨ (1445006964≤q ∧ q≤1525660963) ∨ (1519109069≤q ∧ q≤1599763068) := by omega
  rcases ranges with h0|h1|h2
  · exact pick70_0 seed h0
  · exact pick70_1 seed h1
  · exact pick70_2 seed h2
set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def set71_0 : Finset ℕ := ([7,373] : List ℕ).toFinset
set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private theorem pick71_0 (seed : Seed) {q : ℕ} (h : 1445006974≤q ∧ q≤1525660973) : QRep 71 q := by
  have good:=seed (q-80653671) (by omega) (by omega)
  have sub : set71_0 ⊆ reserve := by decide +kernel
  have pr : ∀ p∈set71_0,p.Prime ∧ 7≤p := by
    intro p hp
    simp only [set71_0,List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl
    · exact p7
    · exact p373
  have got:=add_reserved good sub pr
  have card : set71_0.card=2 := by decide +kernel
  have price : (∑ p∈set71_0,w p)=80653671 := by decide +kernel
  rw [card,price,Nat.sub_add_cancel (by omega)] at got
  exact got
set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def set71_1 : Finset ℕ := ([7,439] : List ℕ).toFinset
set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private theorem pick71_1 (seed : Seed) {q : ℕ} (h : 1519109079≤q ∧ q≤1599763078) : QRep 71 q := by
  have good:=seed (q-154755776) (by omega) (by omega)
  have sub : set71_1 ⊆ reserve := by decide +kernel
  have pr : ∀ p∈set71_1,p.Prime ∧ 7≤p := by
    intro p hp
    simp only [set71_1,List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl
    · exact p7
    · exact p439
  have got:=add_reserved good sub pr
  have card : set71_1.card=2 := by decide +kernel
  have price : (∑ p∈set71_1,w p)=154755776 := by decide +kernel
  rw [card,price,Nat.sub_add_cancel (by omega)] at got
  exact got
set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def set71_2 : Finset ℕ := ([373,439] : List ℕ).toFinset
set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private theorem pick71_2 (seed : Seed) {q : ℕ} (h : 1599762730≤q ∧ q≤1680416729) : QRep 71 q := by
  have good:=seed (q-235409427) (by omega) (by omega)
  have sub : set71_2 ⊆ reserve := by decide +kernel
  have pr : ∀ p∈set71_2,p.Prime ∧ 7≤p := by
    intro p hp
    simp only [set71_2,List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl
    · exact p373
    · exact p439
  have got:=add_reserved good sub pr
  have card : set71_2.card=2 := by decide +kernel
  have price : (∑ p∈set71_2,w p)=235409427 := by decide +kernel
  rw [card,price,Nat.sub_add_cancel (by omega)] at got
  exact got
set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
theorem coverage71 (seed : Seed) (q : ℕ) (lo : 1445006974≤q) (hi : q≤1659379393) : QRep 71 q := by
  have ranges : (1445006974≤q ∧ q≤1525660973) ∨ (1519109079≤q ∧ q≤1599763078) ∨ (1599762730≤q ∧ q≤1680416729) := by omega
  rcases ranges with h0|h1|h2
  · exact pick71_0 seed h0
  · exact pick71_1 seed h1
  · exact pick71_2 seed h2
set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def set72_0 : Finset ℕ := ([7,373,439] : List ℕ).toFinset
set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private theorem pick72_0 (seed : Seed) {q : ℕ} (h : 1599762740≤q ∧ q≤1680416739) : QRep 72 q := by
  have good:=seed (q-235409437) (by omega) (by omega)
  have sub : set72_0 ⊆ reserve := by decide +kernel
  have pr : ∀ p∈set72_0,p.Prime ∧ 7≤p := by
    intro p hp
    simp only [set72_0,List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl
    · exact p7
    · exact p373
    · exact p439
  have got:=add_reserved good sub pr
  have card : set72_0.card=3 := by decide +kernel
  have price : (∑ p∈set72_0,w p)=235409437 := by decide +kernel
  rw [card,price,Nat.sub_add_cancel (by omega)] at got
  exact got
set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def set72_1 : Finset ℕ := ([7,373,487] : List ℕ).toFinset
set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private theorem pick72_1 (seed : Seed) {q : ℕ} (h : 1679378368≤q ∧ q≤1760032367) : QRep 72 q := by
  have good:=seed (q-315025065) (by omega) (by omega)
  have sub : set72_1 ⊆ reserve := by decide +kernel
  have pr : ∀ p∈set72_1,p.Prime ∧ 7≤p := by
    intro p hp
    simp only [set72_1,List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl
    · exact p7
    · exact p373
    · exact p487
  have got:=add_reserved good sub pr
  have card : set72_1.card=3 := by decide +kernel
  have price : (∑ p∈set72_1,w p)=315025065 := by decide +kernel
  rw [card,price,Nat.sub_add_cancel (by omega)] at got
  exact got
set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def set72_2 : Finset ℕ := ([7,373,523] : List ℕ).toFinset
set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private theorem pick72_2 (seed : Seed) {q : ℕ} (h : 1756749115≤q ∧ q≤1837403114) : QRep 72 q := by
  have good:=seed (q-392395812) (by omega) (by omega)
  have sub : set72_2 ⊆ reserve := by decide +kernel
  have pr : ∀ p∈set72_2,p.Prime ∧ 7≤p := by
    intro p hp
    simp only [set72_2,List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl
    · exact p7
    · exact p373
    · exact p523
  have got:=add_reserved good sub pr
  have card : set72_2.card=3 := by decide +kernel
  have price : (∑ p∈set72_2,w p)=392395812 := by decide +kernel
  rw [card,price,Nat.sub_add_cancel (by omega)] at got
  exact got
set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
theorem coverage72 (seed : Seed) (q : ℕ) (lo : 1599762740≤q) (hi : q≤1803159181) : QRep 72 q := by
  have ranges : (1599762740≤q ∧ q≤1680416739) ∨ (1679378368≤q ∧ q≤1760032367) ∨ (1756749115≤q ∧ q≤1837403114) := by omega
  rcases ranges with h0|h1|h2
  · exact pick72_0 seed h0
  · exact pick72_1 seed h1
  · exact pick72_2 seed h2

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
theorem original71 (seed : Seed)
    (edge : ∀ q : ℕ,1417710522≤q → q<1445006974 → QRep 6 q ∨ QRep 71 q)
    (q : ℕ) (lo : 1417710522≤q) (hi : q≤1659379393) : QRep 6 q ∨ QRep 71 q := by
  by_cases h:q<1445006974
  · exact edge q lo h
  · exact Or.inr (coverage71 seed q (by omega) hi)

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
theorem original7 (seed : Seed)
    (edge : ∀ q : ℕ,1417710521≤q → q<1599762740 → QRep 7 q ∨ QRep 72 q)
    (q : ℕ) (lo : 1417710521≤q) (hi : q≤1803159181) : QRep 7 q ∨ QRep 72 q := by
  by_cases h:q<1599762740
  · exact edge q lo h
  · exact Or.inr (coverage72 seed q (by omega) hi)
end OMA.FourthBoundary.ReservedHigh69

namespace OMA.FourthBoundary.ReservedLow8
open OMA.FourthBoundary
set_option maxHeartbeats 0 in
def reserve : Finset ℕ := ([7,367,439,487,523,547,571,593,613] : List ℕ).toFinset
set_option maxHeartbeats 0 in
private theorem p7 : Nat.Prime 7 ∧ 7≤7 := by norm_num
set_option maxHeartbeats 0 in
private theorem p13 : Nat.Prime 13 ∧ 7≤13 := by norm_num
set_option maxHeartbeats 0 in
private theorem p19 : Nat.Prime 19 ∧ 7≤19 := by norm_num
set_option maxHeartbeats 0 in
private theorem p41 : Nat.Prime 41 ∧ 7≤41 := by norm_num
set_option maxHeartbeats 0 in
private theorem p47 : Nat.Prime 47 ∧ 7≤47 := by norm_num
set_option maxHeartbeats 0 in
private theorem p59 : Nat.Prime 59 ∧ 7≤59 := by norm_num
set_option maxHeartbeats 0 in
private theorem p61 : Nat.Prime 61 ∧ 7≤61 := by norm_num
set_option maxHeartbeats 0 in
private theorem p83 : Nat.Prime 83 ∧ 7≤83 := by norm_num
set_option maxHeartbeats 0 in
private theorem p109 : Nat.Prime 109 ∧ 7≤109 := by norm_num
set_option maxHeartbeats 0 in
private theorem p137 : Nat.Prime 137 ∧ 7≤137 := by norm_num
set_option maxHeartbeats 0 in
private theorem p163 : Nat.Prime 163 ∧ 7≤163 := by norm_num
set_option maxHeartbeats 0 in
private theorem p167 : Nat.Prime 167 ∧ 7≤167 := by norm_num
set_option maxHeartbeats 0 in
private theorem p181 : Nat.Prime 181 ∧ 7≤181 := by norm_num
set_option maxHeartbeats 0 in
private theorem p193 : Nat.Prime 193 ∧ 7≤193 := by norm_num
set_option maxHeartbeats 0 in
private theorem p223 : Nat.Prime 223 ∧ 7≤223 := by norm_num
set_option maxHeartbeats 0 in
private theorem p229 : Nat.Prime 229 ∧ 7≤229 := by norm_num
set_option maxHeartbeats 0 in
private theorem p251 : Nat.Prime 251 ∧ 7≤251 := by norm_num
set_option maxHeartbeats 0 in
private theorem p257 : Nat.Prime 257 ∧ 7≤257 := by norm_num
set_option maxHeartbeats 0 in
private theorem p263 : Nat.Prime 263 ∧ 7≤263 := by norm_num
set_option maxHeartbeats 0 in
private theorem p269 : Nat.Prime 269 ∧ 7≤269 := by norm_num
set_option maxHeartbeats 0 in
private theorem p277 : Nat.Prime 277 ∧ 7≤277 := by norm_num
set_option maxHeartbeats 0 in
private theorem p367 : Nat.Prime 367 ∧ 7≤367 := by norm_num
set_option maxHeartbeats 0 in
private theorem p433 : Nat.Prime 433 ∧ 7≤433 := by norm_num
set_option maxHeartbeats 0 in
private theorem p439 : Nat.Prime 439 ∧ 7≤439 := by norm_num
set_option maxHeartbeats 0 in
private theorem p487 : Nat.Prime 487 ∧ 7≤487 := by norm_num
set_option maxHeartbeats 0 in
private theorem p491 : Nat.Prime 491 ∧ 7≤491 := by norm_num
set_option maxHeartbeats 0 in
private theorem p503 : Nat.Prime 503 ∧ 7≤503 := by norm_num
set_option maxHeartbeats 0 in
private theorem p523 : Nat.Prime 523 ∧ 7≤523 := by norm_num
set_option maxHeartbeats 0 in
private theorem p547 : Nat.Prime 547 ∧ 7≤547 := by norm_num
set_option maxHeartbeats 0 in
private theorem p571 : Nat.Prime 571 ∧ 7≤571 := by norm_num
set_option maxHeartbeats 0 in
private theorem p587 : Nat.Prime 587 ∧ 7≤587 := by norm_num
set_option maxHeartbeats 0 in
private theorem p593 : Nat.Prime 593 ∧ 7≤593 := by norm_num
set_option maxHeartbeats 0 in
private theorem p613 : Nat.Prime 613 ∧ 7≤613 := by norm_num
set_option maxHeartbeats 0 in
private theorem p653 : Nat.Prime 653 ∧ 7≤653 := by norm_num
set_option maxHeartbeats 0 in
private theorem p673 : Nat.Prime 673 ∧ 7≤673 := by norm_num
set_option maxHeartbeats 0 in
private theorem p691 : Nat.Prime 691 ∧ 7≤691 := by norm_num
set_option maxHeartbeats 0 in
private theorem p719 : Nat.Prime 719 ∧ 7≤719 := by norm_num
set_option maxHeartbeats 0 in
private theorem p757 : Nat.Prime 757 ∧ 7≤757 := by norm_num
set_option maxHeartbeats 0 in
private theorem e1423712405 : QRep 8 1423712405 := by
  refine ⟨([13,47,83,167,257,269,503,719] : List ℕ).toFinset,?_,?_,?_⟩
  · intro p h
    simp only [List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact p13
    · exact p47
    · exact p83
    · exact p167
    · exact p257
    · exact p269
    · exact p503
    · exact p719
  · decide +kernel
  · decide +kernel
set_option maxHeartbeats 0 in
private theorem e1499300423 : QRep 8 1499300423 := by
  refine ⟨([47,109,181,229,257,263,587,691] : List ℕ).toFinset,?_,?_,?_⟩
  · intro p h
    simp only [List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact p47
    · exact p109
    · exact p181
    · exact p229
    · exact p257
    · exact p263
    · exact p587
    · exact p691
  · decide +kernel
  · decide +kernel
set_option maxHeartbeats 0 in
private theorem e1578468161 : QRep 8 1578468161 := by
  refine ⟨([61,167,193,251,257,263,433,757] : List ℕ).toFinset,?_,?_,?_⟩
  · intro p h
    simp only [List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact p61
    · exact p167
    · exact p193
    · exact p251
    · exact p257
    · exact p263
    · exact p433
    · exact p757
  · decide +kernel
  · decide +kernel
set_option maxHeartbeats 0 in
private theorem e1658083789 : QRep 8 1658083789 := by
  refine ⟨([19,41,59,163,257,277,653,673] : List ℕ).toFinset,?_,?_,?_⟩
  · intro p h
    simp only [List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact p19
    · exact p41
    · exact p59
    · exact p163
    · exact p257
    · exact p277
    · exact p653
    · exact p673
  · decide +kernel
  · decide +kernel
set_option maxHeartbeats 0 in
private theorem e1735454536 : QRep 8 1735454536 := by
  refine ⟨([137,163,223,251,257,367,491,757] : List ℕ).toFinset,?_,?_,?_⟩
  · intro p h
    simp only [List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact p137
    · exact p163
    · exact p223
    · exact p251
    · exact p257
    · exact p367
    · exact p491
    · exact p757
  · decide +kernel
  · decide +kernel
set_option maxHeartbeats 0 in
def Seed := ∀ q : ℕ,1417710511≤q → q≤1497710510 → q≠1423712395 → AvoidRep reserve 7 q
set_option maxHeartbeats 0 in
private theorem add7 (h : Seed) {q : ℕ} (rng : 1417710521≤q ∧ q≤1497710520 ∧ q≠1423712405) : QRep 8 q := by
  have raw:=h (q-10) (by omega) (by omega) (by omega)
  have got:=add_one_reserved raw (p:=7) (by decide +kernel) p7
  have price : w 7 = 10 := by decide +kernel
  rw [price,Nat.sub_add_cancel (by omega)] at got
  exact got
set_option maxHeartbeats 0 in
private theorem add367 (h : Seed) {q : ℕ} (rng : 1493298539≤q ∧ q≤1573298538 ∧ q≠1499300423) : QRep 8 q := by
  have raw:=h (q-75588028) (by omega) (by omega) (by omega)
  have got:=add_one_reserved raw (p:=367) (by decide +kernel) p367
  have price : w 367 = 75588028 := by decide +kernel
  rw [price,Nat.sub_add_cancel (by omega)] at got
  exact got
set_option maxHeartbeats 0 in
private theorem add439 (h : Seed) {q : ℕ} (rng : 1572466277≤q ∧ q≤1652466276 ∧ q≠1578468161) : QRep 8 q := by
  have raw:=h (q-154755766) (by omega) (by omega) (by omega)
  have got:=add_one_reserved raw (p:=439) (by decide +kernel) p439
  have price : w 439 = 154755766 := by decide +kernel
  rw [price,Nat.sub_add_cancel (by omega)] at got
  exact got
set_option maxHeartbeats 0 in
private theorem add487 (h : Seed) {q : ℕ} (rng : 1652081905≤q ∧ q≤1732081904 ∧ q≠1658083789) : QRep 8 q := by
  have raw:=h (q-234371394) (by omega) (by omega) (by omega)
  have got:=add_one_reserved raw (p:=487) (by decide +kernel) p487
  have price : w 487 = 234371394 := by decide +kernel
  rw [price,Nat.sub_add_cancel (by omega)] at got
  exact got
set_option maxHeartbeats 0 in
private theorem add523 (h : Seed) {q : ℕ} (rng : 1729452652≤q ∧ q≤1809452651 ∧ q≠1735454536) : QRep 8 q := by
  have raw:=h (q-311742141) (by omega) (by omega) (by omega)
  have got:=add_one_reserved raw (p:=523) (by decide +kernel) p523
  have price : w 523 = 311742141 := by decide +kernel
  rw [price,Nat.sub_add_cancel (by omega)] at got
  exact got
set_option maxHeartbeats 0 in
private theorem add547 (h : Seed) {q : ℕ} (rng : 1790735618≤q ∧ q≤1870735617 ∧ q≠1796737502) : QRep 8 q := by
  have raw:=h (q-373025107) (by omega) (by omega) (by omega)
  have got:=add_one_reserved raw (p:=547) (by decide +kernel) p547
  have price : w 547 = 373025107 := by decide +kernel
  rw [price,Nat.sub_add_cancel (by omega)] at got
  exact got
set_option maxHeartbeats 0 in
private theorem add571 (h : Seed) {q : ℕ} (rng : 1860638568≤q ∧ q≤1940638567 ∧ q≠1866640452) : QRep 8 q := by
  have raw:=h (q-442928057) (by omega) (by omega) (by omega)
  have got:=add_one_reserved raw (p:=571) (by decide +kernel) p571
  have price : w 571 = 442928057 := by decide +kernel
  rw [price,Nat.sub_add_cancel (by omega)] at got
  exact got
set_option maxHeartbeats 0 in
private theorem add593 (h : Seed) {q : ℕ} (rng : 1932948091≤q ∧ q≤2012948090 ∧ q≠1938949975) : QRep 8 q := by
  have raw:=h (q-515237580) (by omega) (by omega) (by omega)
  have got:=add_one_reserved raw (p:=593) (by decide +kernel) p593
  have price : w 593 = 515237580 := by decide +kernel
  rw [price,Nat.sub_add_cancel (by omega)] at got
  exact got
set_option maxHeartbeats 0 in
theorem original8 (h : Seed) (q : ℕ) (lo : 1417710521≤q) (hi : q≤1949626369) : QRep 8 q := by
  by_cases z1423712405 : q=1423712405
  · exact z1423712405 ▸ e1423712405
  by_cases z1499300423 : q=1499300423
  · exact z1499300423 ▸ e1499300423
  by_cases z1578468161 : q=1578468161
  · exact z1578468161 ▸ e1578468161
  by_cases z1658083789 : q=1658083789
  · exact z1658083789 ▸ e1658083789
  by_cases z1735454536 : q=1735454536
  · exact z1735454536 ▸ e1735454536
  have ranges : (1417710521≤q ∧ q≤1497710520 ∧ q≠1423712405) ∨ (1493298539≤q ∧ q≤1573298538 ∧ q≠1499300423) ∨ (1572466277≤q ∧ q≤1652466276 ∧ q≠1578468161) ∨ (1652081905≤q ∧ q≤1732081904 ∧ q≠1658083789) ∨ (1729452652≤q ∧ q≤1809452651 ∧ q≠1735454536) ∨ (1790735618≤q ∧ q≤1870735617 ∧ q≠1796737502) ∨ (1860638568≤q ∧ q≤1940638567 ∧ q≠1866640452) ∨ (1932948091≤q ∧ q≤2012948090 ∧ q≠1938949975) := by omega
  rcases ranges with h7|h367|h439|h487|h523|h547|h571|h593
  · exact add7 h h7
  · exact add367 h h367
  · exact add439 h h439
  · exact add487 h h487
  · exact add523 h h523
  · exact add547 h h547
  · exact add571 h h571
  · exact add593 h h593
end OMA.FourthBoundary.ReservedLow8

namespace OMA.FourthBoundary.ExtendedSeven
open OMA.FourthBoundary
private theorem p7 : Nat.Prime 7 ∧ 7≤7 := by norm_num
private theorem p13 : Nat.Prime 13 ∧ 7≤13 := by norm_num
private theorem p23 : Nat.Prime 23 ∧ 7≤23 := by norm_num
private theorem p113 : Nat.Prime 113 ∧ 7≤113 := by norm_num
private theorem p131 : Nat.Prime 131 ∧ 7≤131 := by norm_num
private theorem p149 : Nat.Prime 149 ∧ 7≤149 := by norm_num
private theorem p181 : Nat.Prime 181 ∧ 7≤181 := by norm_num
private theorem p239 : Nat.Prime 239 ∧ 7≤239 := by norm_num
private theorem p241 : Nat.Prime 241 ∧ 7≤241 := by norm_num
private theorem p251 : Nat.Prime 251 ∧ 7≤251 := by norm_num
private theorem p313 : Nat.Prime 313 ∧ 7≤313 := by norm_num
private theorem p337 : Nat.Prime 337 ∧ 7≤337 := by norm_num
private theorem p367 : Nat.Prime 367 ∧ 7≤367 := by norm_num
private theorem p373 : Nat.Prime 373 ∧ 7≤373 := by norm_num
private theorem p409 : Nat.Prime 409 ∧ 7≤409 := by norm_num
private theorem p439 : Nat.Prime 439 ∧ 7≤439 := by norm_num
private theorem p463 : Nat.Prime 463 ∧ 7≤463 := by norm_num
private theorem p503 : Nat.Prime 503 ∧ 7≤503 := by norm_num
private theorem p571 : Nat.Prime 571 ∧ 7≤571 := by norm_num
private theorem p599 : Nat.Prime 599 ∧ 7≤599 := by norm_num
private theorem p619 : Nat.Prime 619 ∧ 7≤619 := by norm_num
private theorem p659 : Nat.Prime 659 ∧ 7≤659 := by norm_num
private theorem p691 : Nat.Prime 691 ∧ 7≤691 := by norm_num
private theorem p727 : Nat.Prime 727 ∧ 7≤727 := by norm_num
theorem e1575795404 : QRep 7 1575795404 := by
  refine ⟨([23,239,313,337,367,571,691] : List ℕ).toFinset,?_,?_,?_⟩
  · intro p h
    simp only [List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact p23
    · exact p239
    · exact p313
    · exact p337
    · exact p367
    · exact p571
    · exact p691
  · decide +kernel
  · decide +kernel
theorem e1598052756 : QRep 7 1598052756 := by
  refine ⟨([7,241,251,337,463,599,659] : List ℕ).toFinset,?_,?_,?_⟩
  · intro p h
    simp only [List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact p7
    · exact p241
    · exact p251
    · exact p337
    · exact p463
    · exact p599
    · exact p659
  · decide +kernel
  · decide +kernel
theorem e1514149001 : QRep 7 1514149001 := by
  refine ⟨([13,131,149,367,409,439,727] : List ℕ).toFinset,?_,?_,?_⟩
  · intro p h
    simp only [List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact p13
    · exact p131
    · exact p149
    · exact p367
    · exact p409
    · exact p439
    · exact p727
  · decide +kernel
  · decide +kernel
theorem e1423712395 : QRep 7 1423712395 := by
  refine ⟨([113,181,251,373,503,571,619] : List ℕ).toFinset,?_,?_,?_⟩
  · intro p h
    simp only [List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact p113
    · exact p181
    · exact p251
    · exact p373
    · exact p503
    · exact p571
    · exact p619
  · decide +kernel
  · decide +kernel
def exceptions : List ℕ := [1423712395,1514149001,1575795404,1598052756]
theorem with_holes (seed : ∀ q : ℕ,1417710511≤q → q≤1599762739 → q∉exceptions → AvoidRep ReservedLow8.reserve 7 q) (q : ℕ) (lo : 1417710521≤q) (hi : q≤1599762739) : QRep 7 q := by
  by_cases mem : q∈exceptions
  · simp only [exceptions,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl
    · exact e1423712395
    · exact e1514149001
    · exact e1575795404
    · exact e1598052756
  · exact forget_avoid (seed q (by omega) hi mem)
end OMA.FourthBoundary.ExtendedSeven

namespace OMA.FourthBoundary

/-- The four original boundary ranges follow from the two restricted seeds and their two shorter edges. -/
theorem four_edge_criterion (seed69 : ReservedHigh69.Seed) (seed8 : ReservedLow8.Seed)
    (edge71 : ∀ q : ℕ,1417710522≤q → q<1445006974 → QRep 6 q ∨ QRep 71 q)
    (edge7 : ∀ q : ℕ,1417710521≤q → q<1599762740 → QRep 7 q) :
    ∀ k q : ℕ,5≤k → k≤8 → (if k≤6 then 1417710522 else 1417710521)≤q →
      q≤(if k=5 then 1528486176 else if k=6 then 1659379393 else if k=7 then 1803159181 else 1949626369) →
      QRep k q ∨ QRep (k+65) q := by
  intro k q low high hq hq'
  have casesk : k=5 ∨ k=6 ∨ k=7 ∨ k=8 := by omega
  rcases casesk with rfl|rfl|rfl|rfl
  · right;exact ReservedHigh69.coverage70 seed69 q hq hq'
  · exact ReservedHigh69.original71 seed69 edge71 q hq hq'
  · exact ReservedHigh69.original7 seed69 (fun q l h=>Or.inl (edge7 q l h)) q hq hq'
  · left;exact ReservedLow8.original8 seed8 q hq hq'

end OMA.FourthBoundary

namespace OMA.FourthBoundary
def Fixed (P : Finset ℕ) (K c b : ℕ) : Prop :=
   ∃ t ⊆ P, t.card+c=K ∧ ∑ p ∈ t,w p = b

end OMA.FourthBoundary

namespace OMA.FourthBoundary

/-- Each pair shifts an authenticated core row with a disjoint fixed tail. -/
def flatBits (core : ℕ → Row) (o len : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (j,b)::ls => align (core j) b o len ||| flatBits core o len ls

theorem flatBits_sound {P T : Finset ℕ} {K : ℕ} (sep : Disjoint P T)
    (pr₁ : ∀ p∈P,p.Prime ∧ 7≤p) (pr₂ : ∀ p∈T,p.Prime ∧ 7≤p)
    (core : ℕ → Row) (card : ℕ → ℕ) (good : ∀ j, Good P (card j) (core j))
    (o len : ℕ) (parts : List (ℕ × ℕ))
    (fixed : ∀ x∈parts, Fixed T K (card x.1) x.2) {i : ℕ}
    (bit : (flatBits core o len parts).testBit i = true) : QRep K (o+i) := by
  induction parts with
  | nil => simp [flatBits] at bit
  | cons x l ih =>
    obtain ⟨j,b⟩:=x
    rw [flatBits,Nat.testBit_or,Bool.or_eq_true] at bit
    rcases bit with hit|other
    · obtain ⟨u,hu,eq⟩:=bit_align hit
      obtain ⟨s,hs,cs,ws⟩:=good j u hu
      obtain ⟨t,ht,ct,wt⟩:=fixed (j,b) (by simp)
      change t.card + card j = K at ct
      change ∑ p ∈ t,w p = b at wt
      have disj : Disjoint s t := sep.mono hs ht
      refine ⟨s∪t,?_,?_,?_⟩
      · intro p hp
        rcases Finset.mem_union.mp hp with h|h
        · exact pr₁ p (hs h)
        · exact pr₂ p (ht h)
      · rw [Finset.card_union_of_disjoint disj,cs];omega
      · rw [Finset.sum_union disj,ws,wt,eq];omega
    · exact ih (fun x h => fixed x (List.mem_cons_of_mem _ h)) other

theorem split_prime_pool (n : ℕ) : Disjoint (primePool n).toFinset (supply.drop n).toFinset := by
  have hn : (supply.take n ++ supply.drop n).Nodup := by rw [List.take_append_drop];exact supply_nodup
  apply Finset.disjoint_left.mpr
  intro p h k
  exact (List.nodup_append.mp hn).2.2 p (List.mem_reverse.mp (List.mem_toFinset.mp h)) p (List.mem_toFinset.mp k) rfl

end OMA.FourthBoundary

namespace OMA.FourthBoundary

/-- Filter the fixed, authenticated prime supply before forming a variable core. -/
def available (R : Finset ℕ) := supply.filter (fun p => decide (p∉R))
def earlyPool (R : Finset ℕ) (n : ℕ) := ((available R).take n).reverse

theorem available_nodup (R : Finset ℕ) : (available R).Nodup := supply_nodup.filter _
theorem early_nodup (R : Finset ℕ) (n : ℕ) : (earlyPool R n).Nodup :=
  List.nodup_reverse.mpr ((available_nodup R).take)

theorem early_disjoint (R : Finset ℕ) (n : ℕ) :
    Disjoint (earlyPool R n).toFinset ((available R).drop n).toFinset := by
  have hn : ((available R).take n ++ (available R).drop n).Nodup := by
    rw [List.take_append_drop];exact available_nodup R
  apply Finset.disjoint_left.mpr
  intro p h k
  exact (List.nodup_append.mp hn).2.2 p (List.mem_reverse.mp (List.mem_toFinset.mp h)) p (List.mem_toFinset.mp k) rfl

structure WordProof (P : ℕ → Prop) where
  bits : ℕ
  sound : ∀ i, bits.testBit i = true → P i

def wordUnion {P : ℕ → Prop} : List (WordProof P) → ℕ
  | [] => 0
  | a::ls => a.bits ||| wordUnion ls

theorem wordUnion_sound {P : ℕ → Prop} (ls : List (WordProof P)) {i : ℕ}
    (h : (wordUnion ls).testBit i=true) : P i := by
  induction ls with
  | nil => simp [wordUnion] at h
  | cons a l ih =>
    rw [wordUnion,Nat.testBit_or,Bool.or_eq_true] at h
    exact h.elim (a.sound i) ih

end OMA.FourthBoundary

namespace OMA.FourthBoundary

/-- A new prime can be skipped or taken exactly once. The two input rows may have unrelated starting indices. -/
def twoRows (p o len : ℕ) (skip take : Row) : Row :=
  ⟨o,align skip 0 o len ||| align take (w p) o len⟩

theorem always_zero (P : Finset ℕ) (k : ℕ) : Good P k zeroRow := by
  intro i h;simp [zeroRow] at h

theorem twoRows_good {P : Finset ℕ} {k p : ℕ} (fresh : p∉P) {skip take : Row}
    (sg : Good P (k+1) skip) (tg : Good P k take) (o len : ℕ) :
    Good (insert p P) (k+1) (twoRows p o len skip take) := by
  intro i hi
  change (align skip 0 o len ||| align take (w p) o len).testBit i=true at hi
  change Hits (insert p P) (k+1) (o+i)
  rw [Nat.testBit_or,Bool.or_eq_true] at hi
  rcases hi with h|h
  · obtain ⟨u,hb,eq⟩:=bit_align h
    obtain ⟨s,hs,cs,ws⟩:=sg u hb
    exact ⟨s,hs.trans (Finset.subset_insert p P),cs,by simpa only [Nat.add_zero] using ws.trans (by omega)⟩
  · obtain ⟨u,hb,eq⟩:=bit_align h
    obtain ⟨s,hs,cs,ws⟩:=tg u hb
    have new : p∉s:=fun h => fresh (hs h)
    exact ⟨insert p s,Finset.insert_subset_insert p hs,by simp [Finset.card_insert_of_notMem new,cs],
      by rw [Finset.sum_insert new,ws,eq];omega⟩

/-- The reflected value is a proposed literal and this theorem transports its independently checked equality. -/
theorem pack_good {P k} {raw : Row} {v : ℕ} (pr : Good P k raw) (h : raw.bits=v) :
    Good P k ⟨raw.origin,v⟩ := by
  intro i bit
  apply pr i
  rwa [h]

end OMA.FourthBoundary

namespace OMA.FourthBoundary.WideSeven
open Finset

abbrev Bank := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ
def seed : Bank := (0,0,0,0,0,0)

def entry (s : Bank) : ℕ → ℕ
  | 0 => 1
  | 1 => s.1
  | 2 => s.2.1
  | 3 => s.2.2.1
  | 4 => s.2.2.2.1
  | 5 => s.2.2.2.2.1
  | 6 => s.2.2.2.2.2
  | _ => 0

def place (cap delta dst src : ℕ) : ℕ :=
  if cap < delta then dst else
    let width := cap-delta+1
    let old := if src >>> width = 0 then src else src &&& mask width
    dst ||| (old <<< delta)

def update (cap p : ℕ) (s : Bank) : Bank :=
  (place (cap/6) (w p) s.1 1,
   place (cap*2/6) (w p) s.2.1 s.1,
   place (cap*3/6) (w p) s.2.2.1 s.2.1,
   place (cap*4/6) (w p) s.2.2.2.1 s.2.2.1,
   place (cap*5/6) (w p) s.2.2.2.2.1 s.2.2.2.1,
   place (cap*6/6) (w p) s.2.2.2.2.2 s.2.2.2.2.1)

def extend (cap : ℕ) : List ℕ → Bank → Bank
  | [], s => s
  | p::ps, s => update cap p (extend cap ps s)

theorem extend_append (cap : ℕ) (a b : List ℕ) (s : Bank) :
    extend cap (a++b) s=extend cap a (extend cap b s) := by
  induction a with
  | nil => rfl
  | cons p ps ih => simp only [List.cons_append,extend,ih]

def Sound (ps : Finset ℕ) (s : Bank) := ∀ k q, k≤6 → (entry s k).testBit q=true → Hits ps k q

private theorem origin (P : Finset ℕ) (q : ℕ) (h : (1:ℕ).testBit q=true) : Hits P 0 q := by
  obtain rfl := Nat.testBit_one_eq_true_iff_self_eq_zero.mp h
  exact ⟨∅,empty_subset _,by simp,by simp⟩

private theorem seed_ok : Sound ∅ seed := by
  intro k q hk h
  cases k with
  | zero => exact origin _ _ h
  | succ k =>
    have sk : k≤5 := by omega
    interval_cases k <;> simp [entry,seed] at h

private theorem from_place {cap d a b i : ℕ} (h : (place cap d a b).testBit i=true) :
    a.testBit i=true ∨ (d ≤ i ∧ b.testBit (i-d)=true) := by
  unfold place at h
  split at h
  · exact Or.inl h
  · simp only at h
    rw [Nat.testBit_lor,Bool.or_eq_true,Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at h
    rcases h with h | ⟨dle,bit⟩
    · exact Or.inl h
    · right
      refine ⟨dle,?_⟩
      split at bit
      · exact bit
      · rw [Nat.testBit_land,Bool.and_eq_true] at bit
        exact bit.1

private theorem advance {cap p : ℕ} {P : Finset ℕ} {old : Bank} (fresh : p∉P) (so : Sound P old) :
    Sound (insert p P) (update cap p old) := by
  intro k q hk hit
  cases k with
  | zero => exact origin _ _ hit
  | succ k =>
    have sk : k≤5 := by omega
    have eq : entry (update cap p old) (k+1)=place (cap*(k+1)/6) (w p) (entry old (k+1)) (entry old k) := by
      interval_cases k <;> simp [entry,update]
    rw [eq] at hit
    rcases from_place hit with h | ⟨le,h⟩
    · obtain ⟨t,sub,cn,sm⟩ := so (k+1) q hk h
      exact ⟨t,sub.trans (subset_insert _ _),cn,sm⟩
    · obtain ⟨t,sub,cn,sm⟩ := so k (q-w p) (by omega) h
      have new : p∉t := fun mem => fresh (sub mem)
      exact ⟨insert p t,insert_subset_insert p sub,by simp [card_insert_of_notMem new,cn],by rw [sum_insert new,sm];omega⟩

theorem sound (cap : ℕ) (ps : List ℕ) (ok : ps.Nodup) : Sound ps.toFinset (extend cap ps seed) := by
  induction ps with
  | nil => exact seed_ok
  | cons p ps ih =>
    obtain ⟨fresh,nd⟩ := List.nodup_cons.mp ok
    simpa only [extend,List.toFinset_cons] using advance (cap:=cap) (p:=p) (by simpa using fresh) (ih nd)

end OMA.FourthBoundary.WideSeven

namespace OMA.FourthBoundary.WideSeven.Bank88
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
def g24 : List ℕ := [107,103,101,97,89,83,79,73,71,67,61,59,53,47,43,41,37,31,29,23,19,17,13,11]
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
def s24 : Bank := eval% extend 350000000 g24 seed
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem edge24 : s24=extend 350000000 g24 seed := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
def p24 : List ℕ := g24
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
theorem correct24 : s24=extend 350000000 p24 seed := edge24
end OMA.FourthBoundary.WideSeven.Bank88

namespace OMA.FourthBoundary.WideSeven.Bank88
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
def g40 : List ℕ := [193,191,181,179,173,167,163,157,151,149,139,137,131,127,113,109]
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
def s40 : Bank := eval% extend 350000000 g40 s24
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem edge40 : s40=extend 350000000 g40 s24 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
def p40 : List ℕ := g40 ++ p24
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
theorem correct40 : s40=extend 350000000 p40 seed := by
  rw [p40,extend_append,← correct24]; exact edge40
end OMA.FourthBoundary.WideSeven.Bank88

namespace OMA.FourthBoundary.WideSeven.Bank88
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
def g52 : List ℕ := [263,257,251,241,239,233,229,227,223,211,199,197]
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
def s52 : Bank := eval% extend 350000000 g52 s40
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem edge52 : s52=extend 350000000 g52 s40 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
def p52 : List ℕ := g52 ++ p40
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
theorem correct52 : s52=extend 350000000 p52 seed := by
  rw [p52,extend_append,← correct40]; exact edge52
end OMA.FourthBoundary.WideSeven.Bank88

namespace OMA.FourthBoundary.WideSeven.Bank88
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
def g56 : List ℕ := [281,277,271,269]
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
def s56 : Bank := eval% extend 350000000 g56 s52
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem e56_0 : s56.1=(extend 350000000 g56 s52).1 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem e56_1 : s56.2.1=(extend 350000000 g56 s52).2.1 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem e56_2 : s56.2.2.1=(extend 350000000 g56 s52).2.2.1 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem e56_3 : s56.2.2.2.1=(extend 350000000 g56 s52).2.2.2.1 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem e56_4 : s56.2.2.2.2.1=(extend 350000000 g56 s52).2.2.2.2.1 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem e56_5 : s56.2.2.2.2.2=(extend 350000000 g56 s52).2.2.2.2.2 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem edge56 : s56=extend 350000000 g56 s52 := Prod.ext e56_0 (Prod.ext e56_1 (Prod.ext e56_2 (Prod.ext e56_3 (Prod.ext e56_4 (e56_5)))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
def p56 : List ℕ := g56 ++ p52
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
theorem correct56 : s56=extend 350000000 p56 seed := by
  rw [p56,extend_append,← correct52]; exact edge56
end OMA.FourthBoundary.WideSeven.Bank88

namespace OMA.FourthBoundary.WideSeven.Bank88
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
def g60 : List ℕ := [311,307,293,283]
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
def s60 : Bank := eval% extend 350000000 g60 s56
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem e60_0 : s60.1=(extend 350000000 g60 s56).1 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem e60_1 : s60.2.1=(extend 350000000 g60 s56).2.1 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem e60_2 : s60.2.2.1=(extend 350000000 g60 s56).2.2.1 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem e60_3 : s60.2.2.2.1=(extend 350000000 g60 s56).2.2.2.1 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem e60_4 : s60.2.2.2.2.1=(extend 350000000 g60 s56).2.2.2.2.1 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem e60_5 : s60.2.2.2.2.2=(extend 350000000 g60 s56).2.2.2.2.2 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem edge60 : s60=extend 350000000 g60 s56 := Prod.ext e60_0 (Prod.ext e60_1 (Prod.ext e60_2 (Prod.ext e60_3 (Prod.ext e60_4 (e60_5)))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
def p60 : List ℕ := g60 ++ p56
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
theorem correct60 : s60=extend 350000000 p60 seed := by
  rw [p60,extend_append,← correct56]; exact edge60
end OMA.FourthBoundary.WideSeven.Bank88

namespace OMA.FourthBoundary.WideSeven.Bank88
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
def g64 : List ℕ := [337,331,317,313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
def s64 : Bank := eval% extend 350000000 g64 s60
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem e64_0 : s64.1=(extend 350000000 g64 s60).1 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem e64_1 : s64.2.1=(extend 350000000 g64 s60).2.1 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem e64_2 : s64.2.2.1=(extend 350000000 g64 s60).2.2.1 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem e64_3 : s64.2.2.2.1=(extend 350000000 g64 s60).2.2.2.1 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem e64_4 : s64.2.2.2.2.1=(extend 350000000 g64 s60).2.2.2.2.1 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem e64_5 : s64.2.2.2.2.2=(extend 350000000 g64 s60).2.2.2.2.2 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem edge64 : s64=extend 350000000 g64 s60 := Prod.ext e64_0 (Prod.ext e64_1 (Prod.ext e64_2 (Prod.ext e64_3 (Prod.ext e64_4 (e64_5)))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
def p64 : List ℕ := g64 ++ p60
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
theorem correct64 : s64=extend 350000000 p64 seed := by
  rw [p64,extend_append,← correct60]; exact edge64
end OMA.FourthBoundary.WideSeven.Bank88

namespace OMA.FourthBoundary.WideSeven.Bank88
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
def g68 : List ℕ := [359,353,349,347]
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
def s68 : Bank := eval% extend 350000000 g68 s64
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem e68_0 : s68.1=(extend 350000000 g68 s64).1 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem e68_1 : s68.2.1=(extend 350000000 g68 s64).2.1 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem e68_2 : s68.2.2.1=(extend 350000000 g68 s64).2.2.1 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem e68_3 : s68.2.2.2.1=(extend 350000000 g68 s64).2.2.2.1 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem e68_4 : s68.2.2.2.2.1=(extend 350000000 g68 s64).2.2.2.2.1 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem e68_5 : s68.2.2.2.2.2=(extend 350000000 g68 s64).2.2.2.2.2 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem edge68 : s68=extend 350000000 g68 s64 := Prod.ext e68_0 (Prod.ext e68_1 (Prod.ext e68_2 (Prod.ext e68_3 (Prod.ext e68_4 (e68_5)))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
def p68 : List ℕ := g68 ++ p64
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
theorem correct68 : s68=extend 350000000 p68 seed := by
  rw [p68,extend_append,← correct64]; exact edge68
end OMA.FourthBoundary.WideSeven.Bank88

namespace OMA.FourthBoundary.WideSeven.Bank88
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
def g71 : List ℕ := [383,379,373]
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
def s71 : Bank := eval% extend 350000000 g71 s68
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem e71_0 : s71.1=(extend 350000000 g71 s68).1 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem e71_1 : s71.2.1=(extend 350000000 g71 s68).2.1 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem e71_2 : s71.2.2.1=(extend 350000000 g71 s68).2.2.1 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem e71_3 : s71.2.2.2.1=(extend 350000000 g71 s68).2.2.2.1 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem e71_4 : s71.2.2.2.2.1=(extend 350000000 g71 s68).2.2.2.2.1 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem e71_5 : s71.2.2.2.2.2=(extend 350000000 g71 s68).2.2.2.2.2 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem edge71 : s71=extend 350000000 g71 s68 := Prod.ext e71_0 (Prod.ext e71_1 (Prod.ext e71_2 (Prod.ext e71_3 (Prod.ext e71_4 (e71_5)))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
def p71 : List ℕ := g71 ++ p68
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
theorem correct71 : s71=extend 350000000 p71 seed := by
  rw [p71,extend_append,← correct68]; exact edge71
end OMA.FourthBoundary.WideSeven.Bank88

namespace OMA.FourthBoundary.WideSeven.Bank88
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
def g74 : List ℕ := [401,397,389]
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
def s74 : Bank := eval% extend 350000000 g74 s71
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem e74_0 : s74.1=(extend 350000000 g74 s71).1 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem e74_1 : s74.2.1=(extend 350000000 g74 s71).2.1 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem e74_2 : s74.2.2.1=(extend 350000000 g74 s71).2.2.1 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem e74_3 : s74.2.2.2.1=(extend 350000000 g74 s71).2.2.2.1 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem e74_4 : s74.2.2.2.2.1=(extend 350000000 g74 s71).2.2.2.2.1 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem e74_5 : s74.2.2.2.2.2=(extend 350000000 g74 s71).2.2.2.2.2 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem edge74 : s74=extend 350000000 g74 s71 := Prod.ext e74_0 (Prod.ext e74_1 (Prod.ext e74_2 (Prod.ext e74_3 (Prod.ext e74_4 (e74_5)))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
def p74 : List ℕ := g74 ++ p71
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
theorem correct74 : s74=extend 350000000 p74 seed := by
  rw [p74,extend_append,← correct71]; exact edge74
end OMA.FourthBoundary.WideSeven.Bank88

namespace OMA.FourthBoundary.WideSeven.Bank88
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
def g77 : List ℕ := [421,419,409]
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
def s77 : Bank := eval% extend 350000000 g77 s74
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem e77_0 : s77.1=(extend 350000000 g77 s74).1 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem e77_1 : s77.2.1=(extend 350000000 g77 s74).2.1 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem e77_2 : s77.2.2.1=(extend 350000000 g77 s74).2.2.1 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem e77_3 : s77.2.2.2.1=(extend 350000000 g77 s74).2.2.2.1 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem e77_4 : s77.2.2.2.2.1=(extend 350000000 g77 s74).2.2.2.2.1 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem e77_5 : s77.2.2.2.2.2=(extend 350000000 g77 s74).2.2.2.2.2 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem edge77 : s77=extend 350000000 g77 s74 := Prod.ext e77_0 (Prod.ext e77_1 (Prod.ext e77_2 (Prod.ext e77_3 (Prod.ext e77_4 (e77_5)))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
def p77 : List ℕ := g77 ++ p74
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
theorem correct77 : s77=extend 350000000 p77 seed := by
  rw [p77,extend_append,← correct74]; exact edge77
end OMA.FourthBoundary.WideSeven.Bank88

namespace OMA.FourthBoundary.WideSeven.Bank88
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
def g80 : List ℕ := [443,433,431]
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
def s80 : Bank := eval% extend 350000000 g80 s77
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem e80_0 : s80.1=(extend 350000000 g80 s77).1 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem e80_1 : s80.2.1=(extend 350000000 g80 s77).2.1 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem e80_2 : s80.2.2.1=(extend 350000000 g80 s77).2.2.1 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem e80_3 : s80.2.2.2.1=(extend 350000000 g80 s77).2.2.2.1 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem e80_4 : s80.2.2.2.2.1=(extend 350000000 g80 s77).2.2.2.2.1 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem e80_5 : s80.2.2.2.2.2=(extend 350000000 g80 s77).2.2.2.2.2 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem edge80 : s80=extend 350000000 g80 s77 := Prod.ext e80_0 (Prod.ext e80_1 (Prod.ext e80_2 (Prod.ext e80_3 (Prod.ext e80_4 (e80_5)))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
def p80 : List ℕ := g80 ++ p77
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
theorem correct80 : s80=extend 350000000 p80 seed := by
  rw [p80,extend_append,← correct77]; exact edge80
end OMA.FourthBoundary.WideSeven.Bank88

namespace OMA.FourthBoundary.WideSeven.Bank88
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
def g82 : List ℕ := [457,449]
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
def s82 : Bank := eval% extend 350000000 g82 s80
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem e82_0 : s82.1=(extend 350000000 g82 s80).1 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem e82_1 : s82.2.1=(extend 350000000 g82 s80).2.1 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem e82_2 : s82.2.2.1=(extend 350000000 g82 s80).2.2.1 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem e82_3 : s82.2.2.2.1=(extend 350000000 g82 s80).2.2.2.1 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem e82_4 : s82.2.2.2.2.1=(extend 350000000 g82 s80).2.2.2.2.1 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem e82_5 : s82.2.2.2.2.2=(extend 350000000 g82 s80).2.2.2.2.2 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem edge82 : s82=extend 350000000 g82 s80 := Prod.ext e82_0 (Prod.ext e82_1 (Prod.ext e82_2 (Prod.ext e82_3 (Prod.ext e82_4 (e82_5)))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
def p82 : List ℕ := g82 ++ p80
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
theorem correct82 : s82=extend 350000000 p82 seed := by
  rw [p82,extend_append,← correct80]; exact edge82
end OMA.FourthBoundary.WideSeven.Bank88

namespace OMA.FourthBoundary.WideSeven.Bank88
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
def g84 : List ℕ := [463,461]
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
def s84 : Bank := eval% extend 350000000 g84 s82
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem e84_0 : s84.1=(extend 350000000 g84 s82).1 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem e84_1 : s84.2.1=(extend 350000000 g84 s82).2.1 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem e84_2 : s84.2.2.1=(extend 350000000 g84 s82).2.2.1 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem e84_3 : s84.2.2.2.1=(extend 350000000 g84 s82).2.2.2.1 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem e84_4 : s84.2.2.2.2.1=(extend 350000000 g84 s82).2.2.2.2.1 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem e84_5 : s84.2.2.2.2.2=(extend 350000000 g84 s82).2.2.2.2.2 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem edge84 : s84=extend 350000000 g84 s82 := Prod.ext e84_0 (Prod.ext e84_1 (Prod.ext e84_2 (Prod.ext e84_3 (Prod.ext e84_4 (e84_5)))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
def p84 : List ℕ := g84 ++ p82
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
theorem correct84 : s84=extend 350000000 p84 seed := by
  rw [p84,extend_append,← correct82]; exact edge84
end OMA.FourthBoundary.WideSeven.Bank88

namespace OMA.FourthBoundary.WideSeven.Bank88
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
def g86 : List ℕ := [479,467]
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
def s86 : Bank := eval% extend 350000000 g86 s84
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem e86_0 : s86.1=(extend 350000000 g86 s84).1 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem e86_1 : s86.2.1=(extend 350000000 g86 s84).2.1 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem e86_2 : s86.2.2.1=(extend 350000000 g86 s84).2.2.1 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem e86_3 : s86.2.2.2.1=(extend 350000000 g86 s84).2.2.2.1 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem e86_4 : s86.2.2.2.2.1=(extend 350000000 g86 s84).2.2.2.2.1 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem e86_5 : s86.2.2.2.2.2=(extend 350000000 g86 s84).2.2.2.2.2 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem edge86 : s86=extend 350000000 g86 s84 := Prod.ext e86_0 (Prod.ext e86_1 (Prod.ext e86_2 (Prod.ext e86_3 (Prod.ext e86_4 (e86_5)))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
def p86 : List ℕ := g86 ++ p84
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
theorem correct86 : s86=extend 350000000 p86 seed := by
  rw [p86,extend_append,← correct84]; exact edge86
end OMA.FourthBoundary.WideSeven.Bank88

namespace OMA.FourthBoundary.WideSeven.Bank88
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
def g88 : List ℕ := [499,491]
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
def s88 : Bank := eval% extend 350000000 g88 s86
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem e88_0 : s88.1=(extend 350000000 g88 s86).1 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem e88_1 : s88.2.1=(extend 350000000 g88 s86).2.1 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem e88_2 : s88.2.2.1=(extend 350000000 g88 s86).2.2.1 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem e88_3 : s88.2.2.2.1=(extend 350000000 g88 s86).2.2.2.1 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem e88_4 : s88.2.2.2.2.1=(extend 350000000 g88 s86).2.2.2.2.1 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem e88_5 : s88.2.2.2.2.2=(extend 350000000 g88 s86).2.2.2.2.2 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem edge88 : s88=extend 350000000 g88 s86 := Prod.ext e88_0 (Prod.ext e88_1 (Prod.ext e88_2 (Prod.ext e88_3 (Prod.ext e88_4 (e88_5)))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
def p88 : List ℕ := g88 ++ p86
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
theorem correct88 : s88=extend 350000000 p88 seed := by
  rw [p88,extend_append,← correct86]; exact edge88
end OMA.FourthBoundary.WideSeven.Bank88

namespace OMA.FourthBoundary.WideSeven.Bank88
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
theorem pool : p88=earlyPool ReservedLow8.reserve 88 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
def core (j : ℕ) : Row := if j≤6 then ⟨0,entry s88 j⟩ else zeroRow
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
theorem good (j : ℕ) : Good (earlyPool ReservedLow8.reserve 88).toFinset j (core j) := by
  by_cases hj : j≤6
  · have sol := sound 350000000 (earlyPool ReservedLow8.reserve 88) (early_nodup _ _)
    rw [← pool,← correct88] at sol
    intro i h
    simp only [core,hj,if_pos,Nat.zero_add] at h ⊢
    rw [← pool]
    exact sol j i hj h
  · simpa only [core,hj,if_false] using always_zero (earlyPool ReservedLow8.reserve 88).toFinset j
end OMA.FourthBoundary.WideSeven.Bank88

namespace OMA.FourthBoundary

theorem word_skip {P : ℕ → Prop} {lo len q : ℕ} (data : List (WordProof P)) (holes : List ℕ)
    (check : wordUnion data ||| cut (listedBits lo holes) len = mask len)
    (lower : lo≤q) (upper : q<lo+len) (ok : q∉holes) : P (q-lo) := by
  have atq : (mask len).testBit (q-lo) = true := by
    simp [mask,Nat.shiftLeft_eq,Nat.testBit_two_pow_sub_one];omega
  rw [←check,Nat.testBit_or,Bool.or_eq_true] at atq
  rcases atq with h|h
  · exact wordUnion_sound data h
  · rw [cut,Nat.testBit_and,Bool.and_eq_true] at h
    have listed:=listedBits_mem holes h.1
    rw [Nat.add_sub_of_le lower] at listed
    exact (ok listed).elim

end OMA.FourthBoundary

namespace OMA.FourthBoundary

/-- A bit per eligible prime lets short tails certify pool membership in one test per chosen prime. -/
def primeBits : List ℕ → ℕ
  | [] => 0
  | p::ps => (1 <<< p) ||| primeBits ps

theorem primeBits_mem (ps : List ℕ) (p : ℕ) (h : (primeBits ps).testBit p=true) : p∈ps := by
  induction ps with
  | nil => simp [primeBits] at h
  | cons x l ih =>
    rw [primeBits,Nat.testBit_or,Bool.or_eq_true] at h
    rcases h with a|b
    · rw [Nat.testBit_shiftLeft,Bool.and_eq_true] at a
      have rel:=of_decide_eq_true a.1
      have zero:=Nat.testBit_one_eq_true_iff_self_eq_zero.mp a.2
      exact List.mem_cons.mpr (Or.inl (by omega))
    · exact List.mem_cons_of_mem _ (ih b)

def smallSum : List ℕ → ℕ
  | [] => 0
  | p::ps => w p+smallSum ps

private theorem smallSum_ok {ps : List ℕ} (nd : ps.Nodup) : (∑ p∈ps.toFinset,w p)=smallSum ps := by
  induction ps with
  | nil => simp [smallSum]
  | cons p l ih =>
    obtain ⟨fresh,no⟩:=List.nodup_cons.mp nd
    have h : p∉l.toFinset:=fun hp=>fresh (List.mem_toFinset.mp hp)
    rw [List.toFinset_cons,Finset.sum_insert h,ih no,smallSum]

abbrev ShortRec := ℕ × ℕ × List ℕ

def shortCheck (allowed : ℕ) (card : ℕ → ℕ) (K : ℕ) (r : ShortRec) : Bool :=
  decide r.2.2.Nodup && r.2.2.all (fun p => allowed.testBit p) &&
  decide (r.2.2.length+card r.1=K) && decide (smallSum r.2.2=r.2.1)

private theorem shortFixed {ps : List ℕ} {allowed : ℕ} (bound : allowed=primeBits ps) (card : ℕ → ℕ)
    (K : ℕ) (data : List ShortRec) (auth : data.all (shortCheck allowed card K)=true) :
    ∀ e∈data.map (fun x => (x.1,x.2.1)),Fixed ps.toFinset K (card e.1) e.2 := by
  intro e he
  obtain ⟨x,hx,rfl⟩:=List.mem_map.mp he
  have valid:=List.all_eq_true.mp auth x hx
  simp only [shortCheck,Bool.and_eq_true,decide_eq_true_eq] at valid
  rcases valid with ⟨⟨⟨nd,members⟩,count⟩,cost⟩
  refine ⟨x.2.2.toFinset,?_,?_,?_⟩
  · intro p hp
    have bit:=List.all_eq_true.mp members p (List.mem_toFinset.mp hp)
    rw [bound] at bit
    exact List.mem_toFinset.mpr (primeBits_mem ps p bit)
  · simpa only [List.toFinset_card_of_nodup nd] using count
  · exact (smallSum_ok nd).trans cost

def shortPlain {N K} (allowed : ℕ) (bound : allowed=primeBits (supply.drop N))
    (core : ℕ → Row) (card : ℕ → ℕ) (good : ∀ j,Good (primePool N).toFinset (card j) (core j))
    (o len : ℕ) (data : List ShortRec) (auth : data.all (shortCheck allowed card K)=true)
    (bits : ℕ) (eq : bits=flatBits core o len (data.map (fun x => (x.1,x.2.1)))) :
    WordProof (fun i => QRep K (o+i)) := by
  refine ⟨bits,?_⟩
  intro i h
  rw [eq] at h
  exact flatBits_sound (split_prime_pool N) (fun p hp => primePool_prime _ p (List.mem_toFinset.mp hp))
    (fun _ hp => supply_prime (List.mem_of_mem_drop (List.mem_toFinset.mp hp))) core card good o len _
    (shortFixed bound card K data auth) h

private theorem avoidCombine {R n K} (core : ℕ → Row) (card : ℕ → ℕ)
    (good : ∀ j,Good (earlyPool R n).toFinset (card j) (core j)) (o len : ℕ) (parts : List (ℕ × ℕ))
    (fixed : ∀ e∈parts,Fixed ((available R).drop n).toFinset K (card e.1) e.2) {i : ℕ}
    (h : (flatBits core o len parts).testBit i=true) : AvoidRep R K (o+i) := by
  induction parts with
  | nil => simp [flatBits] at h
  | cons x xs ih =>
    obtain ⟨j,b⟩:=x
    rw [flatBits,Nat.testBit_or,Bool.or_eq_true] at h
    rcases h with hit|later
    · obtain ⟨u,bit,eq⟩:=bit_align hit
      obtain ⟨s,hs,cs,ws⟩:=good j u bit
      obtain ⟨t,ht,ct,wt⟩:=fixed (j,b) (by simp)
      change t.card+card j=K at ct
      change ∑ p∈t,w p = b at wt
      have ds : Disjoint s t := (early_disjoint R n).mono hs ht
      have inside : ∀ p∈s∪t,p∈available R := by
        intro p hp
        rcases Finset.mem_union.mp hp with first|last
        · exact List.mem_of_mem_take (List.mem_reverse.mp (List.mem_toFinset.mp (hs first)))
        · exact List.mem_of_mem_drop (List.mem_toFinset.mp (ht last))
      refine ⟨s∪t,?_,?_,?_,?_⟩
      · exact fun p hp => supply_prime (List.mem_filter.mp (inside p hp)).1
      · rw [Finset.card_union_of_disjoint ds,cs];omega
      · rw [Finset.sum_union ds,ws,wt,eq];omega
      · apply Finset.disjoint_left.mpr
        intro p hp hr
        exact (of_decide_eq_true (List.mem_filter.mp (inside p hp)).2) hr
    · exact ih (fun x hx=>fixed x (List.mem_cons_of_mem _ hx)) later

def shortAvoid {N K} (R : Finset ℕ) (allowed : ℕ) (bound : allowed=primeBits ((available R).drop N))
    (core : ℕ → Row) (card : ℕ → ℕ) (good : ∀ j,Good (earlyPool R N).toFinset (card j) (core j))
    (o len : ℕ) (data : List ShortRec) (auth : data.all (shortCheck allowed card K)=true)
    (bits : ℕ) (eq : bits=flatBits core o len (data.map (fun x => (x.1,x.2.1)))) :
    WordProof (fun i => AvoidRep R K (o+i)) := by
  refine ⟨bits,?_⟩
  intro i h
  rw [eq] at h
  exact avoidCombine core card good o len _ (shortFixed bound card K data auth) h

theorem word_six {lo len : ℕ} (data : List (WordProof (fun i=>QRep 71 (lo+i))))
    (check : wordUnion data ||| cut (listedBits lo sixQs) len = mask len)
    {q : ℕ} (lower : lo≤q) (upper : q<lo+len) : QRep 6 q ∨ QRep 71 q := by
  have atq : (mask len).testBit (q-lo) = true := by
    simp [mask,Nat.shiftLeft_eq,Nat.testBit_two_pow_sub_one];omega
  rw [←check,Nat.testBit_or,Bool.or_eq_true] at atq
  rcases atq with h|h
  · right;simpa only [Nat.add_sub_of_le lower] using wordUnion_sound data h
  · left
    rw [cut,Nat.testBit_and,Bool.and_eq_true] at h
    apply six_exceptions
    simpa only [Nat.add_sub_of_le lower] using listedBits_mem sixQs h.1

theorem verifiedShortSubset {ps : List ℕ} {allowed : ℕ} (bound : allowed=primeBits ps) (card : ℕ → ℕ)
    (K : ℕ) (data : List ShortRec) (auth : data.all (shortCheck allowed card K)=true) :
    ∀ e∈data.map (fun x => (x.1,x.2.1)),Fixed ps.toFinset K (card e.1) e.2 :=
  shortFixed bound card K data auth

end OMA.FourthBoundary

namespace OMA.FourthBoundary.WideSeven
open Finset

def flat (core : ℕ → Row) (lo len : ℕ) (xs : List ShortRec) : ℕ :=
  flatBits core lo len (xs.map (fun x => (x.1,x.2.1)))

theorem flat_append (core : ℕ → Row) (lo len : ℕ) (a b : List ShortRec) :
    flat core lo len (a++b) = flat core lo len a ||| flat core lo len b := by
  induction a with
  | nil => simp [flat,flatBits]
  | cons x xs ih =>
    change align (core x.1) x.2.1 lo len ||| flat core lo len (xs++b) =
      (align (core x.1) x.2.1 lo len ||| flat core lo len xs) ||| flat core lo len b
    rw [ih,Nat.or_assoc]

def checkPoint (allowed : List ℕ) (rec : ℕ × List ℕ) : Bool :=
  rec.2.all (fun p => allowed.contains p) && decide (rec.2.toFinset.card=7) &&
    decide ((∑ p ∈ rec.2.toFinset, w p) = rec.1)

theorem point_sound (R : Finset ℕ) (xs : List (ℕ × List ℕ))
    (good : xs.all (checkPoint (available R))=true) {q : ℕ} (mem : q∈xs.map Prod.fst) : AvoidRep R 7 q := by
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp mem
  have h := List.all_eq_true.mp good x hx
  simp only [checkPoint,Bool.and_eq_true,decide_eq_true_eq] at h
  have eligible {p : ℕ} (hp : p∈x.2.toFinset) : p∈available R := by
    simpa using (List.all_eq_true.mp h.1.1 p (List.mem_toFinset.mp hp))
  refine ⟨x.2.toFinset,fun p hp => supply_prime (List.mem_filter.mp (eligible hp)).1,h.1.2,h.2,?_⟩
  exact disjoint_left.mpr (fun _ hp hr => (of_decide_eq_true (List.mem_filter.mp (eligible hp)).2) hr)

theorem covered (R : Finset ℕ) (n lo len : ℕ) (core : ℕ → Row)
    (core_ok : ∀ j, Good (earlyPool R n).toFinset j (core j))
    (tails : List ShortRec) (tail_ok : tails.all (shortCheck (primeBits ((available R).drop n)) id 7)=true)
    (points : List (ℕ × List ℕ)) (point_ok : points.all (checkPoint (available R))=true) (except : List ℕ)
    (checked : flat core lo len tails |||
      cut (listedBits lo (points.map Prod.fst ++ except)) len = mask len)
    (q : ℕ) (low : lo≤q) (high : q<lo+len) (outside : q∉except) : AvoidRep R 7 q := by
  have atq : (mask len).testBit (q-lo)=true := by
    simp [mask,Nat.shiftLeft_eq,Nat.testBit_two_pow_sub_one];omega
  rw [← checked,Nat.testBit_lor,Bool.or_eq_true] at atq
  rcases atq with h | h
  · let b := shortAvoid (N:=n) (K:=7) R (primeBits ((available R).drop n)) rfl core id core_ok lo len tails tail_ok
      (flatBits core lo len (tails.map (fun x => (x.1,x.2.1)))) rfl
    simpa only [Nat.add_sub_of_le low] using b.sound (q-lo) h
  · rw [cut,Nat.testBit_land,Bool.and_eq_true] at h
    have mem := listedBits_mem (points.map Prod.fst ++ except) h.1
    rw [Nat.add_sub_of_le low,List.mem_append] at mem
    exact point_sound R points point_ok (mem.resolve_right outside)

end OMA.FourthBoundary.WideSeven

namespace OMA.FourthBoundary.WideSeven.Certificate
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
def g0 : List ShortRec := [(6,1113536148,[719]),(6,1163928766,[727]),(6,1202831123,[733]),(6,1242700611,[739]),(6,1269825410,[743]),(6,1325404700,[751]),(6,1368271485,[757]),(6,1397421386,[761]),(6,1457115968,[769]),(6,1487670441,[773]),(6,1598408159,[787]),(5,1141995943,[503,677])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
def g1 : List ShortRec := [(5,1173439755,[503,683]),(5,1216673581,[503,691]),(5,1272868737,[503,701]),(5,1319590591,[503,709]),(5,1380259290,[503,719]),(5,1430651908,[503,727]),(5,1469554265,[503,733]),(5,1509423753,[503,739]),(5,1536548552,[503,743]),(5,1592127842,[503,751]),(5,1134448515,[509,673]),(5,1154951820,[509,677])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
def g2 : List ShortRec := [(5,1186395632,[509,683]),(5,1229629458,[509,691]),(5,1285824614,[509,701]),(5,1332546468,[509,709]),(5,1393215167,[509,719]),(5,1443607785,[509,727]),(5,1482510142,[509,733]),(5,1522379630,[509,739]),(5,1549504429,[509,743]),(5,1161770398,[521,673]),(5,1182273703,[521,677]),(5,1213717515,[521,683])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
def g3 : List ShortRec := [(5,1256951341,[521,691]),(5,1313146497,[521,701]),(5,1359868351,[521,709]),(5,1420537050,[521,719]),(5,1470929668,[521,727]),(5,1509832025,[521,733]),(5,1549701513,[521,739]),(5,1576826312,[521,743]),(5,1142758978,[541,659]),(5,1152342200,[541,661]),(5,1211695195,[541,673]),(5,1232198500,[541,677])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
def g4 : List ShortRec := [(5,1263642312,[541,683]),(5,1306876138,[541,691]),(5,1363071294,[541,701]),(5,1409793148,[541,709]),(5,1470461847,[541,719]),(5,1520854465,[541,727]),(5,1559756822,[541,733]),(5,1599626310,[541,739]),(5,1131199737,[557,647]),(5,1158662822,[557,653]),(5,1186893454,[557,659]),(5,1196476676,[557,661])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
def g5 : List ShortRec := [(5,1255829671,[557,673]),(5,1276332976,[557,677]),(5,1307776788,[557,683]),(5,1351010614,[557,691]),(5,1407205770,[557,701]),(5,1453927624,[557,709]),(5,1514596323,[557,719]),(5,1564988941,[557,727]),(5,1130872594,[563,643]),(5,1148761841,[563,647]),(5,1176224926,[563,653]),(5,1204455558,[563,659])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
def g6 : List ShortRec := [(5,1214038780,[563,661]),(5,1273391775,[563,673]),(5,1293895080,[563,677]),(5,1325338892,[563,683]),(5,1368572718,[563,691]),(5,1424767874,[563,701]),(5,1471489728,[563,709]),(5,1532158427,[563,719]),(5,1582551045,[563,727]),(5,1140184922,[569,641]),(5,1149005253,[569,643]),(5,1166894500,[569,647])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
def g7 : List ShortRec := [(5,1194357585,[569,653]),(5,1222588217,[569,659]),(5,1232171439,[569,661]),(5,1291524434,[569,673]),(5,1312027739,[569,677]),(5,1343471551,[569,683]),(5,1386705377,[569,691]),(5,1442900533,[569,701]),(5,1489622387,[569,709]),(5,1550291086,[569,719]),(5,1165270480,[577,641]),(5,1174090811,[577,643])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
def g8 : List ShortRec := [(5,1191980058,[577,647]),(5,1219443143,[577,653]),(5,1247673775,[577,659]),(5,1257256997,[577,661]),(5,1316609992,[577,673]),(5,1337113297,[577,677]),(5,1368557109,[577,683]),(5,1411790935,[577,691]),(5,1467986091,[577,701]),(5,1514707945,[577,709]),(5,1575376644,[577,719]),(5,1155249907,[587,631])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
def g9 : List ShortRec := [(5,1198129133,[587,641]),(5,1206949464,[587,643]),(5,1224838711,[587,647]),(5,1252301796,[587,653]),(5,1280532428,[587,659]),(5,1290115650,[587,661]),(5,1349468645,[587,673]),(5,1369971950,[587,677]),(5,1401415762,[587,683]),(5,1444649588,[587,691]),(5,1500844744,[587,701]),(5,1547566598,[587,709])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
def g10 : List ShortRec := [(5,1140259468,[599,617]),(5,1148127123,[599,619]),(5,1196959748,[599,631]),(5,1239838974,[599,641]),(5,1248659305,[599,643]),(5,1266548552,[599,647]),(5,1294011637,[599,653]),(5,1322242269,[599,659]),(5,1331825491,[599,661]),(5,1391178486,[599,673]),(5,1411681791,[599,677]),(5,1443125603,[599,683])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
def g11 : List ShortRec := [(5,1486359429,[599,691]),(5,1542554585,[599,701]),(5,1589276439,[599,709]),(5,1147459488,[601,617]),(5,1155327143,[601,619]),(5,1204159768,[601,631]),(5,1247038994,[601,641]),(5,1255859325,[601,643]),(5,1273748572,[601,647]),(5,1301211657,[601,653]),(5,1329442289,[601,659]),(5,1339025511,[601,661])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
def g12 : List ShortRec := [(5,1398378506,[601,673]),(5,1418881811,[601,677]),(5,1450325623,[601,683]),(5,1493559449,[601,691]),(5,1549754605,[601,701]),(5,1596476459,[601,709]),(5,1169494918,[607,617]),(5,1177362573,[607,619]),(5,1226195198,[607,631]),(5,1269074424,[607,641]),(5,1277894755,[607,643]),(5,1295784002,[607,647])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
def g13 : List ShortRec := [(5,1323247087,[607,653]),(5,1351477719,[607,659]),(5,1361060941,[607,661]),(5,1420413936,[607,673]),(5,1440917241,[607,677]),(5,1472361053,[607,683]),(5,1515594879,[607,691]),(5,1571790035,[607,701]),(5,1215568611,[617,619]),(5,1264401236,[617,631]),(5,1307280462,[617,641]),(5,1316100793,[617,643])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
def g14 : List ShortRec := [(5,1333990040,[617,647]),(5,1361453125,[617,653]),(5,1389683757,[617,659]),(5,1399266979,[617,661]),(5,1458619974,[617,673]),(5,1479123279,[617,677]),(5,1510567091,[617,683]),(5,1553800917,[617,691]),(5,1272268891,[619,631]),(5,1315148117,[619,641]),(5,1323968448,[619,643]),(5,1341857695,[619,647])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
def g15 : List ShortRec := [(5,1369320780,[619,653]),(5,1397551412,[619,659]),(5,1407134634,[619,661]),(5,1466487629,[619,673]),(5,1486990934,[619,677]),(5,1518434746,[619,683]),(5,1561668572,[619,691]),(5,1363980742,[631,641]),(5,1372801073,[631,643]),(5,1390690320,[631,647]),(5,1418153405,[631,653]),(5,1446384037,[631,659])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
def g16 : List ShortRec := [(5,1455967259,[631,661]),(5,1515320254,[631,673]),(5,1535823559,[631,677]),(5,1567267371,[631,683]),(5,1415680299,[641,643]),(5,1433569546,[641,647]),(5,1461032631,[641,653]),(5,1489263263,[641,659]),(5,1498846485,[641,661]),(5,1558199480,[641,673]),(5,1578702785,[641,677]),(5,1442389877,[643,647])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
def g17 : List ShortRec := [(5,1469852962,[643,653]),(5,1498083594,[643,659]),(5,1507666816,[643,661]),(5,1567019811,[643,673]),(5,1587523116,[643,677]),(5,1487742209,[647,653]),(5,1515972841,[647,659]),(5,1525556063,[647,661]),(5,1584909058,[647,673]),(5,1543435926,[653,659]),(5,1553019148,[653,661]),(5,1581249780,[659,661])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
def tails : List ShortRec := (g0++(g1++(g2++(g3++(g4++(g5++(g6++(g7++(g8++(g9++(g10++(g11++(g12++(g13++(g14++(g15++(g16++g17)))))))))))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
theorem checked : tails.all (shortCheck (primeBits ((available ReservedLow8.reserve).drop 88)) id 7)=true := by decide +kernel
end OMA.FourthBoundary.WideSeven.Certificate

namespace OMA.FourthBoundary.WideSeven.Band00
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private def pts : List (ℕ × List ℕ) := [(1418676678,[31,89,157,227,443,463,709]),(1418750985,[17,293,331,433,457,509,647]),(1419163331,[41,157,193,317,443,499,691]),(1419166958,[17,89,101,263,397,491,709]),(1419629290,[11,71,89,419,449,503,673]),(1424527755,[13,17,109,379,383,491,701]),(1424552728,[53,79,211,421,431,463,691]),(1425083050,[13,71,251,271,443,479,701]),(1425590714,[11,31,79,449,463,521,653]),(1425829666,[17,53,233,347,421,449,709]),(1426424598,[11,331,379,433,457,563,601]),(1426860540,[17,113,191,389,421,461,701]),(1428052433,[11,269,347,401,409,503,673]),(1428277241,[17,23,61,479,491,557,607]),(1429182769,[13,67,107,409,541,563,599]),(1429411634,[11,59,199,431,457,569,631]),(1429579815,[17,101,173,457,479,503,653]),(1429722490,[17,83,277,449,463,499,659]),(1429791091,[13,47,107,113,557,577,607]),(1430658386,[11,251,373,401,419,569,631]),(1432914848,[41,127,167,257,449,461,709]),(1433528881,[17,263,269,401,431,599,617]),(1433788981,[13,97,233,349,541,569,607]),(1434431571,[13,151,283,373,409,499,691])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private def exc : List ℕ := [1423712395]
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem valid : pts.all (checkPoint (available ReservedLow8.reserve))=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private noncomputable def v0 : ℕ := eval% flat Bank88.core 1417710511 16777216 Certificate.g0
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem e0 : v0=flat Bank88.core 1417710511 16777216 Certificate.g0 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private noncomputable def v1 : ℕ := eval% flat Bank88.core 1417710511 16777216 Certificate.g1
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem e1 : v1=flat Bank88.core 1417710511 16777216 Certificate.g1 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private noncomputable def v2 : ℕ := eval% flat Bank88.core 1417710511 16777216 Certificate.g2
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem e2 : v2=flat Bank88.core 1417710511 16777216 Certificate.g2 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private noncomputable def v3 : ℕ := eval% flat Bank88.core 1417710511 16777216 Certificate.g3
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem e3 : v3=flat Bank88.core 1417710511 16777216 Certificate.g3 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private noncomputable def v4 : ℕ := eval% flat Bank88.core 1417710511 16777216 Certificate.g4
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem e4 : v4=flat Bank88.core 1417710511 16777216 Certificate.g4 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private noncomputable def v5 : ℕ := eval% flat Bank88.core 1417710511 16777216 Certificate.g5
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem e5 : v5=flat Bank88.core 1417710511 16777216 Certificate.g5 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private noncomputable def v6 : ℕ := eval% flat Bank88.core 1417710511 16777216 Certificate.g6
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem e6 : v6=flat Bank88.core 1417710511 16777216 Certificate.g6 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private noncomputable def v7 : ℕ := eval% flat Bank88.core 1417710511 16777216 Certificate.g7
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem e7 : v7=flat Bank88.core 1417710511 16777216 Certificate.g7 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private noncomputable def v8 : ℕ := eval% flat Bank88.core 1417710511 16777216 Certificate.g8
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem e8 : v8=flat Bank88.core 1417710511 16777216 Certificate.g8 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private noncomputable def v9 : ℕ := eval% flat Bank88.core 1417710511 16777216 Certificate.g9
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem e9 : v9=flat Bank88.core 1417710511 16777216 Certificate.g9 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private noncomputable def v10 : ℕ := eval% flat Bank88.core 1417710511 16777216 Certificate.g10
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem e10 : v10=flat Bank88.core 1417710511 16777216 Certificate.g10 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private noncomputable def v11 : ℕ := eval% flat Bank88.core 1417710511 16777216 Certificate.g11
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem e11 : v11=flat Bank88.core 1417710511 16777216 Certificate.g11 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private noncomputable def v12 : ℕ := eval% flat Bank88.core 1417710511 16777216 Certificate.g12
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem e12 : v12=flat Bank88.core 1417710511 16777216 Certificate.g12 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private noncomputable def v13 : ℕ := eval% flat Bank88.core 1417710511 16777216 Certificate.g13
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem e13 : v13=flat Bank88.core 1417710511 16777216 Certificate.g13 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private noncomputable def v14 : ℕ := eval% flat Bank88.core 1417710511 16777216 Certificate.g14
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem e14 : v14=flat Bank88.core 1417710511 16777216 Certificate.g14 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private noncomputable def v15 : ℕ := eval% flat Bank88.core 1417710511 16777216 Certificate.g15
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem e15 : v15=flat Bank88.core 1417710511 16777216 Certificate.g15 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private noncomputable def v16 : ℕ := eval% flat Bank88.core 1417710511 16777216 Certificate.g16
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem e16 : v16=flat Bank88.core 1417710511 16777216 Certificate.g16 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private noncomputable def v17 : ℕ := eval% flat Bank88.core 1417710511 16777216 Certificate.g17
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem e17 : v17=flat Bank88.core 1417710511 16777216 Certificate.g17 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem verified : (v0 ||| (v1 ||| (v2 ||| (v3 ||| (v4 ||| (v5 ||| (v6 ||| (v7 ||| (v8 ||| (v9 ||| (v10 ||| (v11 ||| (v12 ||| (v13 ||| (v14 ||| (v15 ||| (v16 ||| v17))))))))))))))))) ||| cut (listedBits 1417710511 (pts.map Prod.fst ++ exc)) 16777216 = mask 16777216 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem full : flat Bank88.core 1417710511 16777216 Certificate.tails ||| cut (listedBits 1417710511 (pts.map Prod.fst ++ exc)) 16777216 = mask 16777216 := by
  simp only [Certificate.tails, flat_append, ← e0, ← e1, ← e2, ← e3, ← e4, ← e5, ← e6, ← e7, ← e8, ← e9, ← e10, ← e11, ← e12, ← e13, ← e14, ← e15, ← e16, ← e17]
  exact verified
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
theorem actual (q : ℕ) (low : 1417710511≤q) (high : q<1434487727) (ok : q∉ExtendedSeven.exceptions) : AvoidRep ReservedLow8.reserve 7 q := by
  have sub : exc.toFinset ⊆ ExtendedSeven.exceptions.toFinset := by decide +kernel
  have no : q∉exc := fun h => ok (List.mem_toFinset.mp (sub (List.mem_toFinset.mpr h)))
  exact covered ReservedLow8.reserve 88 1417710511 16777216 Bank88.core Bank88.good Certificate.tails Certificate.checked pts valid exc full q low high no
end OMA.FourthBoundary.WideSeven.Band00

namespace OMA.FourthBoundary.WideSeven.Band01
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private def pts : List (ℕ × List ℕ) := [(1434913599,[13,191,337,353,409,461,701]),(1436256044,[53,83,353,419,449,577,619]),(1437247852,[11,19,223,419,479,563,631]),(1438788443,[23,109,307,467,499,557,601]),(1439368126,[13,59,61,431,499,521,647]),(1440143836,[53,59,281,397,461,577,631]),(1440923966,[13,29,191,409,421,457,701]),(1441096710,[13,229,277,449,467,491,661]),(1442665214,[23,41,43,101,569,577,601]),(1443007945,[17,37,373,449,509,563,587]),(1443809121,[19,59,373,431,457,491,661]),(1444387036,[79,103,179,181,509,601,619]),(1444928928,[31,53,211,467,521,569,587]),(1446012423,[17,229,419,421,443,479,661]),(1446553590,[17,19,191,337,541,563,619]),(1447030638,[13,107,277,401,409,463,701]),(1447075399,[11,19,307,317,397,499,701]),(1448746261,[13,47,67,307,409,491,709]),(1449188040,[13,139,269,421,443,509,673]),(1449759416,[11,109,179,263,443,499,701]),(1450204640,[19,151,359,433,461,499,659]),(1450456359,[13,23,109,193,503,607,619])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private def exc : List ℕ := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem valid : pts.all (checkPoint (available ReservedLow8.reserve))=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private noncomputable def v0 : ℕ := eval% flat Bank88.core 1434487727 16777216 Certificate.g0
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem e0 : v0=flat Bank88.core 1434487727 16777216 Certificate.g0 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private noncomputable def v1 : ℕ := eval% flat Bank88.core 1434487727 16777216 Certificate.g1
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem e1 : v1=flat Bank88.core 1434487727 16777216 Certificate.g1 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private noncomputable def v2 : ℕ := eval% flat Bank88.core 1434487727 16777216 Certificate.g2
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem e2 : v2=flat Bank88.core 1434487727 16777216 Certificate.g2 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private noncomputable def v3 : ℕ := eval% flat Bank88.core 1434487727 16777216 Certificate.g3
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem e3 : v3=flat Bank88.core 1434487727 16777216 Certificate.g3 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private noncomputable def v4 : ℕ := eval% flat Bank88.core 1434487727 16777216 Certificate.g4
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem e4 : v4=flat Bank88.core 1434487727 16777216 Certificate.g4 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private noncomputable def v5 : ℕ := eval% flat Bank88.core 1434487727 16777216 Certificate.g5
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem e5 : v5=flat Bank88.core 1434487727 16777216 Certificate.g5 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private noncomputable def v6 : ℕ := eval% flat Bank88.core 1434487727 16777216 Certificate.g6
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem e6 : v6=flat Bank88.core 1434487727 16777216 Certificate.g6 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private noncomputable def v7 : ℕ := eval% flat Bank88.core 1434487727 16777216 Certificate.g7
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem e7 : v7=flat Bank88.core 1434487727 16777216 Certificate.g7 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private noncomputable def v8 : ℕ := eval% flat Bank88.core 1434487727 16777216 Certificate.g8
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem e8 : v8=flat Bank88.core 1434487727 16777216 Certificate.g8 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private noncomputable def v9 : ℕ := eval% flat Bank88.core 1434487727 16777216 Certificate.g9
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem e9 : v9=flat Bank88.core 1434487727 16777216 Certificate.g9 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private noncomputable def v10 : ℕ := eval% flat Bank88.core 1434487727 16777216 Certificate.g10
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem e10 : v10=flat Bank88.core 1434487727 16777216 Certificate.g10 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private noncomputable def v11 : ℕ := eval% flat Bank88.core 1434487727 16777216 Certificate.g11
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem e11 : v11=flat Bank88.core 1434487727 16777216 Certificate.g11 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private noncomputable def v12 : ℕ := eval% flat Bank88.core 1434487727 16777216 Certificate.g12
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem e12 : v12=flat Bank88.core 1434487727 16777216 Certificate.g12 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private noncomputable def v13 : ℕ := eval% flat Bank88.core 1434487727 16777216 Certificate.g13
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem e13 : v13=flat Bank88.core 1434487727 16777216 Certificate.g13 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private noncomputable def v14 : ℕ := eval% flat Bank88.core 1434487727 16777216 Certificate.g14
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem e14 : v14=flat Bank88.core 1434487727 16777216 Certificate.g14 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private noncomputable def v15 : ℕ := eval% flat Bank88.core 1434487727 16777216 Certificate.g15
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem e15 : v15=flat Bank88.core 1434487727 16777216 Certificate.g15 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private noncomputable def v16 : ℕ := eval% flat Bank88.core 1434487727 16777216 Certificate.g16
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem e16 : v16=flat Bank88.core 1434487727 16777216 Certificate.g16 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private noncomputable def v17 : ℕ := eval% flat Bank88.core 1434487727 16777216 Certificate.g17
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem e17 : v17=flat Bank88.core 1434487727 16777216 Certificate.g17 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem verified : (v0 ||| (v1 ||| (v2 ||| (v3 ||| (v4 ||| (v5 ||| (v6 ||| (v7 ||| (v8 ||| (v9 ||| (v10 ||| (v11 ||| (v12 ||| (v13 ||| (v14 ||| (v15 ||| (v16 ||| v17))))))))))))))))) ||| cut (listedBits 1434487727 (pts.map Prod.fst ++ exc)) 16777216 = mask 16777216 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem full : flat Bank88.core 1434487727 16777216 Certificate.tails ||| cut (listedBits 1434487727 (pts.map Prod.fst ++ exc)) 16777216 = mask 16777216 := by
  simp only [Certificate.tails, flat_append, ← e0, ← e1, ← e2, ← e3, ← e4, ← e5, ← e6, ← e7, ← e8, ← e9, ← e10, ← e11, ← e12, ← e13, ← e14, ← e15, ← e16, ← e17]
  exact verified
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
theorem actual (q : ℕ) (low : 1434487727≤q) (high : q<1451264943) (ok : q∉ExtendedSeven.exceptions) : AvoidRep ReservedLow8.reserve 7 q := by
  have sub : exc.toFinset ⊆ ExtendedSeven.exceptions.toFinset := by decide +kernel
  have no : q∉exc := fun h => ok (List.mem_toFinset.mp (sub (List.mem_toFinset.mpr h)))
  exact covered ReservedLow8.reserve 88 1434487727 16777216 Bank88.core Bank88.good Certificate.tails Certificate.checked pts valid exc full q low high no
end OMA.FourthBoundary.WideSeven.Band01

namespace OMA.FourthBoundary.WideSeven.Band02
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private def pts : List (ℕ × List ℕ) := [(1452579064,[11,113,137,227,557,587,601]),(1452885812,[23,127,263,379,503,563,631]),(1452995156,[17,199,211,271,503,569,643]),(1453476324,[11,419,443,467,499,521,557]),(1453688926,[31,53,67,421,463,557,647]),(1453789889,[17,19,67,317,409,491,709]),(1454708750,[11,17,37,127,503,557,659]),(1455433228,[37,73,337,349,389,463,709]),(1455723826,[19,229,353,389,457,521,661]),(1457225147,[157,307,353,443,479,569,599]),(1457704860,[13,97,109,431,463,503,673]),(1458714296,[13,67,97,421,443,569,647]),(1461146792,[37,227,263,419,433,587,631]),(1461799252,[13,181,197,433,463,499,673]),(1462714243,[11,167,197,347,499,509,673]),(1464307755,[19,29,71,379,509,587,617]),(1464691944,[19,283,373,409,431,491,673]),(1465881717,[13,311,409,449,463,479,647]),(1465967374,[29,163,167,223,409,479,719]),(1466548032,[13,73,353,373,401,443,709]),(1466676134,[79,83,233,457,467,479,673]),(1466716213,[13,53,257,461,467,503,661]),(1467318880,[13,53,151,431,491,563,631])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private def exc : List ℕ := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem valid : pts.all (checkPoint (available ReservedLow8.reserve))=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private noncomputable def v0 : ℕ := eval% flat Bank88.core 1451264943 16777216 Certificate.g0
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem e0 : v0=flat Bank88.core 1451264943 16777216 Certificate.g0 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private noncomputable def v1 : ℕ := eval% flat Bank88.core 1451264943 16777216 Certificate.g1
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem e1 : v1=flat Bank88.core 1451264943 16777216 Certificate.g1 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private noncomputable def v2 : ℕ := eval% flat Bank88.core 1451264943 16777216 Certificate.g2
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem e2 : v2=flat Bank88.core 1451264943 16777216 Certificate.g2 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private noncomputable def v3 : ℕ := eval% flat Bank88.core 1451264943 16777216 Certificate.g3
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem e3 : v3=flat Bank88.core 1451264943 16777216 Certificate.g3 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private noncomputable def v4 : ℕ := eval% flat Bank88.core 1451264943 16777216 Certificate.g4
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem e4 : v4=flat Bank88.core 1451264943 16777216 Certificate.g4 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private noncomputable def v5 : ℕ := eval% flat Bank88.core 1451264943 16777216 Certificate.g5
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem e5 : v5=flat Bank88.core 1451264943 16777216 Certificate.g5 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private noncomputable def v6 : ℕ := eval% flat Bank88.core 1451264943 16777216 Certificate.g6
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem e6 : v6=flat Bank88.core 1451264943 16777216 Certificate.g6 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private noncomputable def v7 : ℕ := eval% flat Bank88.core 1451264943 16777216 Certificate.g7
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem e7 : v7=flat Bank88.core 1451264943 16777216 Certificate.g7 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private noncomputable def v8 : ℕ := eval% flat Bank88.core 1451264943 16777216 Certificate.g8
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem e8 : v8=flat Bank88.core 1451264943 16777216 Certificate.g8 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private noncomputable def v9 : ℕ := eval% flat Bank88.core 1451264943 16777216 Certificate.g9
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem e9 : v9=flat Bank88.core 1451264943 16777216 Certificate.g9 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private noncomputable def v10 : ℕ := eval% flat Bank88.core 1451264943 16777216 Certificate.g10
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem e10 : v10=flat Bank88.core 1451264943 16777216 Certificate.g10 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private noncomputable def v11 : ℕ := eval% flat Bank88.core 1451264943 16777216 Certificate.g11
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem e11 : v11=flat Bank88.core 1451264943 16777216 Certificate.g11 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private noncomputable def v12 : ℕ := eval% flat Bank88.core 1451264943 16777216 Certificate.g12
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem e12 : v12=flat Bank88.core 1451264943 16777216 Certificate.g12 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private noncomputable def v13 : ℕ := eval% flat Bank88.core 1451264943 16777216 Certificate.g13
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem e13 : v13=flat Bank88.core 1451264943 16777216 Certificate.g13 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private noncomputable def v14 : ℕ := eval% flat Bank88.core 1451264943 16777216 Certificate.g14
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem e14 : v14=flat Bank88.core 1451264943 16777216 Certificate.g14 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private noncomputable def v15 : ℕ := eval% flat Bank88.core 1451264943 16777216 Certificate.g15
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem e15 : v15=flat Bank88.core 1451264943 16777216 Certificate.g15 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private noncomputable def v16 : ℕ := eval% flat Bank88.core 1451264943 16777216 Certificate.g16
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem e16 : v16=flat Bank88.core 1451264943 16777216 Certificate.g16 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private noncomputable def v17 : ℕ := eval% flat Bank88.core 1451264943 16777216 Certificate.g17
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem e17 : v17=flat Bank88.core 1451264943 16777216 Certificate.g17 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem verified : (v0 ||| (v1 ||| (v2 ||| (v3 ||| (v4 ||| (v5 ||| (v6 ||| (v7 ||| (v8 ||| (v9 ||| (v10 ||| (v11 ||| (v12 ||| (v13 ||| (v14 ||| (v15 ||| (v16 ||| v17))))))))))))))))) ||| cut (listedBits 1451264943 (pts.map Prod.fst ++ exc)) 16777216 = mask 16777216 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem full : flat Bank88.core 1451264943 16777216 Certificate.tails ||| cut (listedBits 1451264943 (pts.map Prod.fst ++ exc)) 16777216 = mask 16777216 := by
  simp only [Certificate.tails, flat_append, ← e0, ← e1, ← e2, ← e3, ← e4, ← e5, ← e6, ← e7, ← e8, ← e9, ← e10, ← e11, ← e12, ← e13, ← e14, ← e15, ← e16, ← e17]
  exact verified
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
theorem actual (q : ℕ) (low : 1451264943≤q) (high : q<1468042159) (ok : q∉ExtendedSeven.exceptions) : AvoidRep ReservedLow8.reserve 7 q := by
  have sub : exc.toFinset ⊆ ExtendedSeven.exceptions.toFinset := by decide +kernel
  have no : q∉exc := fun h => ok (List.mem_toFinset.mp (sub (List.mem_toFinset.mpr h)))
  exact covered ReservedLow8.reserve 88 1451264943 16777216 Bank88.core Bank88.good Certificate.tails Certificate.checked pts valid exc full q low high no
end OMA.FourthBoundary.WideSeven.Band02

namespace OMA.FourthBoundary.WideSeven.Band03
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private def pts : List (ℕ × List ℕ) := [(1468128182,[19,23,431,457,461,491,643]),(1469582583,[41,79,101,359,463,499,691]),(1470027404,[13,61,167,461,463,541,647]),(1470252213,[13,107,149,293,541,599,601]),(1470459875,[17,173,181,337,397,463,719]),(1470754716,[17,271,353,383,433,601,617]),(1471233674,[11,47,193,223,521,599,619]),(1471719432,[19,29,257,353,479,607,617]),(1471993585,[29,229,257,379,421,479,701]),(1475660916,[13,17,229,409,521,569,617]),(1476918236,[31,97,137,311,541,563,631]),(1477082388,[127,283,401,431,443,509,653]),(1477555730,[19,37,193,401,503,569,631]),(1479766926,[17,71,163,241,467,499,701]),(1480381034,[11,29,181,317,449,499,701]),(1480943309,[37,47,307,353,421,491,701]),(1483978428,[23,41,53,463,509,557,619])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private def exc : List ℕ := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem valid : pts.all (checkPoint (available ReservedLow8.reserve))=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private noncomputable def v0 : ℕ := eval% flat Bank88.core 1468042159 16777216 Certificate.g0
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem e0 : v0=flat Bank88.core 1468042159 16777216 Certificate.g0 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private noncomputable def v1 : ℕ := eval% flat Bank88.core 1468042159 16777216 Certificate.g1
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem e1 : v1=flat Bank88.core 1468042159 16777216 Certificate.g1 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private noncomputable def v2 : ℕ := eval% flat Bank88.core 1468042159 16777216 Certificate.g2
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem e2 : v2=flat Bank88.core 1468042159 16777216 Certificate.g2 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private noncomputable def v3 : ℕ := eval% flat Bank88.core 1468042159 16777216 Certificate.g3
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem e3 : v3=flat Bank88.core 1468042159 16777216 Certificate.g3 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private noncomputable def v4 : ℕ := eval% flat Bank88.core 1468042159 16777216 Certificate.g4
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem e4 : v4=flat Bank88.core 1468042159 16777216 Certificate.g4 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private noncomputable def v5 : ℕ := eval% flat Bank88.core 1468042159 16777216 Certificate.g5
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem e5 : v5=flat Bank88.core 1468042159 16777216 Certificate.g5 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private noncomputable def v6 : ℕ := eval% flat Bank88.core 1468042159 16777216 Certificate.g6
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem e6 : v6=flat Bank88.core 1468042159 16777216 Certificate.g6 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private noncomputable def v7 : ℕ := eval% flat Bank88.core 1468042159 16777216 Certificate.g7
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem e7 : v7=flat Bank88.core 1468042159 16777216 Certificate.g7 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private noncomputable def v8 : ℕ := eval% flat Bank88.core 1468042159 16777216 Certificate.g8
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem e8 : v8=flat Bank88.core 1468042159 16777216 Certificate.g8 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private noncomputable def v9 : ℕ := eval% flat Bank88.core 1468042159 16777216 Certificate.g9
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem e9 : v9=flat Bank88.core 1468042159 16777216 Certificate.g9 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private noncomputable def v10 : ℕ := eval% flat Bank88.core 1468042159 16777216 Certificate.g10
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem e10 : v10=flat Bank88.core 1468042159 16777216 Certificate.g10 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private noncomputable def v11 : ℕ := eval% flat Bank88.core 1468042159 16777216 Certificate.g11
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem e11 : v11=flat Bank88.core 1468042159 16777216 Certificate.g11 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private noncomputable def v12 : ℕ := eval% flat Bank88.core 1468042159 16777216 Certificate.g12
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem e12 : v12=flat Bank88.core 1468042159 16777216 Certificate.g12 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private noncomputable def v13 : ℕ := eval% flat Bank88.core 1468042159 16777216 Certificate.g13
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem e13 : v13=flat Bank88.core 1468042159 16777216 Certificate.g13 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private noncomputable def v14 : ℕ := eval% flat Bank88.core 1468042159 16777216 Certificate.g14
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem e14 : v14=flat Bank88.core 1468042159 16777216 Certificate.g14 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private noncomputable def v15 : ℕ := eval% flat Bank88.core 1468042159 16777216 Certificate.g15
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem e15 : v15=flat Bank88.core 1468042159 16777216 Certificate.g15 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private noncomputable def v16 : ℕ := eval% flat Bank88.core 1468042159 16777216 Certificate.g16
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem e16 : v16=flat Bank88.core 1468042159 16777216 Certificate.g16 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private noncomputable def v17 : ℕ := eval% flat Bank88.core 1468042159 16777216 Certificate.g17
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem e17 : v17=flat Bank88.core 1468042159 16777216 Certificate.g17 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem verified : (v0 ||| (v1 ||| (v2 ||| (v3 ||| (v4 ||| (v5 ||| (v6 ||| (v7 ||| (v8 ||| (v9 ||| (v10 ||| (v11 ||| (v12 ||| (v13 ||| (v14 ||| (v15 ||| (v16 ||| v17))))))))))))))))) ||| cut (listedBits 1468042159 (pts.map Prod.fst ++ exc)) 16777216 = mask 16777216 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem full : flat Bank88.core 1468042159 16777216 Certificate.tails ||| cut (listedBits 1468042159 (pts.map Prod.fst ++ exc)) 16777216 = mask 16777216 := by
  simp only [Certificate.tails, flat_append, ← e0, ← e1, ← e2, ← e3, ← e4, ← e5, ← e6, ← e7, ← e8, ← e9, ← e10, ← e11, ← e12, ← e13, ← e14, ← e15, ← e16, ← e17]
  exact verified
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
theorem actual (q : ℕ) (low : 1468042159≤q) (high : q<1484819375) (ok : q∉ExtendedSeven.exceptions) : AvoidRep ReservedLow8.reserve 7 q := by
  have sub : exc.toFinset ⊆ ExtendedSeven.exceptions.toFinset := by decide +kernel
  have no : q∉exc := fun h => ok (List.mem_toFinset.mp (sub (List.mem_toFinset.mpr h)))
  exact covered ReservedLow8.reserve 88 1468042159 16777216 Bank88.core Bank88.good Certificate.tails Certificate.checked pts valid exc full q low high no
end OMA.FourthBoundary.WideSeven.Band03

namespace OMA.FourthBoundary.WideSeven.Band04
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private def pts : List (ℕ × List ℕ) := [(1485959958,[11,349,379,383,449,563,631]),(1486732547,[11,41,43,167,457,461,719]),(1487360690,[17,61,103,379,383,499,709]),(1493232456,[17,151,191,337,499,503,683]),(1494646050,[13,191,353,389,397,479,701]),(1496097126,[17,137,227,379,503,563,643]),(1496515554,[13,17,103,389,419,479,709]),(1501069048,[17,199,347,359,463,503,683])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private def exc : List ℕ := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem valid : pts.all (checkPoint (available ReservedLow8.reserve))=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private noncomputable def v0 : ℕ := eval% flat Bank88.core 1484819375 16777216 Certificate.g0
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem e0 : v0=flat Bank88.core 1484819375 16777216 Certificate.g0 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private noncomputable def v1 : ℕ := eval% flat Bank88.core 1484819375 16777216 Certificate.g1
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem e1 : v1=flat Bank88.core 1484819375 16777216 Certificate.g1 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private noncomputable def v2 : ℕ := eval% flat Bank88.core 1484819375 16777216 Certificate.g2
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem e2 : v2=flat Bank88.core 1484819375 16777216 Certificate.g2 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private noncomputable def v3 : ℕ := eval% flat Bank88.core 1484819375 16777216 Certificate.g3
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem e3 : v3=flat Bank88.core 1484819375 16777216 Certificate.g3 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private noncomputable def v4 : ℕ := eval% flat Bank88.core 1484819375 16777216 Certificate.g4
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem e4 : v4=flat Bank88.core 1484819375 16777216 Certificate.g4 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private noncomputable def v5 : ℕ := eval% flat Bank88.core 1484819375 16777216 Certificate.g5
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem e5 : v5=flat Bank88.core 1484819375 16777216 Certificate.g5 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private noncomputable def v6 : ℕ := eval% flat Bank88.core 1484819375 16777216 Certificate.g6
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem e6 : v6=flat Bank88.core 1484819375 16777216 Certificate.g6 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private noncomputable def v7 : ℕ := eval% flat Bank88.core 1484819375 16777216 Certificate.g7
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem e7 : v7=flat Bank88.core 1484819375 16777216 Certificate.g7 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private noncomputable def v8 : ℕ := eval% flat Bank88.core 1484819375 16777216 Certificate.g8
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem e8 : v8=flat Bank88.core 1484819375 16777216 Certificate.g8 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private noncomputable def v9 : ℕ := eval% flat Bank88.core 1484819375 16777216 Certificate.g9
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem e9 : v9=flat Bank88.core 1484819375 16777216 Certificate.g9 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private noncomputable def v10 : ℕ := eval% flat Bank88.core 1484819375 16777216 Certificate.g10
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem e10 : v10=flat Bank88.core 1484819375 16777216 Certificate.g10 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private noncomputable def v11 : ℕ := eval% flat Bank88.core 1484819375 16777216 Certificate.g11
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem e11 : v11=flat Bank88.core 1484819375 16777216 Certificate.g11 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private noncomputable def v12 : ℕ := eval% flat Bank88.core 1484819375 16777216 Certificate.g12
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem e12 : v12=flat Bank88.core 1484819375 16777216 Certificate.g12 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private noncomputable def v13 : ℕ := eval% flat Bank88.core 1484819375 16777216 Certificate.g13
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem e13 : v13=flat Bank88.core 1484819375 16777216 Certificate.g13 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private noncomputable def v14 : ℕ := eval% flat Bank88.core 1484819375 16777216 Certificate.g14
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem e14 : v14=flat Bank88.core 1484819375 16777216 Certificate.g14 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private noncomputable def v15 : ℕ := eval% flat Bank88.core 1484819375 16777216 Certificate.g15
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem e15 : v15=flat Bank88.core 1484819375 16777216 Certificate.g15 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private noncomputable def v16 : ℕ := eval% flat Bank88.core 1484819375 16777216 Certificate.g16
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem e16 : v16=flat Bank88.core 1484819375 16777216 Certificate.g16 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private noncomputable def v17 : ℕ := eval% flat Bank88.core 1484819375 16777216 Certificate.g17
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem e17 : v17=flat Bank88.core 1484819375 16777216 Certificate.g17 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem verified : (v0 ||| (v1 ||| (v2 ||| (v3 ||| (v4 ||| (v5 ||| (v6 ||| (v7 ||| (v8 ||| (v9 ||| (v10 ||| (v11 ||| (v12 ||| (v13 ||| (v14 ||| (v15 ||| (v16 ||| v17))))))))))))))))) ||| cut (listedBits 1484819375 (pts.map Prod.fst ++ exc)) 16777216 = mask 16777216 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem full : flat Bank88.core 1484819375 16777216 Certificate.tails ||| cut (listedBits 1484819375 (pts.map Prod.fst ++ exc)) 16777216 = mask 16777216 := by
  simp only [Certificate.tails, flat_append, ← e0, ← e1, ← e2, ← e3, ← e4, ← e5, ← e6, ← e7, ← e8, ← e9, ← e10, ← e11, ← e12, ← e13, ← e14, ← e15, ← e16, ← e17]
  exact verified
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
theorem actual (q : ℕ) (low : 1484819375≤q) (high : q<1501596591) (ok : q∉ExtendedSeven.exceptions) : AvoidRep ReservedLow8.reserve 7 q := by
  have sub : exc.toFinset ⊆ ExtendedSeven.exceptions.toFinset := by decide +kernel
  have no : q∉exc := fun h => ok (List.mem_toFinset.mp (sub (List.mem_toFinset.mpr h)))
  exact covered ReservedLow8.reserve 88 1484819375 16777216 Bank88.core Bank88.good Certificate.tails Certificate.checked pts valid exc full q low high no
end OMA.FourthBoundary.WideSeven.Band04

namespace OMA.FourthBoundary.WideSeven.Band05
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private def pts : List (ℕ × List ℕ) := [(1504843796,[73,277,331,359,463,607,617]),(1506234562,[11,103,389,457,463,521,647]),(1507847941,[13,227,317,409,431,461,701]),(1509299003,[41,79,149,431,557,563,601]),(1510579307,[13,73,239,353,557,587,599]),(1511154893,[11,233,239,379,557,577,599]),(1511880878,[13,137,233,353,419,463,719]),(1515733871,[19,67,167,199,509,607,631]),(1516052474,[13,131,353,463,503,509,643]),(1518078160,[157,317,401,419,421,587,619])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private def exc : List ℕ := [1514149001]
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem valid : pts.all (checkPoint (available ReservedLow8.reserve))=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private noncomputable def v0 : ℕ := eval% flat Bank88.core 1501596591 16777216 Certificate.g0
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem e0 : v0=flat Bank88.core 1501596591 16777216 Certificate.g0 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private noncomputable def v1 : ℕ := eval% flat Bank88.core 1501596591 16777216 Certificate.g1
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem e1 : v1=flat Bank88.core 1501596591 16777216 Certificate.g1 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private noncomputable def v2 : ℕ := eval% flat Bank88.core 1501596591 16777216 Certificate.g2
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem e2 : v2=flat Bank88.core 1501596591 16777216 Certificate.g2 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private noncomputable def v3 : ℕ := eval% flat Bank88.core 1501596591 16777216 Certificate.g3
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem e3 : v3=flat Bank88.core 1501596591 16777216 Certificate.g3 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private noncomputable def v4 : ℕ := eval% flat Bank88.core 1501596591 16777216 Certificate.g4
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem e4 : v4=flat Bank88.core 1501596591 16777216 Certificate.g4 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private noncomputable def v5 : ℕ := eval% flat Bank88.core 1501596591 16777216 Certificate.g5
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem e5 : v5=flat Bank88.core 1501596591 16777216 Certificate.g5 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private noncomputable def v6 : ℕ := eval% flat Bank88.core 1501596591 16777216 Certificate.g6
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem e6 : v6=flat Bank88.core 1501596591 16777216 Certificate.g6 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private noncomputable def v7 : ℕ := eval% flat Bank88.core 1501596591 16777216 Certificate.g7
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem e7 : v7=flat Bank88.core 1501596591 16777216 Certificate.g7 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private noncomputable def v8 : ℕ := eval% flat Bank88.core 1501596591 16777216 Certificate.g8
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem e8 : v8=flat Bank88.core 1501596591 16777216 Certificate.g8 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private noncomputable def v9 : ℕ := eval% flat Bank88.core 1501596591 16777216 Certificate.g9
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem e9 : v9=flat Bank88.core 1501596591 16777216 Certificate.g9 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private noncomputable def v10 : ℕ := eval% flat Bank88.core 1501596591 16777216 Certificate.g10
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem e10 : v10=flat Bank88.core 1501596591 16777216 Certificate.g10 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private noncomputable def v11 : ℕ := eval% flat Bank88.core 1501596591 16777216 Certificate.g11
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem e11 : v11=flat Bank88.core 1501596591 16777216 Certificate.g11 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private noncomputable def v12 : ℕ := eval% flat Bank88.core 1501596591 16777216 Certificate.g12
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem e12 : v12=flat Bank88.core 1501596591 16777216 Certificate.g12 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private noncomputable def v13 : ℕ := eval% flat Bank88.core 1501596591 16777216 Certificate.g13
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem e13 : v13=flat Bank88.core 1501596591 16777216 Certificate.g13 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private noncomputable def v14 : ℕ := eval% flat Bank88.core 1501596591 16777216 Certificate.g14
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem e14 : v14=flat Bank88.core 1501596591 16777216 Certificate.g14 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private noncomputable def v15 : ℕ := eval% flat Bank88.core 1501596591 16777216 Certificate.g15
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem e15 : v15=flat Bank88.core 1501596591 16777216 Certificate.g15 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private noncomputable def v16 : ℕ := eval% flat Bank88.core 1501596591 16777216 Certificate.g16
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem e16 : v16=flat Bank88.core 1501596591 16777216 Certificate.g16 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private noncomputable def v17 : ℕ := eval% flat Bank88.core 1501596591 16777216 Certificate.g17
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem e17 : v17=flat Bank88.core 1501596591 16777216 Certificate.g17 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem verified : (v0 ||| (v1 ||| (v2 ||| (v3 ||| (v4 ||| (v5 ||| (v6 ||| (v7 ||| (v8 ||| (v9 ||| (v10 ||| (v11 ||| (v12 ||| (v13 ||| (v14 ||| (v15 ||| (v16 ||| v17))))))))))))))))) ||| cut (listedBits 1501596591 (pts.map Prod.fst ++ exc)) 16777216 = mask 16777216 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem full : flat Bank88.core 1501596591 16777216 Certificate.tails ||| cut (listedBits 1501596591 (pts.map Prod.fst ++ exc)) 16777216 = mask 16777216 := by
  simp only [Certificate.tails, flat_append, ← e0, ← e1, ← e2, ← e3, ← e4, ← e5, ← e6, ← e7, ← e8, ← e9, ← e10, ← e11, ← e12, ← e13, ← e14, ← e15, ← e16, ← e17]
  exact verified
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
theorem actual (q : ℕ) (low : 1501596591≤q) (high : q<1518373807) (ok : q∉ExtendedSeven.exceptions) : AvoidRep ReservedLow8.reserve 7 q := by
  have sub : exc.toFinset ⊆ ExtendedSeven.exceptions.toFinset := by decide +kernel
  have no : q∉exc := fun h => ok (List.mem_toFinset.mp (sub (List.mem_toFinset.mpr h)))
  exact covered ReservedLow8.reserve 88 1501596591 16777216 Bank88.core Bank88.good Certificate.tails Certificate.checked pts valid exc full q low high no
end OMA.FourthBoundary.WideSeven.Band05

namespace OMA.FourthBoundary.WideSeven.Band06
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private def pts : List (ℕ × List ℕ) := [(1519205481,[179,223,337,389,521,569,619]),(1519982415,[17,181,311,421,467,601,617]),(1520203296,[67,107,337,401,443,463,701]),(1522052165,[13,67,241,251,509,541,673]),(1524876042,[13,23,43,409,431,499,701]),(1524970187,[13,29,149,379,541,599,601]),(1525009451,[17,149,251,449,461,491,683]),(1526564560,[11,43,97,383,491,569,653]),(1527946643,[71,127,347,433,457,461,691]),(1528108466,[17,211,251,431,479,569,641]),(1528632990,[13,163,181,293,499,569,661]),(1531041748,[17,107,137,461,479,503,673]),(1531198709,[23,101,373,383,431,503,691]),(1531387092,[11,83,263,463,521,557,619]),(1534775373,[23,79,229,317,557,599,601])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private def exc : List ℕ := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem valid : pts.all (checkPoint (available ReservedLow8.reserve))=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private noncomputable def v0 : ℕ := eval% flat Bank88.core 1518373807 16777216 Certificate.g0
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem e0 : v0=flat Bank88.core 1518373807 16777216 Certificate.g0 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private noncomputable def v1 : ℕ := eval% flat Bank88.core 1518373807 16777216 Certificate.g1
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem e1 : v1=flat Bank88.core 1518373807 16777216 Certificate.g1 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private noncomputable def v2 : ℕ := eval% flat Bank88.core 1518373807 16777216 Certificate.g2
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem e2 : v2=flat Bank88.core 1518373807 16777216 Certificate.g2 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private noncomputable def v3 : ℕ := eval% flat Bank88.core 1518373807 16777216 Certificate.g3
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem e3 : v3=flat Bank88.core 1518373807 16777216 Certificate.g3 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private noncomputable def v4 : ℕ := eval% flat Bank88.core 1518373807 16777216 Certificate.g4
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem e4 : v4=flat Bank88.core 1518373807 16777216 Certificate.g4 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private noncomputable def v5 : ℕ := eval% flat Bank88.core 1518373807 16777216 Certificate.g5
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem e5 : v5=flat Bank88.core 1518373807 16777216 Certificate.g5 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private noncomputable def v6 : ℕ := eval% flat Bank88.core 1518373807 16777216 Certificate.g6
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem e6 : v6=flat Bank88.core 1518373807 16777216 Certificate.g6 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private noncomputable def v7 : ℕ := eval% flat Bank88.core 1518373807 16777216 Certificate.g7
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem e7 : v7=flat Bank88.core 1518373807 16777216 Certificate.g7 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private noncomputable def v8 : ℕ := eval% flat Bank88.core 1518373807 16777216 Certificate.g8
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem e8 : v8=flat Bank88.core 1518373807 16777216 Certificate.g8 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private noncomputable def v9 : ℕ := eval% flat Bank88.core 1518373807 16777216 Certificate.g9
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem e9 : v9=flat Bank88.core 1518373807 16777216 Certificate.g9 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private noncomputable def v10 : ℕ := eval% flat Bank88.core 1518373807 16777216 Certificate.g10
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem e10 : v10=flat Bank88.core 1518373807 16777216 Certificate.g10 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private noncomputable def v11 : ℕ := eval% flat Bank88.core 1518373807 16777216 Certificate.g11
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem e11 : v11=flat Bank88.core 1518373807 16777216 Certificate.g11 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private noncomputable def v12 : ℕ := eval% flat Bank88.core 1518373807 16777216 Certificate.g12
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem e12 : v12=flat Bank88.core 1518373807 16777216 Certificate.g12 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private noncomputable def v13 : ℕ := eval% flat Bank88.core 1518373807 16777216 Certificate.g13
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem e13 : v13=flat Bank88.core 1518373807 16777216 Certificate.g13 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private noncomputable def v14 : ℕ := eval% flat Bank88.core 1518373807 16777216 Certificate.g14
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem e14 : v14=flat Bank88.core 1518373807 16777216 Certificate.g14 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private noncomputable def v15 : ℕ := eval% flat Bank88.core 1518373807 16777216 Certificate.g15
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem e15 : v15=flat Bank88.core 1518373807 16777216 Certificate.g15 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private noncomputable def v16 : ℕ := eval% flat Bank88.core 1518373807 16777216 Certificate.g16
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem e16 : v16=flat Bank88.core 1518373807 16777216 Certificate.g16 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private noncomputable def v17 : ℕ := eval% flat Bank88.core 1518373807 16777216 Certificate.g17
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem e17 : v17=flat Bank88.core 1518373807 16777216 Certificate.g17 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem verified : (v0 ||| (v1 ||| (v2 ||| (v3 ||| (v4 ||| (v5 ||| (v6 ||| (v7 ||| (v8 ||| (v9 ||| (v10 ||| (v11 ||| (v12 ||| (v13 ||| (v14 ||| (v15 ||| (v16 ||| v17))))))))))))))))) ||| cut (listedBits 1518373807 (pts.map Prod.fst ++ exc)) 16777216 = mask 16777216 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem full : flat Bank88.core 1518373807 16777216 Certificate.tails ||| cut (listedBits 1518373807 (pts.map Prod.fst ++ exc)) 16777216 = mask 16777216 := by
  simp only [Certificate.tails, flat_append, ← e0, ← e1, ← e2, ← e3, ← e4, ← e5, ← e6, ← e7, ← e8, ← e9, ← e10, ← e11, ← e12, ← e13, ← e14, ← e15, ← e16, ← e17]
  exact verified
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
theorem actual (q : ℕ) (low : 1518373807≤q) (high : q<1535151023) (ok : q∉ExtendedSeven.exceptions) : AvoidRep ReservedLow8.reserve 7 q := by
  have sub : exc.toFinset ⊆ ExtendedSeven.exceptions.toFinset := by decide +kernel
  have no : q∉exc := fun h => ok (List.mem_toFinset.mp (sub (List.mem_toFinset.mpr h)))
  exact covered ReservedLow8.reserve 88 1518373807 16777216 Bank88.core Bank88.good Certificate.tails Certificate.checked pts valid exc full q low high no
end OMA.FourthBoundary.WideSeven.Band06

namespace OMA.FourthBoundary.WideSeven.Band07
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private def pts : List (ℕ × List ℕ) := [(1537922192,[13,103,107,409,521,557,643]),(1538242200,[13,311,347,401,449,521,673]),(1539096586,[17,89,101,271,563,569,631]),(1540530264,[31,73,139,257,563,599,607]),(1540599233,[23,193,379,449,503,557,619]),(1540974644,[13,17,239,457,467,601,617]),(1541910749,[11,23,41,443,557,569,601]),(1542896875,[23,37,193,263,563,587,617]),(1547290603,[13,71,97,109,509,599,647]),(1547778350,[13,101,139,353,521,577,643]),(1547804870,[13,101,349,373,421,443,719]),(1548419029,[17,337,347,383,421,521,683]),(1549476657,[29,109,151,499,541,569,587]),(1549490216,[11,79,401,419,421,521,677]),(1550803477,[23,59,163,263,563,601,607])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private def exc : List ℕ := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem valid : pts.all (checkPoint (available ReservedLow8.reserve))=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private noncomputable def v0 : ℕ := eval% flat Bank88.core 1535151023 16777216 Certificate.g0
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem e0 : v0=flat Bank88.core 1535151023 16777216 Certificate.g0 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private noncomputable def v1 : ℕ := eval% flat Bank88.core 1535151023 16777216 Certificate.g1
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem e1 : v1=flat Bank88.core 1535151023 16777216 Certificate.g1 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private noncomputable def v2 : ℕ := eval% flat Bank88.core 1535151023 16777216 Certificate.g2
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem e2 : v2=flat Bank88.core 1535151023 16777216 Certificate.g2 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private noncomputable def v3 : ℕ := eval% flat Bank88.core 1535151023 16777216 Certificate.g3
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem e3 : v3=flat Bank88.core 1535151023 16777216 Certificate.g3 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private noncomputable def v4 : ℕ := eval% flat Bank88.core 1535151023 16777216 Certificate.g4
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem e4 : v4=flat Bank88.core 1535151023 16777216 Certificate.g4 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private noncomputable def v5 : ℕ := eval% flat Bank88.core 1535151023 16777216 Certificate.g5
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem e5 : v5=flat Bank88.core 1535151023 16777216 Certificate.g5 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private noncomputable def v6 : ℕ := eval% flat Bank88.core 1535151023 16777216 Certificate.g6
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem e6 : v6=flat Bank88.core 1535151023 16777216 Certificate.g6 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private noncomputable def v7 : ℕ := eval% flat Bank88.core 1535151023 16777216 Certificate.g7
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem e7 : v7=flat Bank88.core 1535151023 16777216 Certificate.g7 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private noncomputable def v8 : ℕ := eval% flat Bank88.core 1535151023 16777216 Certificate.g8
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem e8 : v8=flat Bank88.core 1535151023 16777216 Certificate.g8 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private noncomputable def v9 : ℕ := eval% flat Bank88.core 1535151023 16777216 Certificate.g9
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem e9 : v9=flat Bank88.core 1535151023 16777216 Certificate.g9 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private noncomputable def v10 : ℕ := eval% flat Bank88.core 1535151023 16777216 Certificate.g10
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem e10 : v10=flat Bank88.core 1535151023 16777216 Certificate.g10 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private noncomputable def v11 : ℕ := eval% flat Bank88.core 1535151023 16777216 Certificate.g11
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem e11 : v11=flat Bank88.core 1535151023 16777216 Certificate.g11 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private noncomputable def v12 : ℕ := eval% flat Bank88.core 1535151023 16777216 Certificate.g12
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem e12 : v12=flat Bank88.core 1535151023 16777216 Certificate.g12 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private noncomputable def v13 : ℕ := eval% flat Bank88.core 1535151023 16777216 Certificate.g13
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem e13 : v13=flat Bank88.core 1535151023 16777216 Certificate.g13 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private noncomputable def v14 : ℕ := eval% flat Bank88.core 1535151023 16777216 Certificate.g14
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem e14 : v14=flat Bank88.core 1535151023 16777216 Certificate.g14 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private noncomputable def v15 : ℕ := eval% flat Bank88.core 1535151023 16777216 Certificate.g15
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem e15 : v15=flat Bank88.core 1535151023 16777216 Certificate.g15 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private noncomputable def v16 : ℕ := eval% flat Bank88.core 1535151023 16777216 Certificate.g16
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem e16 : v16=flat Bank88.core 1535151023 16777216 Certificate.g16 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private noncomputable def v17 : ℕ := eval% flat Bank88.core 1535151023 16777216 Certificate.g17
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem e17 : v17=flat Bank88.core 1535151023 16777216 Certificate.g17 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem verified : (v0 ||| (v1 ||| (v2 ||| (v3 ||| (v4 ||| (v5 ||| (v6 ||| (v7 ||| (v8 ||| (v9 ||| (v10 ||| (v11 ||| (v12 ||| (v13 ||| (v14 ||| (v15 ||| (v16 ||| v17))))))))))))))))) ||| cut (listedBits 1535151023 (pts.map Prod.fst ++ exc)) 16777216 = mask 16777216 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem full : flat Bank88.core 1535151023 16777216 Certificate.tails ||| cut (listedBits 1535151023 (pts.map Prod.fst ++ exc)) 16777216 = mask 16777216 := by
  simp only [Certificate.tails, flat_append, ← e0, ← e1, ← e2, ← e3, ← e4, ← e5, ← e6, ← e7, ← e8, ← e9, ← e10, ← e11, ← e12, ← e13, ← e14, ← e15, ← e16, ← e17]
  exact verified
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
theorem actual (q : ℕ) (low : 1535151023≤q) (high : q<1551928239) (ok : q∉ExtendedSeven.exceptions) : AvoidRep ReservedLow8.reserve 7 q := by
  have sub : exc.toFinset ⊆ ExtendedSeven.exceptions.toFinset := by decide +kernel
  have no : q∉exc := fun h => ok (List.mem_toFinset.mp (sub (List.mem_toFinset.mpr h)))
  exact covered ReservedLow8.reserve 88 1535151023 16777216 Bank88.core Bank88.good Certificate.tails Certificate.checked pts valid exc full q low high no
end OMA.FourthBoundary.WideSeven.Band07

namespace OMA.FourthBoundary.WideSeven.Band08
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private def pts : List (ℕ × List ℕ) := [(1553115279,[13,67,79,277,509,599,643]),(1554010720,[23,103,401,499,521,563,577]),(1554060626,[11,263,331,347,419,457,719]),(1554669521,[61,281,317,467,541,569,587]),(1555337876,[17,167,191,401,431,491,709]),(1557476867,[47,89,101,271,541,607,619]),(1558282038,[79,211,317,419,457,463,701]),(1558326017,[11,263,331,431,433,587,641]),(1558805597,[11,73,353,419,463,577,643]),(1559463725,[13,97,293,307,509,541,673]),(1559832744,[43,167,283,433,449,563,661]),(1561159237,[17,359,383,421,449,599,607]),(1561283218,[17,41,71,479,503,509,661]),(1563426918,[23,193,197,389,463,499,701]),(1563704715,[17,29,61,431,509,569,641]),(1563780960,[13,271,311,373,503,509,677]),(1563857205,[41,67,229,307,499,521,691]),(1564286296,[19,277,337,389,409,443,719]),(1565920240,[17,181,277,383,521,599,617]),(1565954924,[11,53,127,211,389,499,733]),(1566136157,[23,67,137,397,503,569,653]),(1566232496,[29,149,293,409,563,577,599]),(1566935396,[17,19,307,433,463,577,647]),(1567132425,[19,43,59,419,491,557,661]),(1567285279,[13,103,271,373,463,479,709]),(1568378423,[13,23,347,461,521,557,619])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private def exc : List ℕ := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem valid : pts.all (checkPoint (available ReservedLow8.reserve))=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private noncomputable def v0 : ℕ := eval% flat Bank88.core 1551928239 16777216 Certificate.g0
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem e0 : v0=flat Bank88.core 1551928239 16777216 Certificate.g0 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private noncomputable def v1 : ℕ := eval% flat Bank88.core 1551928239 16777216 Certificate.g1
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem e1 : v1=flat Bank88.core 1551928239 16777216 Certificate.g1 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private noncomputable def v2 : ℕ := eval% flat Bank88.core 1551928239 16777216 Certificate.g2
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem e2 : v2=flat Bank88.core 1551928239 16777216 Certificate.g2 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private noncomputable def v3 : ℕ := eval% flat Bank88.core 1551928239 16777216 Certificate.g3
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem e3 : v3=flat Bank88.core 1551928239 16777216 Certificate.g3 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private noncomputable def v4 : ℕ := eval% flat Bank88.core 1551928239 16777216 Certificate.g4
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem e4 : v4=flat Bank88.core 1551928239 16777216 Certificate.g4 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private noncomputable def v5 : ℕ := eval% flat Bank88.core 1551928239 16777216 Certificate.g5
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem e5 : v5=flat Bank88.core 1551928239 16777216 Certificate.g5 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private noncomputable def v6 : ℕ := eval% flat Bank88.core 1551928239 16777216 Certificate.g6
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem e6 : v6=flat Bank88.core 1551928239 16777216 Certificate.g6 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private noncomputable def v7 : ℕ := eval% flat Bank88.core 1551928239 16777216 Certificate.g7
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem e7 : v7=flat Bank88.core 1551928239 16777216 Certificate.g7 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private noncomputable def v8 : ℕ := eval% flat Bank88.core 1551928239 16777216 Certificate.g8
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem e8 : v8=flat Bank88.core 1551928239 16777216 Certificate.g8 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private noncomputable def v9 : ℕ := eval% flat Bank88.core 1551928239 16777216 Certificate.g9
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem e9 : v9=flat Bank88.core 1551928239 16777216 Certificate.g9 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private noncomputable def v10 : ℕ := eval% flat Bank88.core 1551928239 16777216 Certificate.g10
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem e10 : v10=flat Bank88.core 1551928239 16777216 Certificate.g10 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private noncomputable def v11 : ℕ := eval% flat Bank88.core 1551928239 16777216 Certificate.g11
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem e11 : v11=flat Bank88.core 1551928239 16777216 Certificate.g11 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private noncomputable def v12 : ℕ := eval% flat Bank88.core 1551928239 16777216 Certificate.g12
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem e12 : v12=flat Bank88.core 1551928239 16777216 Certificate.g12 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private noncomputable def v13 : ℕ := eval% flat Bank88.core 1551928239 16777216 Certificate.g13
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem e13 : v13=flat Bank88.core 1551928239 16777216 Certificate.g13 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private noncomputable def v14 : ℕ := eval% flat Bank88.core 1551928239 16777216 Certificate.g14
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem e14 : v14=flat Bank88.core 1551928239 16777216 Certificate.g14 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private noncomputable def v15 : ℕ := eval% flat Bank88.core 1551928239 16777216 Certificate.g15
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem e15 : v15=flat Bank88.core 1551928239 16777216 Certificate.g15 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private noncomputable def v16 : ℕ := eval% flat Bank88.core 1551928239 16777216 Certificate.g16
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem e16 : v16=flat Bank88.core 1551928239 16777216 Certificate.g16 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private noncomputable def v17 : ℕ := eval% flat Bank88.core 1551928239 16777216 Certificate.g17
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem e17 : v17=flat Bank88.core 1551928239 16777216 Certificate.g17 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem verified : (v0 ||| (v1 ||| (v2 ||| (v3 ||| (v4 ||| (v5 ||| (v6 ||| (v7 ||| (v8 ||| (v9 ||| (v10 ||| (v11 ||| (v12 ||| (v13 ||| (v14 ||| (v15 ||| (v16 ||| v17))))))))))))))))) ||| cut (listedBits 1551928239 (pts.map Prod.fst ++ exc)) 16777216 = mask 16777216 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem full : flat Bank88.core 1551928239 16777216 Certificate.tails ||| cut (listedBits 1551928239 (pts.map Prod.fst ++ exc)) 16777216 = mask 16777216 := by
  simp only [Certificate.tails, flat_append, ← e0, ← e1, ← e2, ← e3, ← e4, ← e5, ← e6, ← e7, ← e8, ← e9, ← e10, ← e11, ← e12, ← e13, ← e14, ← e15, ← e16, ← e17]
  exact verified
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
theorem actual (q : ℕ) (low : 1551928239≤q) (high : q<1568705455) (ok : q∉ExtendedSeven.exceptions) : AvoidRep ReservedLow8.reserve 7 q := by
  have sub : exc.toFinset ⊆ ExtendedSeven.exceptions.toFinset := by decide +kernel
  have no : q∉exc := fun h => ok (List.mem_toFinset.mp (sub (List.mem_toFinset.mpr h)))
  exact covered ReservedLow8.reserve 88 1551928239 16777216 Bank88.core Bank88.good Certificate.tails Certificate.checked pts valid exc full q low high no
end OMA.FourthBoundary.WideSeven.Band08

namespace OMA.FourthBoundary.WideSeven.Band09
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private def pts : List (ℕ × List ℕ) := [(1570062392,[23,257,359,389,541,563,619]),(1570923680,[43,163,263,401,491,587,641]),(1571664693,[13,89,379,409,463,607,619]),(1572953735,[17,127,157,337,499,577,661]),(1572959090,[11,13,19,83,457,461,733]),(1573180090,[11,23,113,409,509,563,653]),(1573569934,[31,73,251,383,467,607,641]),(1573897184,[13,71,157,353,503,599,641]),(1574499681,[59,283,373,397,401,557,673]),(1578550741,[29,311,389,463,541,557,587]),(1579578573,[11,331,373,431,433,557,653]),(1579661510,[31,233,311,457,491,557,641]),(1581309694,[19,61,419,461,491,563,617]),(1581868796,[11,211,227,251,569,601,607]),(1583884524,[13,29,47,347,557,577,631]),(1583921132,[11,41,79,337,401,499,727]),(1584442675,[29,43,131,269,541,563,659]),(1584847265,[23,89,353,397,449,601,641]),(1584947677,[17,31,173,251,397,499,733])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private def exc : List ℕ := [1575795404]
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem valid : pts.all (checkPoint (available ReservedLow8.reserve))=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private noncomputable def v0 : ℕ := eval% flat Bank88.core 1568705455 16777216 Certificate.g0
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem e0 : v0=flat Bank88.core 1568705455 16777216 Certificate.g0 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private noncomputable def v1 : ℕ := eval% flat Bank88.core 1568705455 16777216 Certificate.g1
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem e1 : v1=flat Bank88.core 1568705455 16777216 Certificate.g1 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private noncomputable def v2 : ℕ := eval% flat Bank88.core 1568705455 16777216 Certificate.g2
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem e2 : v2=flat Bank88.core 1568705455 16777216 Certificate.g2 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private noncomputable def v3 : ℕ := eval% flat Bank88.core 1568705455 16777216 Certificate.g3
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem e3 : v3=flat Bank88.core 1568705455 16777216 Certificate.g3 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private noncomputable def v4 : ℕ := eval% flat Bank88.core 1568705455 16777216 Certificate.g4
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem e4 : v4=flat Bank88.core 1568705455 16777216 Certificate.g4 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private noncomputable def v5 : ℕ := eval% flat Bank88.core 1568705455 16777216 Certificate.g5
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem e5 : v5=flat Bank88.core 1568705455 16777216 Certificate.g5 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private noncomputable def v6 : ℕ := eval% flat Bank88.core 1568705455 16777216 Certificate.g6
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem e6 : v6=flat Bank88.core 1568705455 16777216 Certificate.g6 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private noncomputable def v7 : ℕ := eval% flat Bank88.core 1568705455 16777216 Certificate.g7
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem e7 : v7=flat Bank88.core 1568705455 16777216 Certificate.g7 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private noncomputable def v8 : ℕ := eval% flat Bank88.core 1568705455 16777216 Certificate.g8
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem e8 : v8=flat Bank88.core 1568705455 16777216 Certificate.g8 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private noncomputable def v9 : ℕ := eval% flat Bank88.core 1568705455 16777216 Certificate.g9
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem e9 : v9=flat Bank88.core 1568705455 16777216 Certificate.g9 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private noncomputable def v10 : ℕ := eval% flat Bank88.core 1568705455 16777216 Certificate.g10
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem e10 : v10=flat Bank88.core 1568705455 16777216 Certificate.g10 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private noncomputable def v11 : ℕ := eval% flat Bank88.core 1568705455 16777216 Certificate.g11
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem e11 : v11=flat Bank88.core 1568705455 16777216 Certificate.g11 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private noncomputable def v12 : ℕ := eval% flat Bank88.core 1568705455 16777216 Certificate.g12
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem e12 : v12=flat Bank88.core 1568705455 16777216 Certificate.g12 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private noncomputable def v13 : ℕ := eval% flat Bank88.core 1568705455 16777216 Certificate.g13
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem e13 : v13=flat Bank88.core 1568705455 16777216 Certificate.g13 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private noncomputable def v14 : ℕ := eval% flat Bank88.core 1568705455 16777216 Certificate.g14
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem e14 : v14=flat Bank88.core 1568705455 16777216 Certificate.g14 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private noncomputable def v15 : ℕ := eval% flat Bank88.core 1568705455 16777216 Certificate.g15
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem e15 : v15=flat Bank88.core 1568705455 16777216 Certificate.g15 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private noncomputable def v16 : ℕ := eval% flat Bank88.core 1568705455 16777216 Certificate.g16
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem e16 : v16=flat Bank88.core 1568705455 16777216 Certificate.g16 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private noncomputable def v17 : ℕ := eval% flat Bank88.core 1568705455 16777216 Certificate.g17
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem e17 : v17=flat Bank88.core 1568705455 16777216 Certificate.g17 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem verified : (v0 ||| (v1 ||| (v2 ||| (v3 ||| (v4 ||| (v5 ||| (v6 ||| (v7 ||| (v8 ||| (v9 ||| (v10 ||| (v11 ||| (v12 ||| (v13 ||| (v14 ||| (v15 ||| (v16 ||| v17))))))))))))))))) ||| cut (listedBits 1568705455 (pts.map Prod.fst ++ exc)) 16777216 = mask 16777216 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem full : flat Bank88.core 1568705455 16777216 Certificate.tails ||| cut (listedBits 1568705455 (pts.map Prod.fst ++ exc)) 16777216 = mask 16777216 := by
  simp only [Certificate.tails, flat_append, ← e0, ← e1, ← e2, ← e3, ← e4, ← e5, ← e6, ← e7, ← e8, ← e9, ← e10, ← e11, ← e12, ← e13, ← e14, ← e15, ← e16, ← e17]
  exact verified
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
theorem actual (q : ℕ) (low : 1568705455≤q) (high : q<1585482671) (ok : q∉ExtendedSeven.exceptions) : AvoidRep ReservedLow8.reserve 7 q := by
  have sub : exc.toFinset ⊆ ExtendedSeven.exceptions.toFinset := by decide +kernel
  have no : q∉exc := fun h => ok (List.mem_toFinset.mp (sub (List.mem_toFinset.mpr h)))
  exact covered ReservedLow8.reserve 88 1568705455 16777216 Bank88.core Bank88.good Certificate.tails Certificate.checked pts valid exc full q low high no
end OMA.FourthBoundary.WideSeven.Band09

namespace OMA.FourthBoundary.WideSeven.Band10
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private def pts : List (ℕ × List ℕ) := [(1585699740,[17,137,359,397,443,467,709]),(1586135110,[13,89,293,373,467,557,677]),(1586957491,[11,83,263,317,449,463,727]),(1588372865,[13,83,127,283,449,461,733]),(1588534547,[13,59,227,419,503,521,677]),(1590686397,[11,257,283,373,449,607,647]),(1590935009,[11,113,191,503,509,587,601]),(1592637515,[29,83,151,431,467,491,701]),(1592969314,[13,29,71,311,467,491,719]),(1593166446,[13,47,139,509,521,557,617]),(1593958341,[11,193,257,433,557,563,617]),(1594676029,[17,229,257,421,491,577,647]),(1594792343,[11,29,61,449,503,557,653]),(1595020143,[13,181,251,373,443,479,719]),(1595338366,[23,229,283,293,521,577,653]),(1595874620,[13,17,83,419,467,607,641]),(1596992568,[29,73,179,389,541,599,617]),(1597197265,[11,293,349,397,503,509,673]),(1597739391,[13,61,443,467,491,503,647]),(1597774517,[11,17,43,223,509,557,683]),(1598524448,[13,47,59,101,557,599,631]),(1598833770,[17,311,373,461,467,521,659]),(1598962535,[13,41,139,193,449,499,727]),(1599018176,[13,149,163,317,509,619,631]),(1599632622,[17,19,269,461,491,601,617])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private def exc : List ℕ := [1598052756]
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem valid : pts.all (checkPoint (available ReservedLow8.reserve))=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private noncomputable def v0 : ℕ := eval% flat Bank88.core 1585482671 14280069 Certificate.g0
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem e0 : v0=flat Bank88.core 1585482671 14280069 Certificate.g0 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private noncomputable def v1 : ℕ := eval% flat Bank88.core 1585482671 14280069 Certificate.g1
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem e1 : v1=flat Bank88.core 1585482671 14280069 Certificate.g1 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private noncomputable def v2 : ℕ := eval% flat Bank88.core 1585482671 14280069 Certificate.g2
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem e2 : v2=flat Bank88.core 1585482671 14280069 Certificate.g2 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private noncomputable def v3 : ℕ := eval% flat Bank88.core 1585482671 14280069 Certificate.g3
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem e3 : v3=flat Bank88.core 1585482671 14280069 Certificate.g3 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private noncomputable def v4 : ℕ := eval% flat Bank88.core 1585482671 14280069 Certificate.g4
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem e4 : v4=flat Bank88.core 1585482671 14280069 Certificate.g4 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private noncomputable def v5 : ℕ := eval% flat Bank88.core 1585482671 14280069 Certificate.g5
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem e5 : v5=flat Bank88.core 1585482671 14280069 Certificate.g5 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private noncomputable def v6 : ℕ := eval% flat Bank88.core 1585482671 14280069 Certificate.g6
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem e6 : v6=flat Bank88.core 1585482671 14280069 Certificate.g6 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private noncomputable def v7 : ℕ := eval% flat Bank88.core 1585482671 14280069 Certificate.g7
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem e7 : v7=flat Bank88.core 1585482671 14280069 Certificate.g7 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private noncomputable def v8 : ℕ := eval% flat Bank88.core 1585482671 14280069 Certificate.g8
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem e8 : v8=flat Bank88.core 1585482671 14280069 Certificate.g8 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private noncomputable def v9 : ℕ := eval% flat Bank88.core 1585482671 14280069 Certificate.g9
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem e9 : v9=flat Bank88.core 1585482671 14280069 Certificate.g9 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private noncomputable def v10 : ℕ := eval% flat Bank88.core 1585482671 14280069 Certificate.g10
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem e10 : v10=flat Bank88.core 1585482671 14280069 Certificate.g10 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private noncomputable def v11 : ℕ := eval% flat Bank88.core 1585482671 14280069 Certificate.g11
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem e11 : v11=flat Bank88.core 1585482671 14280069 Certificate.g11 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private noncomputable def v12 : ℕ := eval% flat Bank88.core 1585482671 14280069 Certificate.g12
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem e12 : v12=flat Bank88.core 1585482671 14280069 Certificate.g12 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private noncomputable def v13 : ℕ := eval% flat Bank88.core 1585482671 14280069 Certificate.g13
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem e13 : v13=flat Bank88.core 1585482671 14280069 Certificate.g13 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private noncomputable def v14 : ℕ := eval% flat Bank88.core 1585482671 14280069 Certificate.g14
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem e14 : v14=flat Bank88.core 1585482671 14280069 Certificate.g14 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private noncomputable def v15 : ℕ := eval% flat Bank88.core 1585482671 14280069 Certificate.g15
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem e15 : v15=flat Bank88.core 1585482671 14280069 Certificate.g15 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private noncomputable def v16 : ℕ := eval% flat Bank88.core 1585482671 14280069 Certificate.g16
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem e16 : v16=flat Bank88.core 1585482671 14280069 Certificate.g16 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private noncomputable def v17 : ℕ := eval% flat Bank88.core 1585482671 14280069 Certificate.g17
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem e17 : v17=flat Bank88.core 1585482671 14280069 Certificate.g17 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem verified : (v0 ||| (v1 ||| (v2 ||| (v3 ||| (v4 ||| (v5 ||| (v6 ||| (v7 ||| (v8 ||| (v9 ||| (v10 ||| (v11 ||| (v12 ||| (v13 ||| (v14 ||| (v15 ||| (v16 ||| v17))))))))))))))))) ||| cut (listedBits 1585482671 (pts.map Prod.fst ++ exc)) 14280069 = mask 14280069 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
private theorem full : flat Bank88.core 1585482671 14280069 Certificate.tails ||| cut (listedBits 1585482671 (pts.map Prod.fst ++ exc)) 14280069 = mask 14280069 := by
  simp only [Certificate.tails, flat_append, ← e0, ← e1, ← e2, ← e3, ← e4, ← e5, ← e6, ← e7, ← e8, ← e9, ← e10, ← e11, ← e12, ← e13, ← e14, ← e15, ← e16, ← e17]
  exact verified
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
theorem actual (q : ℕ) (low : 1585482671≤q) (high : q<1599762740) (ok : q∉ExtendedSeven.exceptions) : AvoidRep ReservedLow8.reserve 7 q := by
  have sub : exc.toFinset ⊆ ExtendedSeven.exceptions.toFinset := by decide +kernel
  have no : q∉exc := fun h => ok (List.mem_toFinset.mp (sub (List.mem_toFinset.mpr h)))
  exact covered ReservedLow8.reserve 88 1585482671 14280069 Bank88.core Bank88.good Certificate.tails Certificate.checked pts valid exc full q low high no
end OMA.FourthBoundary.WideSeven.Band10

namespace OMA.FourthBoundary.WideSeven
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
theorem restricted (q : ℕ) (low : 1417710511≤q) (high : q≤1599762739) (ok : q∉ExtendedSeven.exceptions) : AvoidRep ReservedLow8.reserve 7 q := by
  by_cases cutBand00 : q<1434487727
  · exact Band00.actual q (by omega) cutBand00 ok
  by_cases cutBand01 : q<1451264943
  · exact Band01.actual q (by omega) cutBand01 ok
  by_cases cutBand02 : q<1468042159
  · exact Band02.actual q (by omega) cutBand02 ok
  by_cases cutBand03 : q<1484819375
  · exact Band03.actual q (by omega) cutBand03 ok
  by_cases cutBand04 : q<1501596591
  · exact Band04.actual q (by omega) cutBand04 ok
  by_cases cutBand05 : q<1518373807
  · exact Band05.actual q (by omega) cutBand05 ok
  by_cases cutBand06 : q<1535151023
  · exact Band06.actual q (by omega) cutBand06 ok
  by_cases cutBand07 : q<1551928239
  · exact Band07.actual q (by omega) cutBand07 ok
  by_cases cutBand08 : q<1568705455
  · exact Band08.actual q (by omega) cutBand08 ok
  by_cases cutBand09 : q<1585482671
  · exact Band09.actual q (by omega) cutBand09 ok
  exact Band10.actual q (by omega) (by omega) ok
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
theorem original_seed : ReservedLow8.Seed := by
  intro q low high miss
  apply restricted q low (by omega)
  simp only [ExtendedSeven.exceptions,List.mem_cons,List.not_mem_nil,or_false]
  omega
end OMA.FourthBoundary.WideSeven

namespace OMA.FourthBoundary.HighCommonProof
open Finset

structure Geometry (reserve : Finset ℕ) where
  common : List ℕ
  exterior : List ℕ
  n : ℕ
  total : ℕ
  commonBits : ℕ
  exteriorBits : ℕ
  common_mask : commonBits=primeBits common
  exterior_mask : exteriorBits=primeBits exterior
  size : common.toFinset.card=n
  cost : (∑ p∈common.toFinset,w p)=total
  disjoint : Disjoint common.toFinset exterior.toFinset
  allowed : common.toFinset∪exterior.toFinset ⊆ (available reserve).toFinset

def accepts (bits : ℕ) (ps : List ℕ) := decide ps.Nodup && ps.all (fun p=>bits.testBit p)

theorem list_cost {ps : List ℕ} (nd : ps.Nodup) : (∑ p∈ps.toFinset,w p)=smallSum ps := by
  induction ps with
  | nil => simp [smallSum]
  | cons p ps ih =>
    obtain ⟨newp,rest⟩:=List.nodup_cons.mp nd
    have fresh : p∉ps.toFinset:=fun hp=>newp (List.mem_toFinset.mp hp)
    rw [List.toFinset_cons,Finset.sum_insert fresh,ih rest,smallSum]

theorem explicit_hits (S ps : List ℕ) {bits : ℕ} (mask : bits=primeBits S)
    (ok : accepts bits ps=true) : Hits S.toFinset ps.length (smallSum ps) := by
  simp only [accepts,Bool.and_eq_true,decide_eq_true_eq] at ok
  refine ⟨ps.toFinset,?_,List.toFinset_card_of_nodup ok.1,list_cost ok.1⟩
  intro p hp
  apply List.mem_toFinset.mpr
  exact primeBits_mem S p (mask ▸ List.all_eq_true.mp ok.2 _ (List.mem_toFinset.mp hp))

theorem recover {R : Finset ℕ} (g : Geometry R) {t b addCount addSum K q : ℕ}
    (lost : Hits g.common.toFinset t b) (take : Hits g.exterior.toFinset addCount addSum)
    (size : g.n+addCount=K+t) (sum : g.total+addSum=q+b) : AvoidRep R K q := by
  obtain ⟨rm,sub,c,wv⟩:=lost
  obtain ⟨a,suba,ca,wa⟩:=take
  let keep:=g.common.toFinset\rm
  have below : keep⊆g.common.toFinset:=Finset.sdiff_subset
  have ds : Disjoint keep a := g.disjoint.mono below suba
  have num := Finset.card_sdiff_of_subset sub
  change keep.card=g.common.toFinset.card-rm.card at num
  rw [g.size,c] at num
  have cnt : t≤g.n:=g.size ▸ c ▸ Finset.card_le_card sub
  have pay:=Finset.sum_sdiff (f:=w) sub
  change (∑ p∈keep,w p)+(∑ p∈rm,w p)=(∑ p∈g.common.toFinset,w p) at pay
  rw [g.cost,wv] at pay
  have members (p) (mem : p∈keep∪a) : p∈available R := by
    apply List.mem_toFinset.mp
    apply g.allowed
    rcases Finset.mem_union.mp mem with left|right
    · exact Finset.mem_union_left _ (below left)
    · exact Finset.mem_union_right _ (suba right)
  refine ⟨keep∪a,fun p hp=>supply_prime (List.mem_filter.mp (members p hp)).1,?_,?_,?_⟩
  · rw [Finset.card_union_of_disjoint ds,ca,num];omega
  · rw [Finset.sum_union ds,wa];omega
  · apply Finset.disjoint_left.mpr
    intro p hp hr
    exact (of_decide_eq_true (List.mem_filter.mp (members p hp)).2) hr

abbrev Point := ℕ × List ℕ × List ℕ

def checkPoint {R : Finset ℕ} (g : Geometry R) (K : ℕ) (x : Point) : Bool :=
  accepts g.commonBits x.2.1 && accepts g.exteriorBits x.2.2 &&
  decide (g.n+x.2.2.length=K+x.2.1.length) &&
  decide (g.total+smallSum x.2.2=x.1+smallSum x.2.1)

theorem point_sound {R : Finset ℕ} (g : Geometry R) (K : ℕ) (x : Point)
    (ok : checkPoint g K x=true) : AvoidRep R K x.1 := by
  simp only [checkPoint,Bool.and_eq_true,decide_eq_true_eq] at ok
  exact recover g (explicit_hits _ _ g.common_mask ok.1.1.1) (explicit_hits _ _ g.exterior_mask ok.1.1.2) ok.1.2 ok.2

abbrev Move := ℕ × ℕ × List ℕ

def checkMove {R : Finset ℕ} (g : Geometry R) (K : ℕ) (x : Move) : Bool :=
  accepts g.exteriorBits x.2.2 && decide (g.n+x.2.2.length=K+x.1) && decide (x.2.1=smallSum x.2.2)

def slice (src base top width : ℕ) : ℕ :=
  if top≤base then cut (src >>> (base-top)) width else
    if width≤top-base then 0 else (cut src (width-(top-base))) <<< (top-base)

theorem slice_sound {src base top width i : ℕ} (hit : (slice src base top width).testBit i=true) :
    ∃ j,src.testBit j=true ∧ top+j=base+i := by
  unfold slice at hit
  split at hit
  · simp only [cut,Nat.testBit_land,Bool.and_eq_true,Nat.testBit_shiftRight] at hit
    exact ⟨_,hit.1,by omega⟩
  · split at hit
    · simp at hit
    · simp only [Nat.testBit_shiftLeft,cut,Nat.testBit_land,Bool.and_eq_true,decide_eq_true_eq] at hit
      exact ⟨_,hit.2.1,by omega⟩

def moveWords (row : ℕ→ℕ) (total top width : ℕ) : List Move → ℕ
  | [] => 0
  | m::ms => slice (row m.1) (total+m.2.1) top width ||| moveWords row total top width ms

theorem move_sound {R : Finset ℕ} (g : Geometry R) (K : ℕ) (row : ℕ→ℕ)
    (good : ∀ t i,(row t).testBit i=true → Hits g.common.toFinset t i)
    (top width : ℕ) (ms : List Move) (ok : ms.all (checkMove g K)=true)
    {i : ℕ} (le : i≤top) (hit : (moveWords row g.total top width ms).testBit i=true) : AvoidRep R K (top-i) := by
  induction ms with
  | nil => simp [moveWords] at hit
  | cons m ms ih =>
    rw [moveWords,Nat.testBit_or,Bool.or_eq_true] at hit
    simp only [List.all_cons,Bool.and_eq_true] at ok
    rcases hit with more|later
    · obtain ⟨j,bit,eq⟩:=slice_sound more
      have a:=ok.1
      simp only [checkMove,Bool.and_eq_true,decide_eq_true_eq] at a
      apply recover g (good _ _ bit) (explicit_hits _ _ g.exterior_mask a.1.1) a.1.2
      rw [←a.2];omega
    · exact ih ok.2 later

end OMA.FourthBoundary.HighCommonProof

namespace OMA.FourthBoundary.HighCommonProof

def offsets (top : ℕ) (qs : List ℕ) :=
  (qs.filter (fun q=>decide (q≤top))).map (fun q=>top-q)

theorem band {R : Finset ℕ} (g : Geometry R) (K : ℕ) (row : ℕ→ℕ)
    (good : ∀ t i,(row t).testBit i=true → Hits g.common.toFinset t i)
    (top width : ℕ) (ms : List Move) (ok : ms.all (checkMove g K)=true)
    (pts : List Point) (valid : pts.all (checkPoint g K)=true) (exc : List ℕ)
    (full : moveWords row g.total top width ms ||| cut (listedBits 0 (offsets top (pts.map Prod.fst++exc))) width=mask width)
    (q : ℕ) (le : q≤top) (under : top-q<width) : AvoidRep R K q ∨ q∈exc := by
  have atq : (mask width).testBit (top-q)=true := by
    simp [mask,Nat.shiftLeft_eq,Nat.testBit_two_pow_sub_one,under]
  rw [←full,Nat.testBit_or,Bool.or_eq_true] at atq
  rcases atq with wide|point
  · left
    have yes := move_sound g K row good top width ms ok (i:=top-q) (by omega) wide
    simpa only [Nat.sub_sub_self le] using yes
  · simp only [cut,Nat.testBit_land,Bool.and_eq_true] at point
    have which:=listedBits_mem _ point.1
    simp only [Nat.zero_add] at which
    obtain ⟨z,hz,eq⟩:=List.mem_map.mp which
    have zle:=of_decide_eq_true (List.mem_filter.mp hz).2
    have same : z=q:=by omega
    subst z
    rcases List.mem_append.mp (List.mem_filter.mp hz).1 with listed|except
    · left
      obtain ⟨p,hp,eq⟩:=List.mem_map.mp listed
      simpa only [eq] using point_sound g K p (List.all_eq_true.mp valid _ hp)
    · exact Or.inr except

end OMA.FourthBoundary.HighCommonProof

namespace OMA.FourthBoundary.HighJoinGeometry69
open HighCommonProof
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def common : List ℕ := [11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,379,383,389,397,401]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def exterior : List ℕ := [409,419,421,431,433,443,449,457,461,463,467,479,491,499,503,509,521,541,547,557,563,569,571,577,587,593,599,601,607,613,617,619,631,641,643,647,653,659,661,673,677,683,691,701,709,719,727,733,739,743,751,757,761,769,773,787,797,809,811,821,823,827]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def geo : Geometry ReservedHigh69.reserve := ⟨common,exterior,74,1422813349,5488562787750564714517046059520419906840855977409882757316527364830644440941235390716409323924717867690230262046252476416,964902017423320794332076272681499482831093400280662907340652603309254761399622257826501868253112600482506166224759314874295769902189409568237883855201431398490855208221214808507912526710390805979149273361620292845076814888340963987363352889345966080,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def moves : List Move := [(5,0,[]),(6,116595554,[409]),(6,128423603,[419]),(6,130893217,[421]),(6,143779788,[431]),(6,146467188,[433]),(6,160473625,[443]),(6,169345680,[449]),(6,181741270,[457]),(6,188188231,[461]),(6,191475284,[463]),(6,198178383,[467]),(6,219346552,[479]),(6,242166869,[491]),(6,258339575,[499]),(6,266723142,[503]),(6,279679019,[509]),(6,307000902,[521]),(6,356925699,[541]),(7,245019157,[409,419]),(7,247488771,[409,421]),(7,260375342,[409,431]),(7,263062742,[409,433]),(7,277069179,[409,443]),(7,285941234,[409,449]),(7,298336824,[409,457]),(7,304783785,[409,461]),(7,308070838,[409,463]),(7,314773937,[409,467]),(7,335942106,[409,479]),(7,358762423,[409,491]),(7,374935129,[409,499]),(7,383318696,[409,503]),(7,396274573,[409,509]),(7,259316820,[419,421]),(7,272203391,[419,431]),(7,274890791,[419,433]),(7,288897228,[419,443]),(7,297769283,[419,449]),(7,310164873,[419,457]),(7,316611834,[419,461]),(7,319898887,[419,463]),(7,326601986,[419,467]),(7,347770155,[419,479]),(7,370590472,[419,491]),(7,274673005,[421,431]),(7,277360405,[421,433]),(7,291366842,[421,443]),(7,300238897,[421,449]),(7,312634487,[421,457]),(7,319081448,[421,461]),(7,322368501,[421,463]),(7,329071600,[421,467]),(7,350239769,[421,479]),(7,373060086,[421,491]),(7,290246976,[431,433]),(7,304253413,[431,443]),(7,313125468,[431,449]),(7,325521058,[431,457]),(7,331968019,[431,461]),(7,335255072,[431,463]),(7,341958171,[431,467]),(7,363126340,[431,479]),(7,306940813,[433,443]),(7,315812868,[433,449]),(7,328208458,[433,457]),(7,334655419,[433,461]),(7,337942472,[433,463]),(7,344645571,[433,467]),(7,329819305,[443,449]),(7,342214895,[443,457]),(7,348661856,[443,461]),(7,351948909,[443,463]),(7,358652008,[443,467]),(7,351086950,[449,457]),(7,357533911,[449,461]),(7,360820964,[449,463])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem moveValid : moves.all (checkMove geo 69)=true := by decide +kernel
end OMA.FourthBoundary.HighJoinGeometry69

namespace OMA.FourthBoundary.HighSharedSeven

abbrev Bank := WideSeven.Bank × ℕ
def seed : Bank := (WideSeven.seed,0)
def update (p : ℕ) (s : Bank) : Bank :=
  (WideSeven.update 350000000 p s.1,WideSeven.place 425600000 (w p) s.2 (WideSeven.entry s.1 6))
def extend : List ℕ → Bank → Bank
  | [], s => s
  | p::ps,s => update p (extend ps s)
def entry (s : Bank) (j : ℕ) := if j=7 then s.2 else WideSeven.entry s.1 j

theorem extend_append (ps qs : List ℕ) (s : Bank) :
    extend (ps++qs) s=extend ps (extend qs s) := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp only [List.cons_append,extend,ih]

theorem first (ps : List ℕ) (s : Bank) :
    (extend ps s).1=WideSeven.extend 350000000 ps s.1 := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp only [extend,update,WideSeven.extend,ih]

private theorem place_hit {cap d a b i : ℕ} (h : (WideSeven.place cap d a b).testBit i=true) :
    a.testBit i=true ∨ (d ≤ i ∧ b.testBit (i-d)=true) := by
  unfold WideSeven.place at h
  split at h
  · exact Or.inl h
  · simp only at h
    rw [Nat.testBit_lor,Bool.or_eq_true,Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at h
    rcases h with h|⟨le,bit⟩
    · exact Or.inl h
    · refine Or.inr ⟨le,?_⟩
      split at bit
      · exact bit
      · rw [Nat.testBit_land,Bool.and_eq_true] at bit;exact bit.1

theorem seventh (ps : List ℕ) (ok : ps.Nodup) :
    ∀ i, (extend ps seed).2.testBit i=true → Hits ps.toFinset 7 i := by
  induction ps with
  | nil => simp [extend,seed]
  | cons p ps ih =>
    obtain ⟨fresh,nd⟩:=List.nodup_cons.mp ok
    intro i hi
    change (WideSeven.place _ _ _ _).testBit _=true at hi
    rcases place_hit hi with earlier|⟨le,take⟩
    · obtain ⟨s,sub,card,cost⟩:=ih nd i earlier
      exact ⟨s,sub.trans (by simp),card,cost⟩
    · rw [first] at take
      obtain ⟨s,sub,card,cost⟩:=WideSeven.sound 350000000 ps nd 6 (i-w p) (by decide) take
      have fresh' : p∉s:=fun mem=>fresh (List.mem_toFinset.mp (sub mem))
      exact ⟨insert p s,by simpa only [List.toFinset_cons] using Finset.insert_subset_insert p sub,
        by rw [Finset.card_insert_of_notMem fresh',card],by rw [Finset.sum_insert fresh',cost];omega⟩

theorem sound (ps : List ℕ) (ok : ps.Nodup) (t i : ℕ) (bounded : t≤7)
    (hit : (entry (extend ps seed) t).testBit i=true) : Hits ps.toFinset t i := by
  by_cases seven : t=7
  · subst t
    exact seventh ps ok i (by simpa [entry] using hit)
  · simp only [entry,seven,if_false,first] at hit
    exact WideSeven.sound 350000000 ps ok t i (by omega) hit

end OMA.FourthBoundary.HighSharedSeven

namespace OMA.FourthBoundary.HighJointProposal
open HighSharedSeven
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def data : Bank := eval% (extend [401,397,389,383,379,367,359,353,349,347,337,331,317,313,311,307,293,283,281,277,271,269,263,257,251,241,239,233,229,227,223,211,199,197,193,191,181,179,173,167,163,157,151,149,139,137,131,127,113,109,107,103,101,97,89,83,79,73,71,67,61,59,53,47,43,41,37,31,29,23,19,17,13,11] seed)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def row (t : ℕ) := if t≤7 then entry data t else 0
end OMA.FourthBoundary.HighJointProposal

namespace OMA.FourthBoundary.HighJointPilot69
open HighCommonProof HighJointProposal HighJoinGeometry69
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def pts : List Point := [(1364453449,[127,277,337,353,359,379,389,401],[421,431,449]),(1364460164,[11,263,331,347,367,379,397,401],[409,433,457]),(1364530652,[53,109,283,337,349,389,397,401],[409,421,431]),(1364539747,[127,173,293,311,379,383,397,401],[419,421,431]),(1364540801,[113,227,269,349,367,383,389,401],[409,419,443]),(1364574931,[37,233,331,337,347,379,389,397],[419,421,431]),(1364585334,[53,311,313,317,337,347,389,397],[409,419,421]),(1364647000,[163,211,229,353,379,383,389,401],[409,421,443]),(1364691086,[283,313,337,347,353,359,389,397,401],[409,421,433,449]),(1364766521,[241,281,331,349,353,359,397,401],[409,421,463]),(1364914278,[43,179,241,311,367,383,397,401],[409,419,421]),(1364947679,[127,263,337,359,383,389,397,401],[409,433,479]),(1365007428,[13,197,313,349,367,383,397,401],[409,419,457]),(1365024037,[17,179,191,307,379,383,397,401],[409,419,421]),(1365029697,[19,281,307,311,347,383,397,401],[409,419,443]),(1365094450,[19,181,337,347,359,367,383,401],[419,421,431]),(1365208935,[107,233,277,349,367,379,397,401],[409,419,449]),(1365217599,[89,181,211,359,367,389,397,401],[409,431,433]),(1365242714,[29,227,233,353,359,379,389,401],[409,419,431]),(1365262683,[97,191,277,349,359,379,389,397],[409,419,431]),(1365278465,[59,97,281,313,347,389,397,401],[409,419,421]),(1365370826,[163,227,307,349,359,379,383,401],[409,421,443]),(1365475268,[61,307,317,349,353,367,397,401],[421,431,443]),(1365534183,[229,241,269,347,353,383,389,401],[409,421,443]),(1365644418,[19,53,317,353,359,379,389,401],[409,421,443]),(1365725191,[73,233,239,337,353,383,389,397],[409,419,421]),(1365734075,[197,229,283,331,359,379,389,397],[409,419,433]),(1365780863,[103,269,293,331,349,359,389,397],[409,419,421]),(1365834287,[103,277,313,349,353,359,383,389],[409,419,431]),(1365840598,[11,307,349,353,359,389,397,401],[409,433,479]),(1365924130,[47,107,337,349,353,379,397,401],[421,431,433]),(1366014276,[53,227,239,359,367,383,389,401],[409,419,443]),(1366056158,[29,179,263,313,349,389,397,401],[409,419,421]),(1366151324,[17,293,313,331,349,383,389,401],[419,431,433]),(1366196703,[23,61,251,359,379,383,389,401],[409,421,443]),(1366272976,[103,211,293,347,367,383,397,401],[419,421,443]),(1366320684,[11,59,101,349,359,383,397,401],[409,419,421]),(1366384128,[43,227,331,347,367,379,383,397],[419,421,443]),(1366411883,[29,263,331,349,367,383,397,401],[409,431,463]),(1366512965,[113,347,353,367,383,389,397],[463,491]),(1366920767,[107,113,293,349,359,383,397,401],[409,421,443]),(1367096541,[197,257,263,277,349,383,397,401],[409,419,421]),(1367123968,[197,223,227,349,353,383,389,401],[409,421,431]),(1367124200,[197,281,283,337,349,379,389,401],[409,421,443]),(1367189656,[29,167,269,347,367,379,383,401],[409,419,431]),(1367357242,[37,277,313,337,359,379,389,401],[421,431,433]),(1367357814,[31,103,293,353,359,379,397,401],[409,431,433]),(1367495310,[67,79,211,349,367,383,397,401],[409,419,433]),(1367547285,[17,29,293,359,367,383,397,401],[421,431,433]),(1367624782,[241,269,311,313,331,379,383,397],[409,419,431]),(1367730080,[179,257,263,331,349,389,397,401],[419,421,433]),(1367730392,[197,229,263,367,379,389,397,401],[419,421,463]),(1367810371,[19,257,281,349,379,383,397,401],[421,433,443]),(1367842909,[19,241,263,317,379,383,397,401],[409,421,443]),(1367927014,[149,199,277,353,359,379,383,397],[409,421,431]),(1367947323,[191,313,331,347,359,367,389,397],[409,433,457]),(1368229030,[37,257,337,353,367,379,383,389],[419,421,449]),(1368287782,[107,241,331,347,349,389,397,401],[409,421,463]),(1368314472,[47,277,293,347,353,383,389,401],[419,431,433]),(1368640277,[103,107,269,349,359,379,389,401],[409,419,431]),(1368647094,[19,59,131,347,367,383,389,401],[409,419,421]),(1368682307,[67,233,269,347,359,379,383,397],[409,419,431]),(1368811228,[23,251,257,349,379,389,397,401],[421,431,443]),(1369013195,[11,167,281,313,359,389,397,401],[409,421,431]),(1369088488,[61,241,283,317,379,383,389,401],[409,421,443]),(1369445805,[53,127,331,347,379,389,397,401],[419,421,463]),(1369462046,[181,223,229,313,379,389,397,401],[409,419,443]),(1369493140,[167,269,293,349,359,379,383,401],[409,421,449]),(1369709141,[83,181,317,337,347,359,389,397],[409,419,421]),(1370098214,[151,211,311,347,349,359,389,401],[409,421,431]),(1370112171,[79,283,317,353,367,379,383,397],[409,421,461]),(1370160978,[17,103,281,337,359,379,397,401],[409,421,433]),(1370175009,[79,101,263,359,367,383,389,401],[409,419,443]),(1370230718,[41,131,313,349,353,383,389,401],[409,421,443]),(1370484817,[43,167,313,347,349,389,397,401],[419,421,443]),(1370520194,[59,257,331,347,353,367,389,401],[419,421,443]),(1370702598,[37,149,311,359,379,383,389,397],[419,431,443]),(1370819150,[211,281,293,349,367,383,397,401],[409,433,461]),(1370897207,[79,173,313,317,367,379,397,401],[409,431,433]),(1371151007,[19,257,281,331,347,383,389,397],[409,419,433]),(1371952665,[79,197,263,317,359,379,389,401],[409,419,421]),(1372508201,[263,269,283,331,347,367,389,397],[419,421,431])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def exceptions : List ℕ := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem valid : pts.all (checkPoint geo 69)=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem filled : moveWords row geo.total 1372741910 8388608 moves ||| cut (listedBits 0 (offsets 1372741910 (pts.map Prod.fst++exceptions))) 8388608=mask 8388608 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem actual (good : ∀ t i,(row t).testBit i=true → Hits geo.common.toFinset t i) (q : ℕ) (low : 1364353303≤q) (high : q≤1372741910) : AvoidRep ReservedHigh69.reserve 69 q := by
  have h:=band geo 69 row good 1372741910 8388608 moves moveValid pts valid exceptions filled q high (by omega)
  exact h.elim id (by simp [exceptions])
end OMA.FourthBoundary.HighJointPilot69

namespace OMA.FourthBoundary.HighRaw69Band01
open HighCommonProof HighJointProposal HighJoinGeometry69
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def pts : List Point := [(1372863172,[79,211,233,353,359,367,397,401],[409,419,433]),(1373061110,[113,223,331,347,349,379,383,401],[409,421,449]),(1373351527,[173,229,233,337,353,389,397,401],[419,421,431]),(1373380506,[89,113,293,347,349,367,397,401],[409,421,431]),(1373874373,[191,257,293,337,353,379,397,401],[421,431,433]),(1374129135,[59,179,263,349,367,383,389,401],[419,421,433]),(1377198893,[53,97,277,293,379,383,389,401],[409,419,431]),(1380887315,[251,311,317,331,337,379,397,401],[419,433,457])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def exceptions : List ℕ := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem valid : pts.all (checkPoint geo 69)=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem filled : moveWords row geo.total 1381130518 8388608 moves ||| cut (listedBits 0 (offsets 1381130518 (pts.map Prod.fst++exceptions))) 8388608=mask 8388608 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem actual (good : ∀ t i,(row t).testBit i=true → Hits geo.common.toFinset t i) (q : ℕ) (low : 1372741911≤q) (high : q≤1381130518) : AvoidRep ReservedHigh69.reserve 69 q := by
  have h:=band geo 69 row good 1381130518 8388608 moves moveValid pts valid exceptions filled q high (by omega)
  exact h.elim id (by simp [exceptions])
end OMA.FourthBoundary.HighRaw69Band01

namespace OMA.FourthBoundary.HighRaw69Band02
open HighCommonProof HighJointProposal HighJoinGeometry69
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def pts : List Point := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def exceptions : List ℕ := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem valid : pts.all (checkPoint geo 69)=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem filled : moveWords row geo.total 1389519126 8388608 moves ||| cut (listedBits 0 (offsets 1389519126 (pts.map Prod.fst++exceptions))) 8388608=mask 8388608 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem actual (good : ∀ t i,(row t).testBit i=true → Hits geo.common.toFinset t i) (q : ℕ) (low : 1381130519≤q) (high : q≤1389519126) : AvoidRep ReservedHigh69.reserve 69 q := by
  have h:=band geo 69 row good 1389519126 8388608 moves moveValid pts valid exceptions filled q high (by omega)
  exact h.elim id (by simp [exceptions])
end OMA.FourthBoundary.HighRaw69Band02

namespace OMA.FourthBoundary.HighParts6903P
open HighCommonProof HighJoinGeometry69
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def pts : List Point := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def exceptions : List ℕ := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem valid : pts.all (checkPoint geo 69)=true := by decide +kernel
end OMA.FourthBoundary.HighParts6903P

namespace OMA.FourthBoundary.HighCommonProof

theorem move_append (row : ℕ→ℕ) (total top width : ℕ) (xs ys : List Move) :
    moveWords row total top width (xs++ys)=moveWords row total top width xs ||| moveWords row total top width ys := by
  induction xs with
  | nil => simp [moveWords]
  | cons x xs ih =>
    simp only [List.cons_append,moveWords,ih,Nat.lor_assoc]

end OMA.FourthBoundary.HighCommonProof

namespace OMA.FourthBoundary.HighCommonProof

theorem listed_append (o : ℕ) (xs ys : List ℕ) :
    listedBits o (xs++ys)=listedBits o xs ||| listedBits o ys := by
  induction xs with
  | nil => simp [listedBits]
  | cons x xs ih =>
    simp only [List.cons_append,listedBits,ih,Nat.lor_assoc]

end OMA.FourthBoundary.HighCommonProof

namespace OMA.FourthBoundary.HighParts6903P
open HighCommonProof HighJointProposal HighJoinGeometry69
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def r0 : List Move := eval% ((moves.drop 0).take 40)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def v0 : ℕ := eval% (moveWords row geo.total 1397907734 8388608 r0)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem eq0 : moveWords row geo.total 1397907734 8388608 r0=v0 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def z0 : List ℕ := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def p0 : ℕ := eval% (listedBits 0 z0)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem peq0 : listedBits 0 z0=p0 := by decide +kernel
end OMA.FourthBoundary.HighParts6903P

namespace OMA.FourthBoundary.HighParts6903P
open HighCommonProof HighJointProposal HighJoinGeometry69
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def r1 : List Move := eval% ((moves.drop 40).take 40)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def v1 : ℕ := eval% (moveWords row geo.total 1397907734 8388608 r1)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem eq1 : moveWords row geo.total 1397907734 8388608 r1=v1 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def z1 : List ℕ := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def p1 : ℕ := eval% (listedBits 0 z1)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem peq1 : listedBits 0 z1=p1 := by decide +kernel
end OMA.FourthBoundary.HighParts6903P

namespace OMA.FourthBoundary.HighParts6903P
open HighCommonProof HighJointProposal HighJoinGeometry69
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem rParts : moves=r0 ++ r1 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem zParts : offsets 1397907734 (pts.map Prod.fst++exceptions)=z0 ++ z1 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem filled : moveWords row geo.total 1397907734 8388608 moves ||| cut (listedBits 0 (offsets 1397907734 (pts.map Prod.fst++exceptions))) 8388608=mask 8388608 := by
  rw [rParts,zParts]
  simp only [move_append,listed_append,eq0,eq1,peq0,peq1]
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem actual (good : ∀ t i,(row t).testBit i=true → Hits geo.common.toFinset t i) (q : ℕ) (low : 1389519127≤q) (high : q≤1397907734) : AvoidRep ReservedHigh69.reserve 69 q := by
  have h:=band geo 69 row good 1397907734 8388608 moves moveValid pts valid exceptions filled q high (by omega)
  exact h.elim id (by simp [exceptions])
end OMA.FourthBoundary.HighParts6903P

namespace OMA.FourthBoundary.HighParts6904P
open HighCommonProof HighJoinGeometry69
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def pts : List Point := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def exceptions : List ℕ := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem valid : pts.all (checkPoint geo 69)=true := by decide +kernel
end OMA.FourthBoundary.HighParts6904P

namespace OMA.FourthBoundary.HighParts6904P
open HighCommonProof HighJointProposal HighJoinGeometry69
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def r0 : List Move := eval% ((moves.drop 0).take 40)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def v0 : ℕ := eval% (moveWords row geo.total 1406296342 8388608 r0)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem eq0 : moveWords row geo.total 1406296342 8388608 r0=v0 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def z0 : List ℕ := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def p0 : ℕ := eval% (listedBits 0 z0)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem peq0 : listedBits 0 z0=p0 := by decide +kernel
end OMA.FourthBoundary.HighParts6904P

namespace OMA.FourthBoundary.HighParts6904P
open HighCommonProof HighJointProposal HighJoinGeometry69
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def r1 : List Move := eval% ((moves.drop 40).take 40)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def v1 : ℕ := eval% (moveWords row geo.total 1406296342 8388608 r1)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem eq1 : moveWords row geo.total 1406296342 8388608 r1=v1 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def z1 : List ℕ := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def p1 : ℕ := eval% (listedBits 0 z1)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem peq1 : listedBits 0 z1=p1 := by decide +kernel
end OMA.FourthBoundary.HighParts6904P

namespace OMA.FourthBoundary.HighParts6904P
open HighCommonProof HighJointProposal HighJoinGeometry69
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem rParts : moves=r0 ++ r1 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem zParts : offsets 1406296342 (pts.map Prod.fst++exceptions)=z0 ++ z1 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem filled : moveWords row geo.total 1406296342 8388608 moves ||| cut (listedBits 0 (offsets 1406296342 (pts.map Prod.fst++exceptions))) 8388608=mask 8388608 := by
  rw [rParts,zParts]
  simp only [move_append,listed_append,eq0,eq1,peq0,peq1]
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem actual (good : ∀ t i,(row t).testBit i=true → Hits geo.common.toFinset t i) (q : ℕ) (low : 1397907735≤q) (high : q≤1406296342) : AvoidRep ReservedHigh69.reserve 69 q := by
  have h:=band geo 69 row good 1406296342 8388608 moves moveValid pts valid exceptions filled q high (by omega)
  exact h.elim id (by simp [exceptions])
end OMA.FourthBoundary.HighParts6904P

namespace OMA.FourthBoundary.HighParts6905P
open HighCommonProof HighJoinGeometry69
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def pts : List Point := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def exceptions : List ℕ := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem valid : pts.all (checkPoint geo 69)=true := by decide +kernel
end OMA.FourthBoundary.HighParts6905P

namespace OMA.FourthBoundary.HighParts6905P
open HighCommonProof HighJointProposal HighJoinGeometry69
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def r0 : List Move := eval% ((moves.drop 0).take 40)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def v0 : ℕ := eval% (moveWords row geo.total 1414684950 8388608 r0)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem eq0 : moveWords row geo.total 1414684950 8388608 r0=v0 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def z0 : List ℕ := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def p0 : ℕ := eval% (listedBits 0 z0)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem peq0 : listedBits 0 z0=p0 := by decide +kernel
end OMA.FourthBoundary.HighParts6905P

namespace OMA.FourthBoundary.HighParts6905P
open HighCommonProof HighJointProposal HighJoinGeometry69
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def r1 : List Move := eval% ((moves.drop 40).take 40)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def v1 : ℕ := eval% (moveWords row geo.total 1414684950 8388608 r1)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem eq1 : moveWords row geo.total 1414684950 8388608 r1=v1 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def z1 : List ℕ := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def p1 : ℕ := eval% (listedBits 0 z1)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem peq1 : listedBits 0 z1=p1 := by decide +kernel
end OMA.FourthBoundary.HighParts6905P

namespace OMA.FourthBoundary.HighParts6905P
open HighCommonProof HighJointProposal HighJoinGeometry69
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem rParts : moves=r0 ++ r1 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem zParts : offsets 1414684950 (pts.map Prod.fst++exceptions)=z0 ++ z1 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem filled : moveWords row geo.total 1414684950 8388608 moves ||| cut (listedBits 0 (offsets 1414684950 (pts.map Prod.fst++exceptions))) 8388608=mask 8388608 := by
  rw [rParts,zParts]
  simp only [move_append,listed_append,eq0,eq1,peq0,peq1]
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem actual (good : ∀ t i,(row t).testBit i=true → Hits geo.common.toFinset t i) (q : ℕ) (low : 1406296343≤q) (high : q≤1414684950) : AvoidRep ReservedHigh69.reserve 69 q := by
  have h:=band geo 69 row good 1414684950 8388608 moves moveValid pts valid exceptions filled q high (by omega)
  exact h.elim id (by simp [exceptions])
end OMA.FourthBoundary.HighParts6905P

namespace OMA.FourthBoundary.HighParts6906P
open HighCommonProof HighJoinGeometry69
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def pts : List Point := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def exceptions : List ℕ := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem valid : pts.all (checkPoint geo 69)=true := by decide +kernel
end OMA.FourthBoundary.HighParts6906P

namespace OMA.FourthBoundary.HighParts6906P
open HighCommonProof HighJointProposal HighJoinGeometry69
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def r0 : List Move := eval% ((moves.drop 0).take 40)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def v0 : ℕ := eval% (moveWords row geo.total 1423073558 8388608 r0)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem eq0 : moveWords row geo.total 1423073558 8388608 r0=v0 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def z0 : List ℕ := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def p0 : ℕ := eval% (listedBits 0 z0)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem peq0 : listedBits 0 z0=p0 := by decide +kernel
end OMA.FourthBoundary.HighParts6906P

namespace OMA.FourthBoundary.HighParts6906P
open HighCommonProof HighJointProposal HighJoinGeometry69
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def r1 : List Move := eval% ((moves.drop 40).take 40)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def v1 : ℕ := eval% (moveWords row geo.total 1423073558 8388608 r1)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem eq1 : moveWords row geo.total 1423073558 8388608 r1=v1 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def z1 : List ℕ := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def p1 : ℕ := eval% (listedBits 0 z1)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem peq1 : listedBits 0 z1=p1 := by decide +kernel
end OMA.FourthBoundary.HighParts6906P

namespace OMA.FourthBoundary.HighParts6906P
open HighCommonProof HighJointProposal HighJoinGeometry69
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem rParts : moves=r0 ++ r1 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem zParts : offsets 1423073558 (pts.map Prod.fst++exceptions)=z0 ++ z1 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem filled : moveWords row geo.total 1423073558 8388608 moves ||| cut (listedBits 0 (offsets 1423073558 (pts.map Prod.fst++exceptions))) 8388608=mask 8388608 := by
  rw [rParts,zParts]
  simp only [move_append,listed_append,eq0,eq1,peq0,peq1]
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem actual (good : ∀ t i,(row t).testBit i=true → Hits geo.common.toFinset t i) (q : ℕ) (low : 1414684951≤q) (high : q≤1423073558) : AvoidRep ReservedHigh69.reserve 69 q := by
  have h:=band geo 69 row good 1423073558 8388608 moves moveValid pts valid exceptions filled q high (by omega)
  exact h.elim id (by simp [exceptions])
end OMA.FourthBoundary.HighParts6906P

namespace OMA.FourthBoundary.HighParts6907P
open HighCommonProof HighJoinGeometry69
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def pts : List Point := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def exceptions : List ℕ := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem valid : pts.all (checkPoint geo 69)=true := by decide +kernel
end OMA.FourthBoundary.HighParts6907P

namespace OMA.FourthBoundary.HighParts6907P
open HighCommonProof HighJointProposal HighJoinGeometry69
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def r0 : List Move := eval% ((moves.drop 0).take 40)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def v0 : ℕ := eval% (moveWords row geo.total 1431462166 8388608 r0)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem eq0 : moveWords row geo.total 1431462166 8388608 r0=v0 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def z0 : List ℕ := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def p0 : ℕ := eval% (listedBits 0 z0)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem peq0 : listedBits 0 z0=p0 := by decide +kernel
end OMA.FourthBoundary.HighParts6907P

namespace OMA.FourthBoundary.HighParts6907P
open HighCommonProof HighJointProposal HighJoinGeometry69
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def r1 : List Move := eval% ((moves.drop 40).take 40)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def v1 : ℕ := eval% (moveWords row geo.total 1431462166 8388608 r1)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem eq1 : moveWords row geo.total 1431462166 8388608 r1=v1 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def z1 : List ℕ := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def p1 : ℕ := eval% (listedBits 0 z1)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem peq1 : listedBits 0 z1=p1 := by decide +kernel
end OMA.FourthBoundary.HighParts6907P

namespace OMA.FourthBoundary.HighParts6907P
open HighCommonProof HighJointProposal HighJoinGeometry69
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem rParts : moves=r0 ++ r1 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem zParts : offsets 1431462166 (pts.map Prod.fst++exceptions)=z0 ++ z1 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem filled : moveWords row geo.total 1431462166 8388608 moves ||| cut (listedBits 0 (offsets 1431462166 (pts.map Prod.fst++exceptions))) 8388608=mask 8388608 := by
  rw [rParts,zParts]
  simp only [move_append,listed_append,eq0,eq1,peq0,peq1]
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem actual (good : ∀ t i,(row t).testBit i=true → Hits geo.common.toFinset t i) (q : ℕ) (low : 1423073559≤q) (high : q≤1431462166) : AvoidRep ReservedHigh69.reserve 69 q := by
  have h:=band geo 69 row good 1431462166 8388608 moves moveValid pts valid exceptions filled q high (by omega)
  exact h.elim id (by simp [exceptions])
end OMA.FourthBoundary.HighParts6907P

namespace OMA.FourthBoundary.HighParts6908P
open HighCommonProof HighJoinGeometry69
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def pts : List Point := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def exceptions : List ℕ := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem valid : pts.all (checkPoint geo 69)=true := by decide +kernel
end OMA.FourthBoundary.HighParts6908P

namespace OMA.FourthBoundary.HighParts6908P
open HighCommonProof HighJointProposal HighJoinGeometry69
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def r0 : List Move := eval% ((moves.drop 0).take 40)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def v0 : ℕ := eval% (moveWords row geo.total 1439850774 8388608 r0)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem eq0 : moveWords row geo.total 1439850774 8388608 r0=v0 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def z0 : List ℕ := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def p0 : ℕ := eval% (listedBits 0 z0)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem peq0 : listedBits 0 z0=p0 := by decide +kernel
end OMA.FourthBoundary.HighParts6908P

namespace OMA.FourthBoundary.HighParts6908P
open HighCommonProof HighJointProposal HighJoinGeometry69
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def r1 : List Move := eval% ((moves.drop 40).take 40)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def v1 : ℕ := eval% (moveWords row geo.total 1439850774 8388608 r1)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem eq1 : moveWords row geo.total 1439850774 8388608 r1=v1 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def z1 : List ℕ := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def p1 : ℕ := eval% (listedBits 0 z1)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem peq1 : listedBits 0 z1=p1 := by decide +kernel
end OMA.FourthBoundary.HighParts6908P

namespace OMA.FourthBoundary.HighParts6908P
open HighCommonProof HighJointProposal HighJoinGeometry69
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem rParts : moves=r0 ++ r1 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem zParts : offsets 1439850774 (pts.map Prod.fst++exceptions)=z0 ++ z1 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem filled : moveWords row geo.total 1439850774 8388608 moves ||| cut (listedBits 0 (offsets 1439850774 (pts.map Prod.fst++exceptions))) 8388608=mask 8388608 := by
  rw [rParts,zParts]
  simp only [move_append,listed_append,eq0,eq1,peq0,peq1]
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem actual (good : ∀ t i,(row t).testBit i=true → Hits geo.common.toFinset t i) (q : ℕ) (low : 1431462167≤q) (high : q≤1439850774) : AvoidRep ReservedHigh69.reserve 69 q := by
  have h:=band geo 69 row good 1439850774 8388608 moves moveValid pts valid exceptions filled q high (by omega)
  exact h.elim id (by simp [exceptions])
end OMA.FourthBoundary.HighParts6908P

namespace OMA.FourthBoundary.HighParts6909P
open HighCommonProof HighJoinGeometry69
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def pts : List Point := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def exceptions : List ℕ := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem valid : pts.all (checkPoint geo 69)=true := by decide +kernel
end OMA.FourthBoundary.HighParts6909P

namespace OMA.FourthBoundary.HighParts6909P
open HighCommonProof HighJointProposal HighJoinGeometry69
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def r0 : List Move := eval% ((moves.drop 0).take 40)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def v0 : ℕ := eval% (moveWords row geo.total 1445007302 5156528 r0)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem eq0 : moveWords row geo.total 1445007302 5156528 r0=v0 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def z0 : List ℕ := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def p0 : ℕ := eval% (listedBits 0 z0)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem peq0 : listedBits 0 z0=p0 := by decide +kernel
end OMA.FourthBoundary.HighParts6909P

namespace OMA.FourthBoundary.HighParts6909P
open HighCommonProof HighJointProposal HighJoinGeometry69
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def r1 : List Move := eval% ((moves.drop 40).take 40)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def v1 : ℕ := eval% (moveWords row geo.total 1445007302 5156528 r1)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem eq1 : moveWords row geo.total 1445007302 5156528 r1=v1 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def z1 : List ℕ := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def p1 : ℕ := eval% (listedBits 0 z1)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem peq1 : listedBits 0 z1=p1 := by decide +kernel
end OMA.FourthBoundary.HighParts6909P

namespace OMA.FourthBoundary.HighParts6909P
open HighCommonProof HighJointProposal HighJoinGeometry69
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem rParts : moves=r0 ++ r1 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem zParts : offsets 1445007302 (pts.map Prod.fst++exceptions)=z0 ++ z1 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem filled : moveWords row geo.total 1445007302 5156528 moves ||| cut (listedBits 0 (offsets 1445007302 (pts.map Prod.fst++exceptions))) 5156528=mask 5156528 := by
  rw [rParts,zParts]
  simp only [move_append,listed_append,eq0,eq1,peq0,peq1]
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem actual (good : ∀ t i,(row t).testBit i=true → Hits geo.common.toFinset t i) (q : ℕ) (low : 1439850775≤q) (high : q≤1445007302) : AvoidRep ReservedHigh69.reserve 69 q := by
  have h:=band geo 69 row good 1445007302 5156528 moves moveValid pts valid exceptions filled q high (by omega)
  exact h.elim id (by simp [exceptions])
end OMA.FourthBoundary.HighParts6909P

namespace OMA.FourthBoundary.HighJointBank
open HighSharedSeven
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def g24 : List ℕ := [107,103,101,97,89,83,79,73,71,67,61,59,53,47,43,41,37,31,29,23,19,17,13,11]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def ps24 := g24
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def first24 : WideSeven.Bank := WideSeven.Bank88.s24
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem low24 : first24=WideSeven.extend 350000000 ps24 WideSeven.seed := by
  have same : ps24=WideSeven.Bank88.p24 := by decide +kernel
  rw [same];exact WideSeven.Bank88.correct24
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def last24 : ℕ := eval% (extend g24 seed).2
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem step24 : last24=(extend g24 seed).2 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def s24 : Bank := (first24,last24)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem equals24 : s24=extend ps24 seed := by
  apply Prod.ext
  · rw [first];exact low24
  · exact step24
end OMA.FourthBoundary.HighJointBank

namespace OMA.FourthBoundary.HighJointBank
open HighSharedSeven
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def g40 : List ℕ := [193,191,181,179,173,167,163,157,151,149,139,137,131,127,113,109]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def ps40 := g40 ++ ps24
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def first40 : WideSeven.Bank := WideSeven.Bank88.s40
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem low40 : first40=WideSeven.extend 350000000 ps40 WideSeven.seed := by
  have same : ps40=WideSeven.Bank88.p40 := by decide +kernel
  rw [same];exact WideSeven.Bank88.correct40
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def last40 : ℕ := eval% (extend g40 s24).2
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem step40 : last40=(extend g40 s24).2 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def s40 : Bank := (first40,last40)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem equals40 : s40=extend ps40 seed := by
  apply Prod.ext
  · rw [first];exact low40
  · rw [ps40,extend_append,←equals24];exact step40
end OMA.FourthBoundary.HighJointBank

namespace OMA.FourthBoundary.HighJointBank
open HighSharedSeven
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def g48 : List ℕ := [239,233,229,227,223,211,199,197]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def ps48 := g48 ++ ps40
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def first48 : WideSeven.Bank := eval% (WideSeven.extend 350000000 g48 s40.1)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem lowPart48_0 : first48.1=(WideSeven.extend 350000000 g48 s40.1).1 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem lowPart48_1 : first48.2.1=(WideSeven.extend 350000000 g48 s40.1).2.1 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem lowPart48_2 : first48.2.2.1=(WideSeven.extend 350000000 g48 s40.1).2.2.1 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem lowPart48_3 : first48.2.2.2.1=(WideSeven.extend 350000000 g48 s40.1).2.2.2.1 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem lowPart48_4 : first48.2.2.2.2.1=(WideSeven.extend 350000000 g48 s40.1).2.2.2.2.1 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem lowPart48_5 : first48.2.2.2.2.2=(WideSeven.extend 350000000 g48 s40.1).2.2.2.2.2 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem stepLow48 : first48=WideSeven.extend 350000000 g48 s40.1 := Prod.ext lowPart48_0 (Prod.ext lowPart48_1 (Prod.ext lowPart48_2 (Prod.ext lowPart48_3 (Prod.ext lowPart48_4 (lowPart48_5)))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem low48 : first48=WideSeven.extend 350000000 ps48 WideSeven.seed := by
  rw [ps48,WideSeven.extend_append,←low40];exact stepLow48
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def last48 : ℕ := eval% (extend g48 s40).2
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem step48 : last48=(extend g48 s40).2 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def s48 : Bank := (first48,last48)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem equals48 : s48=extend ps48 seed := by
  apply Prod.ext
  · rw [first];exact low48
  · rw [ps48,extend_append,←equals40];exact step48
end OMA.FourthBoundary.HighJointBank

namespace OMA.FourthBoundary.HighJointBank
open HighSharedSeven
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def g52 : List ℕ := [263,257,251,241]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def ps52 := g52 ++ ps48
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def first52 : WideSeven.Bank := WideSeven.Bank88.s52
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem low52 : first52=WideSeven.extend 350000000 ps52 WideSeven.seed := by
  have same : ps52=WideSeven.Bank88.p52 := by decide +kernel
  rw [same];exact WideSeven.Bank88.correct52
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def last52 : ℕ := eval% (extend g52 s48).2
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem step52 : last52=(extend g52 s48).2 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def s52 : Bank := (first52,last52)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem equals52 : s52=extend ps52 seed := by
  apply Prod.ext
  · rw [first];exact low52
  · rw [ps52,extend_append,←equals48];exact step52
end OMA.FourthBoundary.HighJointBank

namespace OMA.FourthBoundary.HighJointBank
open HighSharedSeven
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def g56 : List ℕ := [281,277,271,269]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def ps56 := g56 ++ ps52
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def first56 : WideSeven.Bank := WideSeven.Bank88.s56
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem low56 : first56=WideSeven.extend 350000000 ps56 WideSeven.seed := by
  have same : ps56=WideSeven.Bank88.p56 := by decide +kernel
  rw [same];exact WideSeven.Bank88.correct56
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def last56 : ℕ := eval% (extend g56 s52).2
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem step56 : last56=(extend g56 s52).2 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def s56 : Bank := (first56,last56)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem equals56 : s56=extend ps56 seed := by
  apply Prod.ext
  · rw [first];exact low56
  · rw [ps56,extend_append,←equals52];exact step56
end OMA.FourthBoundary.HighJointBank

namespace OMA.FourthBoundary.HighJointBank
open HighSharedSeven
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def g60 : List ℕ := [311,307,293,283]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def ps60 := g60 ++ ps56
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def first60 : WideSeven.Bank := WideSeven.Bank88.s60
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem low60 : first60=WideSeven.extend 350000000 ps60 WideSeven.seed := by
  have same : ps60=WideSeven.Bank88.p60 := by decide +kernel
  rw [same];exact WideSeven.Bank88.correct60
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def last60 : ℕ := eval% (extend g60 s56).2
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem step60 : last60=(extend g60 s56).2 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def s60 : Bank := (first60,last60)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem equals60 : s60=extend ps60 seed := by
  apply Prod.ext
  · rw [first];exact low60
  · rw [ps60,extend_append,←equals56];exact step60
end OMA.FourthBoundary.HighJointBank

namespace OMA.FourthBoundary.HighJointBank
open HighSharedSeven
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def g64 : List ℕ := [337,331,317,313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def ps64 := g64 ++ ps60
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def first64 : WideSeven.Bank := WideSeven.Bank88.s64
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem low64 : first64=WideSeven.extend 350000000 ps64 WideSeven.seed := by
  have same : ps64=WideSeven.Bank88.p64 := by decide +kernel
  rw [same];exact WideSeven.Bank88.correct64
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def last64 : ℕ := eval% (extend g64 s60).2
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem step64 : last64=(extend g64 s60).2 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def s64 : Bank := (first64,last64)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem equals64 : s64=extend ps64 seed := by
  apply Prod.ext
  · rw [first];exact low64
  · rw [ps64,extend_append,←equals60];exact step64
end OMA.FourthBoundary.HighJointBank

namespace OMA.FourthBoundary.HighJointBank
open HighSharedSeven
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def g66 : List ℕ := [349,347]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def ps66 := g66 ++ ps64
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def first66 : WideSeven.Bank := eval% (WideSeven.extend 350000000 g66 s64.1)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem lowPart66_0 : first66.1=(WideSeven.extend 350000000 g66 s64.1).1 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem lowPart66_1 : first66.2.1=(WideSeven.extend 350000000 g66 s64.1).2.1 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem lowPart66_2 : first66.2.2.1=(WideSeven.extend 350000000 g66 s64.1).2.2.1 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem lowPart66_3 : first66.2.2.2.1=(WideSeven.extend 350000000 g66 s64.1).2.2.2.1 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem lowPart66_4 : first66.2.2.2.2.1=(WideSeven.extend 350000000 g66 s64.1).2.2.2.2.1 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem lowPart66_5 : first66.2.2.2.2.2=(WideSeven.extend 350000000 g66 s64.1).2.2.2.2.2 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem stepLow66 : first66=WideSeven.extend 350000000 g66 s64.1 := Prod.ext lowPart66_0 (Prod.ext lowPart66_1 (Prod.ext lowPart66_2 (Prod.ext lowPart66_3 (Prod.ext lowPart66_4 (lowPart66_5)))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem low66 : first66=WideSeven.extend 350000000 ps66 WideSeven.seed := by
  rw [ps66,WideSeven.extend_append,←low64];exact stepLow66
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def last66 : ℕ := eval% (extend g66 s64).2
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem step66 : last66=(extend g66 s64).2 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def s66 : Bank := (first66,last66)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem equals66 : s66=extend ps66 seed := by
  apply Prod.ext
  · rw [first];exact low66
  · rw [ps66,extend_append,←equals64];exact step66
end OMA.FourthBoundary.HighJointBank

namespace OMA.FourthBoundary.HighJointBank
open HighSharedSeven
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def g68 : List ℕ := [359,353]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def ps68 := g68 ++ ps66
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def first68 : WideSeven.Bank := WideSeven.Bank88.s68
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem low68 : first68=WideSeven.extend 350000000 ps68 WideSeven.seed := by
  have same : ps68=WideSeven.Bank88.p68 := by decide +kernel
  rw [same];exact WideSeven.Bank88.correct68
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def last68 : ℕ := eval% (extend g68 s66).2
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem step68 : last68=(extend g68 s66).2 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def s68 : Bank := (first68,last68)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem equals68 : s68=extend ps68 seed := by
  apply Prod.ext
  · rw [first];exact low68
  · rw [ps68,extend_append,←equals66];exact step68
end OMA.FourthBoundary.HighJointBank

namespace OMA.FourthBoundary.HighJointBank
open HighSharedSeven
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def g70 : List ℕ := [379,367]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def ps70 := g70 ++ ps68
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def s70 : Bank := eval% (extend g70 s68)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem h70_0 : s70.1.1=(extend g70 s68).1.1 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem h70_1 : s70.1.2.1=(extend g70 s68).1.2.1 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem h70_2 : s70.1.2.2.1=(extend g70 s68).1.2.2.1 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem h70_3 : s70.1.2.2.2.1=(extend g70 s68).1.2.2.2.1 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem h70_4 : s70.1.2.2.2.2.1=(extend g70 s68).1.2.2.2.2.1 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem h70_5 : s70.1.2.2.2.2.2=(extend g70 s68).1.2.2.2.2.2 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem h70_6 : s70.2=(extend g70 s68).2 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem edge70 : s70=extend g70 s68 := Prod.ext (Prod.ext h70_0 (Prod.ext h70_1 (Prod.ext h70_2 (Prod.ext h70_3 (Prod.ext h70_4 (h70_5)))))) h70_6
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem equals70 : s70=extend ps70 seed := by
  rw [ps70,extend_append,←equals68];exact edge70
end OMA.FourthBoundary.HighJointBank

namespace OMA.FourthBoundary.HighJointBank
open HighSharedSeven
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def g72 : List ℕ := [389,383]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def ps72 := g72 ++ ps70
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def s72 : Bank := eval% (extend g72 s70)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem h72_0 : s72.1.1=(extend g72 s70).1.1 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem h72_1 : s72.1.2.1=(extend g72 s70).1.2.1 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem h72_2 : s72.1.2.2.1=(extend g72 s70).1.2.2.1 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem h72_3 : s72.1.2.2.2.1=(extend g72 s70).1.2.2.2.1 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem h72_4 : s72.1.2.2.2.2.1=(extend g72 s70).1.2.2.2.2.1 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem h72_5 : s72.1.2.2.2.2.2=(extend g72 s70).1.2.2.2.2.2 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem h72_6 : s72.2=(extend g72 s70).2 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem edge72 : s72=extend g72 s70 := Prod.ext (Prod.ext h72_0 (Prod.ext h72_1 (Prod.ext h72_2 (Prod.ext h72_3 (Prod.ext h72_4 (h72_5)))))) h72_6
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem equals72 : s72=extend ps72 seed := by
  rw [ps72,extend_append,←equals70];exact edge72
end OMA.FourthBoundary.HighJointBank

namespace OMA.FourthBoundary.HighJointBank
open HighSharedSeven
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def g74 : List ℕ := [401,397]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def ps74 := g74 ++ ps72
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def s74 : Bank := eval% (extend g74 s72)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem h74_0 : s74.1.1=(extend g74 s72).1.1 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem h74_1 : s74.1.2.1=(extend g74 s72).1.2.1 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem h74_2 : s74.1.2.2.1=(extend g74 s72).1.2.2.1 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem h74_3 : s74.1.2.2.2.1=(extend g74 s72).1.2.2.2.1 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem h74_4 : s74.1.2.2.2.2.1=(extend g74 s72).1.2.2.2.2.1 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem h74_5 : s74.1.2.2.2.2.2=(extend g74 s72).1.2.2.2.2.2 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem h74_6 : s74.2=(extend g74 s72).2 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem edge74 : s74=extend g74 s72 := Prod.ext (Prod.ext h74_0 (Prod.ext h74_1 (Prod.ext h74_2 (Prod.ext h74_3 (Prod.ext h74_4 (h74_5)))))) h74_6
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem equals74 : s74=extend ps74 seed := by
  rw [ps74,extend_append,←equals72];exact edge74
end OMA.FourthBoundary.HighJointBank

namespace OMA.FourthBoundary.HighJointRows
open HighSharedSeven HighJointBank
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def row (t : ℕ) := if t≤7 then entry s74 t else 0
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem good (t i : ℕ) (hit : (row t).testBit i=true) : Hits ps74.toFinset t i := by
  by_cases small : t≤7
  · simp only [row,small,if_true,equals74] at hit
    exact sound ps74 (by decide +kernel) t i small hit
  · simp [row,small] at hit
end OMA.FourthBoundary.HighJointRows

namespace OMA.FourthBoundary.HighJointVerification
open HighJointProposal HighJointBank HighSharedSeven
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem b1 : data.1.1=s74.1.1 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem b2 : data.1.2.1=s74.1.2.1 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem b3 : data.1.2.2.1=s74.1.2.2.1 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem b4 : data.1.2.2.2.1=s74.1.2.2.2.1 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem b5 : data.1.2.2.2.2.1=s74.1.2.2.2.2.1 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem b6 : data.1.2.2.2.2.2=s74.1.2.2.2.2.2 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem b7 : data.2=s74.2 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem same : data=s74 := Prod.ext (Prod.ext b1 (Prod.ext b2 (Prod.ext b3 (Prod.ext b4 (Prod.ext b5 b6))))) b7
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem rows : HighJointProposal.row=HighJointRows.row := by
  funext t
  simp only [HighJointProposal.row,HighJointRows.row,same]
end OMA.FourthBoundary.HighJointVerification

namespace OMA.FourthBoundary.HighJoin69
open HighJointProposal HighJointBank HighJoinGeometry69
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem represents (t i : ℕ) (hit : (row t).testBit i=true) : Hits geo.common.toFinset t i := by
  have same : geo.common.toFinset=ps74.toFinset := by decide +kernel
  rw [same];apply HighJointRows.good t i;
  simpa only [←HighJointVerification.rows] using hit
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem complete : ReservedHigh69.Seed := by
  intro q lo hi
  by_cases h0 : q≤1372741910
  · exact HighJointPilot69.actual represents q (by omega) h0
  by_cases h1 : q≤1381130518
  · exact HighRaw69Band01.actual represents q (by omega) h1
  by_cases h2 : q≤1389519126
  · exact HighRaw69Band02.actual represents q (by omega) h2
  by_cases h3 : q≤1397907734
  · exact HighParts6903P.actual represents q (by omega) h3
  by_cases h4 : q≤1406296342
  · exact HighParts6904P.actual represents q (by omega) h4
  by_cases h5 : q≤1414684950
  · exact HighParts6905P.actual represents q (by omega) h5
  by_cases h6 : q≤1423073558
  · exact HighParts6906P.actual represents q (by omega) h6
  by_cases h7 : q≤1431462166
  · exact HighParts6907P.actual represents q (by omega) h7
  by_cases h8 : q≤1439850774
  · exact HighParts6908P.actual represents q (by omega) h8
  exact HighParts6909P.actual represents q (by omega) (by omega)
end OMA.FourthBoundary.HighJoin69

namespace OMA.FourthBoundary.HighJoinGeometry71
open HighCommonProof
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def common : List ℕ := [11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,379,383,389,397,401]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def exterior : List ℕ := [7,373,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509,521,523,541,547,557,563,569,571,577,587,593,599,601,607,613,617,619,631,641,643,647,653,659,661,673,677,683,691,701,709,719,727,733,739,743,751,757,761,769,773,787,797,809,811,821,823,827]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def geo : Geometry (∅ : Finset ℕ) := ⟨common,exterior,74,1422813349,5488562787750564714517046059520419906840855977409882757316527364830644440941235390716409323924717867690230262046252476416,964902017423320794332076272681499482831093400280662907340652603309254761399622257826501868280571791123428188899127366495845070606537884179334249174382499504869407673960222015114217804074674184394908126494753831235441169336747087131262358245391466624,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def moves : List Move := [(3,0,[]),(4,10,[7]),(4,80653661,[373]),(5,80653671,[7,373]),(4,116595554,[409]),(4,128423603,[419]),(4,130893217,[421]),(4,143779788,[431]),(4,146467188,[433]),(4,154755766,[439]),(4,160473625,[443]),(4,169345680,[449]),(4,181741270,[457]),(4,188188231,[461]),(4,191475284,[463]),(4,198178383,[467]),(4,219346552,[479]),(4,234371394,[487]),(4,242166869,[491]),(5,116595564,[7,409]),(5,128423613,[7,419]),(5,130893227,[7,421]),(5,143779798,[7,431]),(5,146467198,[7,433]),(5,154755776,[7,439]),(5,160473635,[7,443]),(5,169345690,[7,449]),(5,181741280,[7,457]),(5,188188241,[7,461]),(5,191475294,[7,463]),(5,198178393,[7,467]),(5,219346562,[7,479]),(5,234371404,[7,487]),(5,242166879,[7,491]),(5,258339585,[7,499]),(5,266723152,[7,503]),(5,279679029,[7,509]),(5,307000912,[7,521]),(5,311742151,[7,523]),(5,197249215,[373,409]),(5,209077264,[373,419]),(5,211546878,[373,421]),(5,224433449,[373,431]),(5,227120849,[373,433]),(5,235409427,[373,439]),(5,241127286,[373,443]),(5,249999341,[373,449]),(5,262394931,[373,457]),(5,268841892,[373,461]),(5,272128945,[373,463]),(5,278832044,[373,467]),(5,300000213,[373,479]),(6,197249225,[7,373,409]),(6,209077274,[7,373,419]),(6,211546888,[7,373,421]),(6,224433459,[7,373,431]),(6,227120859,[7,373,433]),(6,235409437,[7,373,439]),(6,241127296,[7,373,443]),(6,249999351,[7,373,449]),(6,262394941,[7,373,457]),(6,268841902,[7,373,461]),(6,272128955,[7,373,463]),(6,278832054,[7,373,467]),(6,300000223,[7,373,479]),(6,315025065,[7,373,487]),(6,322820540,[7,373,491]),(6,338993246,[7,373,499]),(6,347376813,[7,373,503]),(6,360332690,[7,373,509]),(5,245019157,[409,419]),(5,247488771,[409,421]),(5,260375342,[409,431]),(5,263062742,[409,433]),(5,271351320,[409,439]),(5,277069179,[409,443]),(5,285941234,[409,449]),(5,298336824,[409,457]),(5,304783785,[409,461]),(5,308070838,[409,463]),(5,259316820,[419,421]),(5,272203391,[419,431]),(5,274890791,[419,433]),(5,283179369,[419,439]),(5,288897228,[419,443]),(5,297769283,[419,449]),(5,310164873,[419,457]),(5,274673005,[421,431]),(5,277360405,[421,433]),(5,285648983,[421,439]),(5,291366842,[421,443]),(5,300238897,[421,449]),(5,312634487,[421,457]),(5,290246976,[431,433]),(5,298535554,[431,439]),(5,304253413,[431,443]),(5,313125468,[431,449]),(5,301222954,[433,439]),(5,306940813,[433,443]),(6,245019167,[7,409,419]),(6,247488781,[7,409,421]),(6,260375352,[7,409,431]),(6,263062752,[7,409,433]),(6,271351330,[7,409,439]),(6,277069189,[7,409,443]),(6,285941244,[7,409,449]),(6,298336834,[7,409,457]),(6,304783795,[7,409,461]),(6,308070848,[7,409,463]),(6,314773947,[7,409,467]),(6,335942116,[7,409,479]),(6,350966958,[7,409,487]),(6,358762433,[7,409,491]),(6,259316830,[7,419,421]),(6,272203401,[7,419,431]),(6,274890801,[7,419,433]),(6,283179379,[7,419,439]),(6,288897238,[7,419,443]),(6,297769293,[7,419,449]),(6,310164883,[7,419,457]),(6,316611844,[7,419,461]),(6,319898897,[7,419,463]),(6,326601996,[7,419,467]),(6,347770165,[7,419,479]),(6,362795007,[7,419,487]),(6,370590482,[7,419,491]),(6,274673015,[7,421,431]),(6,277360415,[7,421,433]),(6,285648993,[7,421,439]),(6,291366852,[7,421,443]),(6,300238907,[7,421,449]),(6,312634497,[7,421,457]),(6,319081458,[7,421,461]),(6,322368511,[7,421,463]),(6,329071610,[7,421,467]),(6,350239779,[7,421,479]),(6,365264621,[7,421,487]),(6,290246986,[7,431,433]),(6,298535564,[7,431,439]),(6,304253423,[7,431,443]),(6,313125478,[7,431,449]),(6,325521068,[7,431,457]),(6,331968029,[7,431,461]),(6,335255082,[7,431,463]),(6,341958181,[7,431,467]),(6,363126350,[7,431,479]),(6,301222964,[7,433,439]),(6,306940823,[7,433,443]),(6,315812878,[7,433,449]),(6,328208468,[7,433,457]),(6,334655429,[7,433,461]),(6,337942482,[7,433,463]),(6,344645581,[7,433,467]),(6,365813750,[7,433,479]),(6,315229401,[7,439,443]),(6,324101456,[7,439,449]),(6,336497046,[7,439,457]),(6,342944007,[7,439,461]),(6,346231060,[7,439,463]),(6,352934159,[7,439,467]),(6,329819315,[7,443,449]),(6,342214905,[7,443,457]),(6,348661866,[7,443,461]),(6,351948919,[7,443,463]),(6,358652018,[7,443,467]),(6,351086960,[7,449,457]),(6,357533921,[7,449,461]),(6,360820974,[7,449,463]),(6,367524073,[7,449,467]),(6,369929511,[7,457,461]),(6,325672818,[373,409,419]),(6,328142432,[373,409,421]),(6,341029003,[373,409,431]),(6,343716403,[373,409,433]),(6,352004981,[373,409,439]),(6,357722840,[373,409,443]),(6,366594895,[373,409,449]),(6,339970481,[373,419,421]),(6,352857052,[373,419,431]),(6,355544452,[373,419,433]),(6,363833030,[373,419,439]),(6,369550889,[373,419,443]),(6,355326666,[373,421,431]),(6,358014066,[373,421,433]),(6,366302644,[373,421,439]),(6,372020503,[373,421,443]),(6,370900637,[373,431,433]),(7,325672828,[7,373,409,419]),(7,328142442,[7,373,409,421]),(7,341029013,[7,373,409,431]),(7,343716413,[7,373,409,433]),(7,352004991,[7,373,409,439]),(7,357722850,[7,373,409,443]),(7,366594905,[7,373,409,449]),(7,378990495,[7,373,409,457]),(7,385437456,[7,373,409,461]),(7,388724509,[7,373,409,463]),(7,395427608,[7,373,409,467]),(7,416595777,[7,373,409,479]),(7,431620619,[7,373,409,487]),(7,339970491,[7,373,419,421]),(7,352857062,[7,373,419,431]),(7,355544462,[7,373,419,433]),(7,363833040,[7,373,419,439]),(7,369550899,[7,373,419,443]),(7,378422954,[7,373,419,449]),(7,390818544,[7,373,419,457]),(7,397265505,[7,373,419,461]),(7,400552558,[7,373,419,463]),(7,407255657,[7,373,419,467]),(7,428423826,[7,373,419,479]),(7,355326676,[7,373,421,431]),(7,358014076,[7,373,421,433]),(7,366302654,[7,373,421,439]),(7,372020513,[7,373,421,443]),(7,380892568,[7,373,421,449]),(7,393288158,[7,373,421,457]),(7,399735119,[7,373,421,461]),(7,403022172,[7,373,421,463]),(7,409725271,[7,373,421,467]),(7,430893440,[7,373,421,479]),(7,370900647,[7,373,431,433]),(7,379189225,[7,373,431,439]),(7,384907084,[7,373,431,443]),(7,393779139,[7,373,431,449]),(7,406174729,[7,373,431,457]),(7,412621690,[7,373,431,461]),(7,415908743,[7,373,431,463]),(7,422611842,[7,373,431,467]),(7,381876625,[7,373,433,439]),(7,387594484,[7,373,433,443]),(7,396466539,[7,373,433,449]),(7,408862129,[7,373,433,457]),(7,415309090,[7,373,433,461]),(7,418596143,[7,373,433,463]),(7,425299242,[7,373,433,467]),(7,395883062,[7,373,439,443]),(7,404755117,[7,373,439,449]),(7,417150707,[7,373,439,457]),(7,423597668,[7,373,439,461]),(7,426884721,[7,373,439,463]),(7,410472976,[7,373,443,449]),(7,422868566,[7,373,443,457])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem moveValid : moves.all (checkMove geo 71)=true := by decide +kernel
end OMA.FourthBoundary.HighJoinGeometry71

namespace OMA.FourthBoundary.HighParts7100P
open HighCommonProof HighJoinGeometry71
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def pts : List Point := [(1417715087,[41,149,293,353,367,389,397,401],[7,373,409,421,433]),(1417718154,[17,29,349,367,383,397,401],[7,409,419,461]),(1417725152,[79,317,359,383,397,401],[373,419,467]),(1417726286,[193,283,313,347,359,379,389,401],[7,373,409,419,443]),(1417732342,[191,197,281,337,359,383,397,401],[7,373,409,419,421]),(1417738853,[11,19,353,359,379,383,397],[7,409,421,443]),(1417743416,[31,181,347,349,359,389,397,401],[7,373,409,421,449]),(1417773404,[179,199,317,349,367,383,397,401],[7,373,409,419,443]),(1417773573,[149,179,281,349,367,397,401],[7,409,419,421]),(1417775859,[139,251,269,379,383,389,397,401],[7,373,409,419,463]),(1417777892,[149,227,313,347,389,397,401],[7,409,431,439]),(1417780578,[61,293,337,367,397,401],[373,421,439]),(1417781337,[83,263,359,379,389,397,401],[7,373,409,509]),(1417789031,[151,229,331,337,347,389,401],[7,409,419,421]),(1417794488,[263,281,293,349,359,367,379,401],[7,373,409,421,431]),(1417799313,[191,223,311,367,379,397,401],[7,373,431,467]),(1417799652,[53,293,331,337,379,389,397],[7,409,419,449]),(1417805296,[97,241,347,353,359,383,389],[7,409,419,431]),(1417806214,[19,241,281,347,367,383,397,401],[7,373,409,421,431]),(1417815020,[283,293,347,349,379,383,389,397],[7,373,409,443,463]),(1417816227,[107,257,283,359,367,383,397,401],[7,373,409,419,443]),(1417830473,[29,71,353,359,367,379,383,397],[7,373,419,421,431]),(1417830698,[41,307,311,313,367,383,397,401],[7,373,409,431,433]),(1417830851,[53,239,331,347,349,383,389,397],[7,373,409,419,431]),(1417832037,[31,283,311,353,359,379,389,401],[7,373,419,421,431]),(1417833192,[59,271,307,331,359,389,397,401],[7,373,409,419,439]),(1417836270,[139,229,347,367,383,389,397],[7,373,443,463]),(1417837273,[173,239,269,311,383,389,397,401],[7,373,409,419,431]),(1417845750,[67,271,293,353,359,379,401],[7,409,419,421]),(1417852107,[19,29,313,367,379,383,397,401],[7,373,409,421,449]),(1417853325,[43,167,347,349,359,379,389,397],[7,373,409,421,433]),(1417874089,[181,251,347,359,367,379,397,401],[7,373,421,433,443]),(1417881372,[197,263,313,349,353,367,397,401],[7,373,409,421,433]),(1417890664,[13,79,313,359,367,397,401],[7,409,421,431]),(1417893826,[59,331,353,379,383,389,401],[373,409,421,443]),(1417893900,[43,59,347,349,353,367,389,397],[7,373,409,419,421]),(1417901942,[59,269,331,337,379,389,397,401],[7,373,419,431,443]),(1417925792,[31,281,331,353,379,383,389],[7,409,431,433]),(1417925894,[227,229,331,349,379,383,397,401],[7,373,409,421,461]),(1417935669,[233,281,311,317,349,389,397,401],[7,373,409,421,439]),(1417936791,[157,277,307,331,379,383,389,397],[7,373,419,421,431]),(1417943890,[157,281,347,349,359,379,389,401],[7,373,409,433,443]),(1417947512,[41,269,347,353,367,389,397,401],[7,373,419,439,443]),(1417956994,[149,239,251,367,383,389,397],[7,409,419,433]),(1417961917,[61,109,347,349,353,397,401],[7,409,421,433]),(1417969084,[239,293,337,347,367,379,397],[7,419,431,433]),(1417972484,[227,263,283,311,367,379,389,401],[7,373,409,419,421]),(1417982130,[173,307,311,353,359,367,383,389],[7,373,409,419,431]),(1417983365,[79,241,331,367,397,401],[7,439,463]),(1417984095,[277,307,317,359,383,389,397],[373,409,419,421]),(1417991688,[67,283,307,331,353,383,397,401],[7,373,409,421,433]),(1417992273,[277,281,293,349,359,379,389],[7,409,419,431]),(1417995639,[241,251,307,353,367,379,383,401],[7,373,419,421,433]),(1418006875,[127,199,317,347,367,383,389,397],[7,373,409,419,431]),(1418010197,[19,43,347,367,379,383,389],[7,409,421,439]),(1418013648,[241,263,313,347,349,379,397,401],[7,373,409,421,443]),(1418014294,[41,127,173,367,383,389,397,401],[7,373,409,421,431]),(1418015647,[79,229,293,349,359,383,397,401],[7,373,409,419,431]),(1418017898,[53,181,349,359,383,389,401],[7,409,433,443]),(1418022352,[211,229,353,359,367,379,389,397,401],[7,373,409,419,421,443]),(1418031413,[47,103,317,347,367,389,397,401],[7,373,409,419,439]),(1418033498,[271,307,337,353,359,367,379,397],[7,373,409,419,457]),(1418037203,[197,269,277,349,367,383,397,401],[7,373,409,419,443]),(1418053847,[97,233,311,331,379,383,397,401],[7,373,419,421,431]),(1418055338,[211,223,269,347,379,383,397,401],[7,373,409,421,439]),(1418061690,[127,281,313,353,379,389,397,401],[7,373,409,421,463]),(1418066505,[191,317,337,347,359,367,397,401],[7,373,409,433,449]),(1418067113,[179,239,347,349,353,383,389,397],[7,373,409,421,443]),(1418067572,[283,307,337,353,383,397],[7,419,491]),(1418069347,[179,271,307,349,353,379,383,389],[7,373,409,419,421]),(1418102643,[73,281,307,337,379,383,397],[7,409,421,431]),(1418126653,[53,173,313,347,383,389,397,401],[7,373,409,431,439]),(1418128031,[107,167,331,337,349,397,401],[7,409,419,421]),(1418133219,[61,127,349,359,367,379,383,401],[7,373,419,421,433]),(1418135038,[13,167,277,337,379,389,397,401],[7,373,409,419,431]),(1418135725,[41,229,349,379,389,401],[373,409,443]),(1418137476,[149,293,331,337,367,397,401],[7,419,431,433]),(1418150821,[211,227,331,337,359,383,389,401],[7,373,409,419,439]),(1418165547,[311,313,337,367,389,397,401],[373,419,433,439]),(1418174547,[23,229,317,389,397,401],[373,419,433]),(1418183478,[151,311,331,337,367,379,383],[7,409,419,433]),(1418185403,[181,317,337,349,359,379,389,401],[7,373,421,431,443]),(1418185648,[23,181,331,349,359,383,389,397],[7,373,409,419,431]),(1418195164,[43,241,277,379,383,397,401],[7,409,431,443]),(1418204426,[11,223,337,353,359,383,389,401],[7,373,409,419,443]),(1418212378,[127,229,311,337,367,389,397,401],[7,373,409,421,439]),(1418220355,[149,223,331,349,367,383,389,397],[7,373,419,421,431]),(1418224492,[173,229,307,311,383,389,397,401],[7,373,409,421,439]),(1418231344,[13,149,227,367,383,389,397,401],[7,373,409,419,439]),(1418235712,[61,277,293,353,367,397,401],[7,409,421,439]),(1418237572,[181,227,349,359,367,383,389,401],[7,373,409,431,449]),(1418239364,[251,269,311,317,349,383,389,401],[7,373,409,419,431]),(1418243341,[13,199,331,337,359,379,397,401],[7,373,409,419,433]),(1418245549,[131,311,313,331,359,389,397,401],[7,373,409,431,443]),(1418247153,[113,137,223,349,379,383,397,401],[7,373,409,419,421]),(1418252492,[97,149,307,353,379,383,397,401],[7,373,419,421,433]),(1418254963,[89,347,349,367,397,401],[373,439,449]),(1418266869,[137,313,331,347,349,389,397,401],[7,373,421,431,443]),(1418267118,[83,163,269,367,379,389,397,401],[7,373,409,421,443]),(1418275914,[47,163,337,353,379,397,401],[7,419,421,439]),(1418280004,[59,317,331,353,359,383,389,397],[7,373,421,431,439]),(1418283421,[127,167,331,353,367,383,389,401],[7,373,409,421,439]),(1418284441,[167,331,337,349,353,379,389,397],[7,373,409,419,461]),(1418291818,[191,277,311,337,383,389,397],[7,409,431,433]),(1418312638,[17,227,349,353,379,383,389,397],[7,373,419,431,439]),(1418321251,[13,173,337,359,367,379,401],[7,409,419,433]),(1418324164,[211,227,269,353,383,397,401],[7,409,421,439]),(1418339334,[229,269,283,353,367,383,389,401],[7,373,409,421,443]),(1418343907,[107,139,337,349,367,379,383,401],[7,373,409,419,433]),(1418348956,[281,317,349,359,367,379,389,401],[7,373,419,421,479]),(1418351840,[73,269,307,337,359,379,383,397],[7,373,409,419,421]),(1418364008,[73,293,337,349,379,383,389,397,401],[7,373,409,419,431,439]),(1418366432,[239,271,293,353,367,379,389,397],[7,373,409,431,433]),(1418367724,[97,269,317,347,367,383,389,401],[7,373,409,421,443]),(1418368261,[71,307,311,347,379,383,389],[7,419,421,431]),(1418370353,[271,293,331,347,367,383,397,401],[7,373,421,439,449]),(1418370397,[173,283,313,349,359,379,389,401],[7,373,409,419,443]),(1418370579,[23,197,337,349,359,383,397,401],[7,373,409,431,433]),(1418373107,[67,241,313,347,367,379,397,401],[7,373,409,421,439]),(1418379471,[23,151,181,367,379,383,389,401],[7,373,409,419,421]),(1418381035,[103,281,311,337,367,379,383,397],[7,373,409,419,431]),(1418391466,[151,167,313,359,389,397,401],[7,409,421,449]),(1418396091,[151,173,311,359,379,383,397],[7,409,419,431]),(1418397678,[73,317,337,349,353,383,389],[7,419,421,431]),(1418399514,[263,311,337,353,359,379,397],[7,373,409,487]),(1418412825,[263,277,347,367,383,389,397,401],[7,373,421,449,463]),(1418424698,[97,233,347,349,353,383,389,397],[7,373,419,421,431]),(1418442167,[11,331,359,367,379,383,397,401],[7,409,421,443,449]),(1418443177,[61,223,313,331,379,389,397,401],[7,373,409,421,443]),(1418458147,[173,241,331,353,367,383,389],[7,409,419,431]),(1418459521,[83,181,311,353,359,379,383,401],[7,373,409,419,421]),(1418481794,[43,131,163,347,383,389,397,401],[7,373,409,419,421]),(1418485755,[257,263,293,367,383,389,397,401],[7,409,419,421,443]),(1418486208,[41,211,353,379,383,401],[373,409,439]),(1418486609,[83,293,317,337,349,359,389,401],[7,373,409,419,421]),(1418489182,[23,271,337,349,379,383,389,401],[7,373,409,439,443]),(1418494007,[83,277,311,359,367,389,397],[7,419,421,431]),(1418523312,[197,317,337,347,367,383,397],[7,419,431,439]),(1418530132,[137,241,251,331,379,383,389,401],[7,373,409,419,421]),(1418533762,[137,229,331,367,383,397,401],[7,421,431,443]),(1418542800,[181,251,269,359,367,383,389,397],[7,373,409,421,431]),(1418542858,[59,263,281,317,367,379,397,401],[7,373,409,419,421]),(1418551715,[73,139,311,337,383,389,397,401],[7,373,419,421,433]),(1418553732,[37,311,317,337,379,383,389,401],[7,373,419,421,449]),(1418555605,[97,163,233,349,383,389,397,401],[7,373,409,419,431]),(1418566012,[19,113,347,349,353,383,389,397],[7,373,409,421,431]),(1418572245,[227,281,317,353,367,389,397],[7,419,421,439]),(1418574376,[59,277,307,347,379,383,389],[7,409,419,431]),(1418575117,[43,251,347,359,379,383,389,397,401],[7,373,409,419,431,439]),(1418584373,[293,313,347,349,367,401],[373,421,443]),(1418585443,[197,281,347,367,383,397,401],[7,419,439,457]),(1418586711,[19,67,197,349,379,389,397,401],[7,373,409,419,421]),(1418588010,[193,257,313,359,379,383,397,401],[7,373,421,431,443]),(1418588775,[19,167,331,359,367,383,397,401],[7,373,419,421,439]),(1418594266,[167,311,313,337,379,389,401],[7,409,431,443]),(1418603650,[11,331,349,353,367,379,383,389,401],[7,373,409,421,431,439]),(1418611460,[173,211,311,331,379,383,397],[7,409,419,421]),(1418617016,[13,43,281,367,379,383,389,397],[7,373,409,421,431]),(1418639701,[197,263,293,367,383,397,401],[7,409,421,457]),(1418641169,[43,257,281,349,367,379,397,401],[7,373,409,421,433]),(1418649839,[11,19,347,349,359,367,379,401],[7,373,409,419,421]),(1418650423,[139,193,347,349,353,383,389,401],[7,373,409,421,439]),(1418658174,[131,211,307,353,359,389,397,401],[7,373,409,421,439]),(1418668328,[223,263,331,347,367,379,397,401],[7,373,419,421,449]),(1418668923,[223,241,271,349,359,383,397,401],[7,373,409,421,433]),(1418674721,[61,163,307,347,359,389,397,401],[7,373,409,419,433]),(1418679338,[149,347,359,367,389],[431,439]),(1418684224,[151,241,257,359,383,389,397,401],[7,373,409,431,439]),(1418709095,[191,263,347,353,397,401],[373,409,443]),(1418713633,[163,283,293,353,367,383,401],[7,409,421,433]),(1418716110,[103,211,347,359,383,397,401],[7,421,431,443]),(1418724497,[241,281,317,331,347,359,389,397],[7,373,409,419,421]),(1418740177,[43,233,313,347,359,367,389,401],[7,373,409,419,421]),(1418744489,[127,257,269,359,367,383,389,401],[7,373,409,421,433]),(1418749265,[181,283,317,337,379,383,389,397],[7,373,409,421,449]),(1418757467,[23,307,359,383,389,397,401],[373,409,433,439]),(1418762277,[17,313,337,353,367,383,389,401],[7,373,409,431,457]),(1418765030,[137,167,331,349,367,389,397,401],[7,373,419,421,439]),(1418776891,[197,281,347,367,389,397],[7,431,479]),(1418778393,[197,311,331,347,367,383,389,397],[7,373,421,431,443]),(1418790134,[199,281,311,337,349,379,389,401],[7,373,409,419,433]),(1418790695,[53,137,313,353,383,389,397,401],[7,373,409,433,439]),(1418797274,[11,281,337,349,359,383,389,397,401],[7,373,409,419,421,433]),(1418808194,[179,197,229,359,367,389,397,401],[7,373,409,419,431]),(1418815300,[37,127,353,359,379,383,401],[7,409,419,449]),(1418816167,[269,293,313,317,347,397,401],[7,409,421,439]),(1418822712,[43,349,353,359,367,383,389,397],[7,373,409,443,467]),(1418834146,[109,257,331,349,353,379,389,401],[7,373,409,419,439]),(1418835027,[41,139,269,337,383,389,397,401],[7,373,409,419,431]),(1418836466,[193,283,293,317,389,397,401],[7,409,421,443]),(1418838260,[241,257,353,359,367,383,389,397],[7,373,409,421,467]),(1418840732,[127,173,307,311,379,389,397,401],[7,373,409,419,431]),(1418844329,[109,233,317,331,349,389,397,401],[7,373,409,419,431]),(1418863478,[101,271,281,353,379,397,401],[7,409,431,433]),(1418868765,[127,223,337,353,359,379,401],[7,409,419,431]),(1418890406,[211,263,277,347,349,383,397,401],[7,373,409,421,431]),(1418900701,[127,157,331,347,359,383,389,401],[7,373,409,419,433]),(1418912761,[199,257,269,367,379,389,397],[7,419,421,431]),(1418917181,[37,193,281,349,367,389,397,401],[7,373,409,421,431]),(1418920938,[271,317,337,359,379,383,389,397],[7,409,419,431,449]),(1418927092,[263,293,331,359,367,383,401],[7,409,421,463]),(1418939723,[167,263,283,317,349,389,397,401],[7,373,409,419,421]),(1418949437,[191,317,337,359,367,379,383,389],[7,373,419,431,443]),(1418962231,[61,97,337,349,367,383,397,401],[7,373,409,421,443]),(1418962265,[17,271,307,367,383,389,397],[7,419,421,443]),(1418962690,[151,223,281,367,389,397,401],[7,409,421,449]),(1418967491,[167,269,359,379,383,397],[373,419,443]),(1418972635,[193,197,313,337,349,383,389,401],[7,373,409,419,421]),(1418982641,[151,271,281,337,359,367,397,401],[7,373,409,419,421]),(1418985107,[31,131,337,349,379,383,389,397],[7,373,409,431,433]),(1418986021,[83,179,181,359,367,389,397,401],[7,373,409,419,421]),(1418998639,[61,293,331,347,367,383,397,401],[7,373,409,419,461]),(1418998866,[17,349,353,359,389,397],[373,419,457]),(1419009927,[151,263,277,359,367,383,389,401],[7,373,409,419,439]),(1419016959,[17,307,317,337,349,383,389],[7,409,419,421]),(1419019249,[137,251,349,353,367,379,397],[7,419,421,433]),(1419038578,[167,233,337,347,383,389,397,401],[7,373,419,431,449]),(1419040605,[139,191,317,353,367,379,397,401],[7,373,409,421,439]),(1419045218,[11,83,257,353,379,389,397,401],[7,373,409,421,431]),(1419046289,[83,311,349,359,367,383,401],[7,373,409,491]),(1419055636,[107,233,317,349,379,383,389,397],[7,373,409,431,433]),(1419055697,[19,211,331,349,359,383,397,401],[7,373,419,421,433]),(1419059505,[59,173,367,383,389,397,401],[373,409,421,431]),(1419061239,[181,239,263,349,359,389,397,401],[7,373,409,421,431]),(1419082013,[23,181,313,359,367,379,383,389],[7,373,409,419,421]),(1419095335,[193,211,331,337,379,383,389,397],[7,373,409,421,443]),(1419109417,[179,277,307,331,367,383,397,401],[7,373,409,421,443]),(1419109597,[163,277,331,349,383,397,401],[7,409,419,463]),(1419120540,[67,269,277,353,367,379,389,401],[7,373,409,419,433]),(1419127357,[251,271,317,349,367,383,397],[7,409,421,443]),(1419128995,[229,239,283,349,359,383,389,401],[7,373,409,421,431]),(1419133329,[43,293,317,353,367,383,397,401],[7,373,419,433,439]),(1419137205,[83,263,349,353,359,367,397],[7,409,421,431]),(1419140079,[11,229,317,349,359,383,389,397],[7,373,409,419,431]),(1419151571,[113,149,347,367,383,389,397,401],[7,373,431,433,443]),(1419155844,[19,173,331,359,367,383,397,401],[7,373,409,431,439]),(1419171518,[283,311,317,331,359,379,389,401],[7,373,409,439,443]),(1419171800,[67,197,263,359,367,379,389,401],[7,373,409,419,421]),(1419173569,[83,269,311,347,379,383,389],[7,409,419,431]),(1419197740,[241,281,317,331,349,379,383,397],[7,373,409,419,431]),(1419222824,[227,311,347,353,367,383,397,401],[7,373,421,439,457]),(1419223752,[131,223,311,337,367,389,397,401],[7,373,409,421,439]),(1419228315,[41,281,311,317,349,389,397,401],[7,373,409,421,431]),(1419228727,[131,151,331,349,359,389,397,401],[7,373,409,431,433]),(1419231215,[71,181,347,359,367,383,389],[7,409,421,431]),(1419239014,[131,307,311,331,337,379,397,401],[7,373,409,421,433]),(1419311761,[11,137,293,347,367,397,401],[7,409,419,421]),(1419312839,[157,229,347,349,359,383,389,401],[7,373,419,421,439]),(1419313764,[41,257,307,311,379,383,389,401],[7,373,409,419,431]),(1419326178,[47,311,353,359,379,401],[7,431,479]),(1419327980,[83,211,269,359,379,389,397,401],[7,373,409,421,443]),(1419328020,[53,109,359,367,379,383,389,397,401],[7,373,409,419,431,439]),(1419328995,[107,211,349,353,367,379,389],[7,409,419,431]),(1419333365,[101,269,347,353,367,389,401],[7,373,431,467]),(1419333742,[199,311,317,331,359,389,397],[7,409,421,439]),(1419340566,[197,307,331,349,367,383,389,397],[7,373,421,431,443]),(1419343847,[233,269,283,347,379,383,389],[7,409,419,431]),(1419355843,[151,257,347,353,367,379,383,389],[7,373,409,421,443]),(1419361782,[179,277,311,353,367,379,383,397],[7,373,419,421,431]),(1419366236,[181,283,347,349,353,389,401],[7,409,433,439]),(1419370299,[211,257,331,347,359,367,379,401],[7,373,409,421,431]),(1419372441,[37,157,317,337,379,383,389,397],[7,373,409,419,431]),(1419381716,[61,113,331,337,367,383,389,401],[7,373,409,419,431]),(1419389978,[47,127,349,359,367,379,397,401],[7,373,409,431,443]),(1419390308,[17,59,277,367,379,397,401],[7,409,421,433]),(1419402684,[157,337,349,359,379,389],[7,421,487]),(1419422054,[233,311,331,349,383,397],[373,419,431]),(1419429452,[13,163,293,367,379,389,397,401],[7,373,409,433,439]),(1419433403,[41,271,307,317,367,389,397,401],[7,373,409,419,439]),(1419448248,[37,53,311,347,359,389,397,401],[7,373,409,421,431]),(1419449910,[179,197,317,331,379,383,397,401],[7,373,409,419,443]),(1419450141,[127,257,283,347,359,379,397,401],[7,373,409,419,431]),(1419458104,[151,317,349,383,389,397],[409,421,431]),(1419459049,[151,257,331,347,349,379,397,401],[7,373,419,421,433]),(1419508638,[61,271,359,367,383,397,401],[7,419,439,457]),(1419511875,[131,277,337,379,383,397],[373,421,431]),(1419519757,[131,179,223,349,367,389,397,401],[7,373,409,419,421]),(1419520018,[263,277,331,347,353,359,383,401],[7,373,409,421,439]),(1419521293,[179,271,283,359,383,389,397],[7,409,421,443]),(1419526885,[137,139,263,347,367,383,397,401],[7,373,409,419,421]),(1419543301,[167,277,313,367,383,389,397,401],[7,409,419,421,443]),(1419548283,[193,229,281,317,379,383,389,397],[7,373,409,419,421]),(1419549779,[127,197,331,379,383,389,397,401],[7,409,419,421,443]),(1419552998,[127,269,353,359,379,383,397],[7,419,431,443]),(1419583462,[211,269,311,337,359,379,383,401],[7,373,409,419,433]),(1419596015,[193,271,281,359,367,383,389,401],[7,373,409,421,443]),(1419617785,[223,313,317,331,347,367,379,389],[7,373,409,419,421]),(1419626115,[29,277,311,317,379,389,397,401],[7,373,409,419,449]),(1419648096,[43,229,283,367,379,383,397,401],[7,373,409,421,449]),(1419649099,[179,263,359,379,383,397,401],[7,421,439,463]),(1419650295,[211,251,331,349,367,389,397],[7,409,421,443]),(1419660734,[157,233,317,349,353,397,401],[7,409,419,433]),(1419662070,[127,283,331,347,359,379,397,401],[7,373,409,431,443]),(1419662359,[59,73,313,359,367,383,389,401],[7,373,409,421,433]),(1419663186,[241,281,331,347,367,383,389],[7,409,421,443]),(1419663594,[89,307,337,353,379,383,389],[7,373,439,461]),(1419679155,[107,311,337,359,379,389,397,401],[7,409,419,433,443]),(1419682741,[19,283,317,349,367,379,383,401],[7,373,419,421,433]),(1419684612,[269,311,349,353,367,379,383,397],[7,373,419,443,449]),(1419685507,[113,163,317,353,367,383,397,401],[7,373,419,421,431]),(1419690528,[191,257,317,347,353,367,397,401],[7,373,409,421,433]),(1419693384,[251,263,271,347,367,389,397,401],[7,373,409,433,439]),(1419694652,[239,241,263,359,383,389,397],[7,409,421,439]),(1419698953,[67,283,311,347,353,367,397,401],[7,373,409,421,433]),(1419700320,[53,199,347,349,359,383,397,401],[7,373,409,431,439]),(1419709667,[227,271,307,313,367,379,389,401],[7,373,409,419,433]),(1419725344,[53,223,317,359,367,383,397,401],[7,373,409,419,449]),(1419729642,[113,293,307,331,353,397,401],[7,409,421,431]),(1419734490,[83,89,347,359,379,389,397,401],[7,373,409,421,463]),(1419752527,[163,173,337,347,379,383,389],[7,409,419,431]),(1419771316,[227,293,313,317,353,379,389,401],[7,373,409,421,433]),(1419779567,[197,199,349,353,367,383,389,397],[7,373,419,421,443]),(1419790839,[229,281,331,347,367,383,389],[7,409,419,443]),(1419816521,[97,277,331,337,379,397,401],[7,373,443,457]),(1419822510,[89,283,331,359,367,389,397,401],[7,373,409,433,457]),(1419822543,[191,241,313,349,359,383,389,401],[7,373,409,419,439]),(1419831537,[59,139,331,349,367,383,389,397],[7,373,409,421,433]),(1419832733,[79,293,353,367,383,389,397,401],[7,373,421,439,467]),(1419837194,[269,307,359,389,401],[433,457]),(1419865832,[251,257,337,367,379,383,389,397,401],[7,373,409,421,439,443]),(1419869150,[269,293,347,353,367,401],[373,421,433]),(1419880078,[197,281,307,349,367,379,389,397],[7,373,409,421,443]),(1419880299,[139,233,307,337,379,383,389,401],[7,373,409,419,439]),(1419899764,[101,281,331,353,359,379,389],[7,409,419,431]),(1419914700,[29,331,349,353,359,389,397,401],[7,373,421,433,463]),(1419915013,[23,53,359,367,379,383,389,397,401],[7,373,409,419,431,439]),(1419918719,[103,281,349,359,389,401],[373,409,443]),(1419921762,[17,157,331,347,367,389,401],[7,409,419,431]),(1419929038,[17,251,367,379,389,397,401],[7,409,421,487]),(1419933111,[131,257,313,347,383,389,397],[7,409,419,443]),(1419937504,[173,283,331,347,359,383,389,397],[7,373,409,431,439]),(1419942519,[131,239,337,353,359,367,379,389],[7,373,409,419,421]),(1419950213,[67,347,349,367,397],[431,439]),(1419951709,[269,307,347,359,367,379,383,397,401],[7,373,409,419,421,463]),(1419981493,[41,227,307,353,367,383,397,401],[7,373,419,421,433]),(1419984009,[139,223,307,359,367,389,397,401],[7,373,409,421,449]),(1419989824,[173,241,269,331,379,389,401],[7,409,419,421]),(1420005101,[11,269,313,331,353,383,397,401],[7,373,409,421,433]),(1420015619,[223,317,347,353,367,401],[373,421,433]),(1420024953,[47,59,337,359,379,383,389],[7,409,421,431]),(1420035961,[311,313,317,353,389,397],[373,433,439]),(1420037865,[17,103,307,367,383,389,401],[7,419,421,431]),(1420039470,[83,223,331,349,367,389,397,401],[7,373,421,431,433]),(1420045300,[109,179,331,337,379,389,397,401],[7,373,409,433,439]),(1420045691,[13,23,257,359,389,397,401],[7,409,421,431]),(1420051459,[71,197,257,367,379,383,389,397],[7,373,409,421,431]),(1420063423,[211,241,263,349,389,397,401],[7,409,421,443]),(1420065032,[19,257,263,349,367,389,401],[7,409,419,421]),(1420067646,[109,151,257,317,383,389,397,401],[7,373,409,419,421]),(1420073627,[131,151,263,337,367,389,397,401],[7,373,409,419,421]),(1420074446,[223,311,331,337,379,389,401],[7,373,409,491]),(1420077758,[53,233,277,331,383,389,397,401],[7,373,409,419,439]),(1420078785,[19,311,317,337,379,383,389],[7,419,421,431]),(1420083963,[83,281,347,349,367,379,389,401],[7,373,409,431,449]),(1420092204,[37,229,313,331,359,389,397,401],[7,373,409,421,433]),(1420094284,[157,263,307,337,367,379,383,401],[7,373,409,419,431]),(1420103917,[223,307,313,349,359,383,389,397],[7,373,409,433,443]),(1420114315,[151,311,313,331,367,383,389,397,401],[7,373,409,419,421,431]),(1420125830,[307,317,337,353,389],[431,433]),(1420146230,[23,227,263,349,359,379,397,401],[7,373,409,419,421]),(1420150314,[191,313,337,347,359,367,397,401],[7,373,409,433,449]),(1420164522,[199,311,317,331,359,367,389,401],[7,373,409,421,439]),(1420175113,[331,349,367,379,383,389,397],[373,419,421,479]),(1420194874,[13,107,317,359,379,383,389,397],[7,373,419,421,431]),(1420196516,[181,283,311,359,367,397,401],[7,373,439,461]),(1420201378,[101,233,241,359,379,383,389,401],[7,373,409,419,433]),(1420204394,[293,307,353,367,379],[421,443]),(1420210915,[241,281,311,337,379,389,397,401],[7,373,409,431,457]),(1420215686,[113,313,349,359,367,379,397,401],[7,373,409,433,467]),(1420220860,[19,137,283,331,383,389,397,401],[7,373,409,421,431]),(1420237792,[251,307,313,347,359,397,401],[7,409,439,443]),(1420249216,[233,283,331,349,353,389,397,401],[7,373,409,421,463]),(1420275362,[71,331,337,347,367,379,389,397],[7,373,419,431,449]),(1420298176,[131,331,337,349,353,379,389,397],[7,373,409,419,461]),(1420298774,[29,127,347,349,353,379,389,401],[7,373,409,421,433]),(1420301764,[157,269,313,349,353,389,401],[7,409,419,433]),(1420342845,[37,211,269,353,383,389,397,401],[7,373,409,421,443]),(1420352553,[97,257,337,353,359,383,389],[7,409,419,431]),(1420357285,[37,223,313,349,367,383,397,401],[7,373,409,419,443]),(1420359597,[131,229,313,349,367,383,389,401],[7,373,409,419,439]),(1420363592,[73,241,281,353,379,389,397,401],[7,373,409,419,449]),(1420373677,[29,211,347,353,367,383,397,401],[7,373,409,419,457]),(1420376846,[61,263,337,349,367,383,389,401],[7,373,409,431,443]),(1420382377,[13,83,113,349,383,389,397,401],[7,373,409,419,421]),(1420387913,[101,167,293,353,367,379,397,401],[7,373,409,419,431]),(1420392604,[257,281,313,317,359,379,383,397],[7,373,409,419,433]),(1420406510,[193,241,331,347,359,379,383,401],[7,373,409,419,439]),(1420410444,[307,331,337,347,353,383,397],[7,419,433,457]),(1420410546,[59,179,349,359,367,379,401],[7,409,421,439]),(1420411458,[179,229,281,313,379,389,397,401],[7,373,409,421,431]),(1420414439,[109,151,317,353,367,397,401],[7,409,421,433]),(1420442256,[53,199,347,359,367,383,397,401],[7,373,419,433,439]),(1420449588,[113,157,311,331,383,389,397,401],[7,373,409,419,443]),(1420451883,[113,293,331,347,349,379,389,397],[7,373,409,419,443]),(1420474935,[59,241,317,349,367,379,383,401],[7,373,409,421,433]),(1420501275,[43,293,331,359,379,383,389],[7,419,431,433]),(1420504522,[29,43,347,367,379,383,389,401],[7,373,409,439,443]),(1420527959,[127,311,337,359,379,383,389,397],[7,409,419,431,433]),(1420532164,[227,283,331,347,353,367,401],[7,409,421,433]),(1420533320,[37,83,353,359,367,379,389],[7,409,419,431]),(1420575344,[211,347,353,367,383,397,401],[373,419,431,439]),(1420576194,[239,293,307,347,353,389,397],[7,419,421,431]),(1420587261,[241,293,331,347,349,359,389,397],[7,373,409,421,439]),(1420587907,[181,263,281,353,359,367,389,397],[7,373,409,419,421]),(1420604503,[167,281,307,337,379,383,389],[7,409,419,431]),(1420617287,[11,277,281,349,359,383,389,401],[7,373,409,419,433]),(1420620853,[211,277,337,359,379,383,397],[7,419,431,443]),(1420636670,[131,263,281,367,379,383,389,401],[7,373,419,431,433]),(1420685317,[43,59,271,367,379,389,397,401],[7,373,409,421,443]),(1420692825,[191,283,317,337,349,367,397,401],[7,373,409,421,433]),(1420699682,[227,229,337,347,359,379,383,397],[7,373,409,421,439]),(1420702736,[41,109,347,359,367,389,401],[7,409,431,433]),(1420705762,[47,61,271,367,379,383,397,401],[7,373,409,421,439]),(1420753447,[97,151,263,367,379,389,397,401],[7,373,409,421,443]),(1420775468,[11,59,101,349,383,389,397,401],[7,373,409,419,421]),(1420801767,[17,179,353,367,383,397,401],[7,373,419,487]),(1420813106,[101,257,313,349,359,383,389,401],[7,373,409,419,439]),(1420822021,[17,41,251,359,367,379,397,401],[7,373,409,419,421]),(1420829369,[163,281,313,353,367,389,397,401],[7,373,409,419,461]),(1420832197,[227,271,317,337,347,367,397,401],[7,373,409,421,433]),(1420846127,[257,269,317,331,359,379,397],[7,409,419,431]),(1420848714,[59,227,307,331,337,389,397,401],[7,373,409,419,421]),(1420870515,[157,229,277,331,383,389,397,401],[7,373,409,421,439]),(1420874453,[233,313,317,331,347,397,401],[7,419,421,439]),(1420875139,[101,277,293,349,353,397,401],[7,409,419,433]),(1420908670,[173,239,277,317,379,383,389,397],[7,373,409,419,421]),(1420920104,[241,281,311,337,349,389,397,401],[7,373,419,431,433]),(1420931664,[251,307,311,337,349,383,389],[7,409,421,431]),(1420948212,[241,257,269,331,383,397,401],[7,419,421,431]),(1420956484,[61,191,313,359,367,397,401],[7,409,419,439]),(1420959493,[103,283,293,317,367,383,397,401],[7,373,409,421,433]),(1420966610,[167,311,317,337,353,379,383,389],[7,373,409,421,431]),(1420988580,[269,283,347,367,397,401],[409,421,433]),(1420991344,[31,173,359,383,397,401],[373,421,443]),(1421008987,[191,199,257,353,379,383,389,401],[7,373,409,421,431]),(1421036316,[97,269,311,359,367,389,397],[7,419,421,431]),(1421040372,[29,281,307,347,359,389,397,401],[7,373,409,421,449]),(1421050341,[151,227,317,331,359,389,401],[7,409,419,421]),(1421085899,[241,251,311,349,359,379,389,397],[7,373,419,421,431]),(1421105649,[71,229,307,331,379,383,397,401],[7,373,419,421,431]),(1421108084,[223,271,313,349,353,383,397,401],[7,373,409,433,439]),(1421120573,[227,233,251,367,383,389,397,401],[7,373,421,431,439]),(1421138105,[179,307,317,337,347,349,389,397],[7,373,409,419,421]),(1421151705,[59,83,137,359,389,397,401],[7,409,419,421]),(1421165635,[19,311,313,347,349,383,397,401],[7,373,419,421,443]),(1421165986,[137,167,331,353,383,397,401],[7,419,431,433]),(1421172530,[157,163,331,337,347,383,389,397],[7,373,409,419,421]),(1421173370,[19,127,359,383,397,401],[373,419,443]),(1421179953,[163,199,347,353,367,379,401],[7,409,421,439]),(1421182965,[269,331,347,349,353,379,383,389],[7,373,419,421,461]),(1421184369,[41,271,331,359,383,389,397,401],[7,409,419,421,443]),(1421204355,[13,229,257,349,383,389,397,401],[7,373,409,419,443]),(1421213711,[17,37,281,353,367,397,401],[7,409,419,421]),(1421220284,[61,331,359,379,383,389],[373,409,463]),(1421224959,[163,313,337,367,383,397],[373,419,439]),(1421259770,[11,127,197,359,383,397,401],[7,409,419,421]),(1421266581,[59,283,331,353,359,389,397,401],[7,373,421,431,443]),(1421271811,[83,307,313,331,367,379,397,401],[7,373,409,433,439]),(1421290249,[11,103,223,367,389,397,401],[7,409,419,433]),(1421324391,[151,167,347,349,353,389,397,401],[7,373,409,421,449]),(1421359819,[41,151,179,353,379,383,397,401],[7,373,409,419,421]),(1421384595,[113,263,277,347,379,383,389,401],[7,373,409,421,439]),(1421396658,[19,23,337,349,367,379,389,397],[7,373,409,421,433]),(1421411285,[47,283,331,353,367,397,401],[7,373,439,463]),(1421422947,[17,157,347,349,359,389,397],[7,409,419,433]),(1421455223,[23,293,313,337,353,367,397,401],[7,373,409,421,433]),(1421465576,[181,239,317,349,379,397,401],[7,409,433,439]),(1421474702,[13,271,337,353,367,389,397],[7,419,421,439]),(1421501157,[103,127,283,337,359,389,397,401],[7,373,409,419,421]),(1421510582,[79,179,317,353,359,383,389,401],[7,373,409,421,431]),(1421520527,[103,211,229,349,359,389,397,401],[7,373,409,419,421]),(1421540451,[37,229,347,349,359,367,383,401],[7,373,409,421,433]),(1421562630,[11,13,347,349,367,383,401],[7,409,421,433]),(1421574315,[257,277,311,353,359,367,379],[7,409,419,421]),(1421586549,[281,293,331,349,367,383,389,397],[7,373,419,421,463]),(1421591030,[73,271,283,349,359,383,389,401],[7,373,409,421,431]),(1421621109,[179,233,331,337,347,383,397,401],[7,373,409,419,439]),(1421636613,[97,163,349,379,389,397,401],[373,409,419,421]),(1421645691,[97,257,331,337,367,397,401],[7,409,421,443]),(1421656010,[227,271,293,347,349,367,397,401],[7,373,409,419,433]),(1421735859,[83,193,313,367,379,383,389,397],[7,373,409,419,449]),(1421738291,[67,179,271,367,383,397,401],[7,409,421,439]),(1421787144,[257,331,349,367,397],[409,463]),(1421805939,[251,283,337,379,389,397,401],[373,409,421,443]),(1421828618,[193,223,359,379,389,397,401],[7,373,409,509]),(1421845839,[41,179,283,349,367,379,389,401],[7,373,409,419,421]),(1421851585,[11,241,349,367,383,389,397,401],[7,373,421,431,463]),(1421861830,[11,53,317,353,379,389,397,401],[7,373,409,433,439]),(1421920044,[167,271,311,331,359,379,389,401],[7,373,409,419,433]),(1421924617,[67,193,317,367,383,397,401],[7,409,433,443]),(1421954605,[53,193,317,347,359,383,389,401],[7,373,409,419,431]),(1421968477,[149,269,293,349,353,397,401],[7,409,419,433]),(1421968828,[103,127,353,383,397,401],[373,421,439]),(1421987602,[163,197,307,353,367,379,397,401],[7,373,409,421,439]),(1421997065,[181,223,277,367,379,383,389,397],[7,373,409,421,443]),(1422015441,[31,257,263,307,367,389,397,401],[7,373,409,419,421]),(1422048751,[17,241,331,347,349,379,383,389],[7,373,409,419,421]),(1422053137,[31,79,347,349,359,389,397,401],[7,373,409,421,449]),(1422088480,[211,251,313,331,379,383,389,397],[7,373,409,421,443]),(1422098628,[223,283,311,317,353,367,389,397],[7,373,409,419,421]),(1422112365,[179,223,347,349,359,367,379,401],[7,373,409,421,433]),(1422141038,[41,313,317,349,367,379,397,401],[7,373,419,433,443]),(1422165392,[211,257,277,367,379,383,389,397],[7,373,419,421,443]),(1422170471,[331,349,353,359,389,397,401],[409,421,431,443]),(1422176840,[31,103,307,337,383,397,401],[7,409,419,433]),(1422254530,[103,227,293,353,367,389,397,401],[7,373,409,421,443]),(1422264815,[17,103,331,337,349,389,397,401],[7,373,409,419,433]),(1422266640,[229,283,349,359,367,383,389],[7,373,443,461]),(1422271342,[107,311,317,359,367,389,397,401],[7,373,409,431,463]),(1422280455,[179,271,283,367,383,397,401],[7,421,431,439]),(1422297693,[13,211,317,367,383,389,397,401],[7,373,419,421,457]),(1422298066,[149,223,313,331,367,379,383,397],[7,373,409,419,421]),(1422319368,[89,263,313,353,359,367,397,401],[7,373,409,419,439]),(1422321210,[29,307,311,331,367,379,383,389],[7,373,409,419,433]),(1422339251,[83,139,229,347,383,389,397,401],[7,373,409,419,431]),(1422339904,[157,313,337,349,359,383,389,401],[7,373,409,421,463]),(1422368378,[151,181,241,367,379,383,389,401],[7,373,409,421,433]),(1422405666,[41,277,331,347,359,379,383,397],[7,373,409,421,439]),(1422416965,[127,163,223,331,379,389,397,401],[7,373,409,419,421]),(1422440407,[13,53,97,367,383,389,397,401],[7,373,409,421,431]),(1422440771,[211,277,311,359,379,389,401],[7,409,431,449]),(1422459543,[83,283,307,331,359,379,389,401],[7,373,409,421,431]),(1422463425,[31,311,317,359,389,397,401],[373,409,419,421]),(1422495267,[53,97,337,349,353,379,389,401],[7,373,409,419,431]),(1422514007,[211,263,349,359,379,383,389,397,401],[7,373,419,421,433,439]),(1422517394,[109,233,349,353,367,389,401],[7,409,433,439]),(1422518053,[19,197,199,349,367,389,397,401],[7,373,409,419,421]),(1422551543,[23,269,331,347,349,389,397,401],[7,373,419,421,443]),(1422569325,[239,269,311,331,347,379,389,397],[7,373,409,419,431]),(1422601421,[191,227,331,337,349,389,397,401],[7,373,409,421,443]),(1422602135,[89,157,353,359,367,379,401],[7,419,421,433]),(1422625990,[59,127,313,349,353,379,389,401],[7,373,409,419,421]),(1422633374,[41,73,281,349,379,383,397,401],[7,373,409,421,433]),(1422702639,[43,167,269,337,379,397,401],[7,409,419,421]),(1422718160,[23,211,337,353,359,383,389,401],[7,373,409,421,443]),(1422726160,[19,109,233,359,379,389,397,401],[7,373,409,421,433]),(1422730523,[19,83,277,347,379,383,397,401],[7,373,409,421,431]),(1422745200,[43,61,331,347,349,379,397,401],[7,373,409,419,431]),(1422767652,[19,307,313,317,349,389,397,401],[7,373,409,431,433]),(1422797152,[13,19,293,331,359,389,397,401],[7,373,409,419,421]),(1422818760,[269,271,307,359,379,383,397],[7,419,433,439]),(1422829357,[59,257,271,313,359,389,397,401],[7,373,409,419,421]),(1422834032,[17,241,331,349,379,383,389,397],[7,373,419,421,443]),(1422849213,[227,257,337,349,367,389,397,401],[7,373,409,443,449]),(1422871211,[251,311,317,331,379,383,389,397],[7,373,419,431,449]),(1422874628,[233,269,307,337,359,383,397,401],[7,373,409,419,449]),(1422877909,[167,269,317,353,359,379,383,389],[7,373,409,419,433]),(1422888738,[11,229,307,359,367,383,389,401],[7,373,409,419,443]),(1422891492,[59,109,337,349,367,383,389,397],[7,373,409,419,439]),(1422894913,[13,53,277,349,359,383,397,401],[7,373,409,419,421]),(1422915700,[13,29,269,359,379,389,397,401],[7,373,419,421,431]),(1422961923,[31,293,337,359,367,383,389,401],[7,373,419,431,449]),(1422992765,[97,229,239,331,383,389,397,401],[7,373,409,421,431]),(1423008543,[113,347,353,359,367,379,389,397,401],[7,373,409,421,431,463]),(1423010231,[269,307,353,367,379,389,401],[7,421,449,461]),(1423010543,[73,281,313,317,379,383,389,397],[7,373,409,421,439]),(1423034620,[281,307,313,317,367,379,389],[7,409,421,439]),(1423069397,[79,271,317,347,367,389,397,401],[7,373,419,431,439]),(1423076792,[29,199,251,359,379,383,401],[7,409,419,421]),(1423093979,[131,251,347,359,379,383,389,397],[7,373,419,431,449]),(1423140535,[181,283,311,331,359,379,389,397],[7,373,409,421,433]),(1423162132,[157,193,223,359,367,383,389,401],[7,373,409,419,421]),(1423204479,[127,241,359,367,383,401],[373,409,443]),(1423230948,[223,227,307,313,359,383,389,397],[7,373,409,419,421]),(1423276967,[43,223,331,359,367,397,401],[7,409,421,449]),(1423381256,[11,61,293,353,379,383,397,401],[7,373,409,421,439]),(1423402563,[23,307,313,347,367,379,389,397],[7,373,409,433,439]),(1423428889,[59,181,331,359,367,389,401],[7,419,421,431]),(1423429967,[107,227,331,347,359,383,389,397],[7,373,409,419,439]),(1423465558,[179,241,281,353,367,383,397,401],[7,373,409,419,443]),(1423493275,[179,257,263,307,367,383,397,401],[7,373,409,419,421]),(1423516586,[43,59,271,349,379,383,397,401],[7,373,409,421,431]),(1423526997,[193,311,347,359,389,397,401],[7,373,457,479]),(1423566987,[211,257,281,347,379,383,397,401],[7,373,419,421,443]),(1423577492,[97,317,331,337,347,349,397,401],[7,373,409,419,439]),(1423648506,[17,311,317,337,367,389,401],[7,409,419,449]),(1423670058,[137,271,313,349,359,383,389,401],[7,373,409,421,443]),(1423709985,[11,191,271,359,367,383,397,401],[7,373,409,421,433]),(1423757564,[211,269,307,349,353,397,401],[7,419,421,433]),(1423760470,[19,223,347,367,383,389,397,401],[7,409,419,431,439]),(1423761909,[109,197,337,359,383,389,397,401],[7,373,409,443,449]),(1423776257,[239,293,313,337,353,389,401],[7,409,431,433]),(1423809356,[251,263,317,349,359,383,401],[7,409,421,443]),(1423810257,[241,269,311,349,359,389,397],[7,419,421,433]),(1423850972,[29,311,331,337,347,389,397],[7,419,421,431]),(1423924837,[43,97,257,347,367,383,397,401],[7,373,409,419,421]),(1423930026,[17,37,283,353,379,383,401],[7,409,419,421]),(1423937111,[59,163,331,359,367,383,389,397],[7,373,409,431,433]),(1423955804,[167,241,347,349,367,383,397,401],[7,373,409,419,463]),(1423961948,[163,211,223,359,367,379,389,401],[7,373,409,419,421]),(1423999495,[17,293,331,347,353,379,383,397],[7,373,409,419,443]),(1424038068,[61,137,349,353,367,383,401],[7,409,421,439]),(1424071269,[227,281,317,331,359,367,379,389],[7,373,409,419,421]),(1424106771,[17,47,347,359,367,383,389,401],[7,373,419,431,433]),(1424121384,[173,233,337,359,367,379,383],[7,409,419,433]),(1424171150,[31,271,277,311,383,389,397],[7,409,419,421]),(1424190853,[13,293,307,337,367,383,397,401],[7,373,419,431,433]),(1424229737,[89,193,269,347,367,389,397,401],[7,373,409,421,431]),(1424252308,[131,271,337,347,349,379,383,389],[7,373,409,419,433]),(1424283027,[73,233,337,349,353,383,397,401],[7,373,409,419,449]),(1424303251,[19,269,349,359,367,383,389,397],[7,373,421,433,443]),(1424351690,[11,223,313,331,367,379,383,397],[7,373,409,419,421]),(1424388874,[283,331,337,347,349,389,397,401],[7,373,431,439,457]),(1424400321,[97,317,347,367,397,401],[409,421,431]),(1424420421,[89,263,269,349,379,383,401],[7,409,419,431]),(1424428116,[19,251,263,331,349,389,397,401],[7,373,409,419,421]),(1424431539,[53,233,313,317,379,389,397,401],[7,373,409,421,443]),(1424448379,[157,229,331,353,359,383,397,401],[7,373,419,421,443]),(1424451599,[73,263,269,347,379,389,397],[7,409,419,431]),(1424454925,[47,293,337,347,353,389,401],[7,409,419,449]),(1424472788,[37,229,307,349,353,383,389,401],[7,373,409,419,431]),(1424487973,[11,317,347,359,367,383,397],[7,409,431,457]),(1424529697,[229,257,311,313,359,383,397,401],[7,373,409,419,439]),(1424539843,[67,229,331,337,383,389,397,401],[7,373,419,431,443]),(1424546187,[127,197,277,349,367,383,397,401],[7,373,409,421,431]),(1424546357,[109,139,317,349,367,383,389,397],[7,373,409,421,431]),(1424651094,[167,229,337,353,359,389,397],[7,419,421,431]),(1424662988,[157,283,347,353,359,383,397,401],[7,373,409,421,467]),(1424678032,[19,197,317,331,383,389,397],[7,409,419,431]),(1424687990,[179,239,307,337,367,379,383,401],[7,373,409,419,431]),(1424705817,[151,163,263,347,383,389,397],[7,409,419,421]),(1424732541,[197,283,313,317,367,389,397],[7,409,419,433]),(1424739613,[223,283,331,347,359,379,397,401],[7,373,421,431,443]),(1424798433,[193,313,353,367,383,401],[373,409,461]),(1424826891,[103,331,347,367,397,401],[373,421,461]),(1424834823,[59,113,313,353,359,383,389,401],[7,373,409,419,431]),(1424866597,[127,163,347,353,389,397,401],[7,421,433,443]),(1424906138,[181,233,313,359,383,389,401],[7,409,431,443]),(1425024935,[89,251,283,347,349,389,397,401],[7,373,409,421,433]),(1425027705,[13,241,317,331,379,383,389,397],[7,373,409,421,439]),(1425073323,[157,223,277,337,379,383,389,401],[7,373,409,419,433]),(1425126098,[23,197,223,349,359,389,397,401],[7,373,409,419,421]),(1425142751,[193,233,313,349,359,379,397,401],[7,373,409,421,443]),(1425145396,[229,241,251,317,359,383,397,401],[7,373,409,419,421]),(1425151639,[131,277,317,337,367,379,389,401],[7,373,409,421,443]),(1425163219,[229,269,313,383,389,397,401],[373,409,421,431]),(1425195774,[197,313,347,359,367,383,401],[7,409,433,461]),(1425295558,[47,283,311,353,359,379,397,401],[7,373,419,431,433]),(1425362469,[53,109,317,353,367,379,383,389],[7,373,409,419,421]),(1425381108,[31,311,317,349,353,379,389,397],[7,373,409,419,449]),(1425416580,[109,179,311,359,367,379,383,401],[7,373,409,421,433]),(1425444773,[79,179,227,359,383,389,397],[7,409,419,421]),(1425449499,[163,211,283,353,367,389,397,401],[7,373,409,431,433]),(1425571756,[229,293,337,349,359,367,389,397],[7,373,409,433,443]),(1425579209,[79,277,281,349,367,389,397,401],[7,373,409,421,449]),(1425600884,[137,233,307,349,359,379,389,397],[7,373,409,419,431]),(1425644863,[71,167,337,349,367,379,389,401],[7,373,419,421,433]),(1425660690,[199,281,311,347,379,383,389],[7,419,421,433]),(1425715185,[151,277,293,331,359,383,397,401],[7,373,409,419,439]),(1425764203,[89,311,317,337,347,379,383,389],[7,373,409,419,431]),(1425768532,[149,251,331,353,379,389,397],[7,421,431,433]),(1425770106,[97,257,263,367,383,389,397,401],[7,373,419,431,443]),(1425773581,[83,167,317,349,359,389,397,401],[7,373,409,419,443]),(1425784393,[47,79,313,317,353,389,397,401],[7,373,409,419,421]),(1425789792,[191,227,269,347,367,379,397,401],[7,373,409,421,433]),(1425824343,[197,199,331,353,367,389,397,401],[7,373,421,433,439]),(1425853487,[227,307,317,353,359,389,397,401],[7,373,409,439,457]),(1425868033,[263,337,347,349,367,383,389,397,401],[7,373,409,431,443,449]),(1425869534,[31,307,337,349,367,379,383],[7,409,431,433]),(1425970089,[37,151,307,353,359,389,397,401],[7,373,409,421,439]),(1425974691,[31,281,311,349,353,379,389,401],[7,373,419,421,431]),(1426023073,[11,283,337,347,397,401],[373,421,431]),(1426098111,[97,331,347,379,383,389,397],[373,409,421,443])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def exceptions : List ℕ := [1417716233,1417730870,1417876485,1417952935,1417973420,1418000592,1418166954,1418269328,1418350371,1418621466,1418799575,1418851221,1419141632,1419672100,1419857723,1420047596,1420156906,1420220956,1420518667,1420681520,1421126705,1421529367,1421693009,1421719149,1422349107,1422743263]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem valid : pts.all (checkPoint geo 71)=true := by decide +kernel
end OMA.FourthBoundary.HighParts7100P

namespace OMA.FourthBoundary.HighParts7100P
open HighCommonProof HighJointProposal HighJoinGeometry71
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def r0 : List Move := eval% ((moves.drop 0).take 24)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def v0 : ℕ := eval% (moveWords row geo.total 1426099129 8388608 r0)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem eq0 : moveWords row geo.total 1426099129 8388608 r0=v0 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def z0 : List ℕ := [8384042,8380975,8373977,8372843,8366787,8360276,8355713,8325725,8325556,8323270,8321237,8318551,8317792,8310098,8304641,8299816,8299477,8293833,8292915,8284109,8282902,8268656,8268431,8268278,8267092,8265937,8262859,8261856,8253379,8247022,8245804,8225040,8217757,8208465,8205303,8205229,8197187,8173337,8173235,8163460,8162338,8155239,8151617,8142135,8137212,8130045,8126645,8116999,8115764,8115034,8107441,8106856,8103490,8092254,8088932,8085481,8084835,8083482,8081231,8076777,8067716,8065631,8061926]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def p0 : ℕ := eval% (listedBits 0 z0)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem peq0 : listedBits 0 z0=p0 := by decide +kernel
end OMA.FourthBoundary.HighParts7100P

namespace OMA.FourthBoundary.HighParts7100P
open HighCommonProof HighJointProposal HighJoinGeometry71
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def r1 : List Move := eval% ((moves.drop 24).take 24)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def v1 : ℕ := eval% (moveWords row geo.total 1426099129 8388608 r1)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem eq1 : moveWords row geo.total 1426099129 8388608 r1=v1 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def z1 : List ℕ := [8045282,8043791,8037439,8032624,8032016,8031557,8029782,7996486,7972476,7971098,7965910,7964091,7963404,7961653,7948308,7933582,7924582,7915651,7913726,7913481,7903965,7894703,7886751,7878774,7874637,7867785,7863417,7861557,7859765,7855788,7853580,7851976,7846637,7844166,7832260,7832011,7823215,7819125,7815708,7814688,7807311,7786491,7777878,7774965,7759795,7755222,7750173,7747289,7735121,7732697,7731405,7730868,7728776,7728732,7728550,7726022,7719658,7718094,7707663,7703038,7701451,7699615,7686304]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def p1 : ℕ := eval% (listedBits 0 z1)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem peq1 : listedBits 0 z1=p1 := by decide +kernel
end OMA.FourthBoundary.HighParts7100P

namespace OMA.FourthBoundary.HighParts7100P
open HighCommonProof HighJointProposal HighJoinGeometry71
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def r2 : List Move := eval% ((moves.drop 48).take 24)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def v2 : ℕ := eval% (moveWords row geo.total 1426099129 8388608 r2)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem eq2 : moveWords row geo.total 1426099129 8388608 r2=v2 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def z2 : List ℕ := [7674431,7656962,7655952,7640982,7639608,7617335,7613374,7612921,7612520,7609947,7605122,7575817,7568997,7565367,7556329,7556271,7547414,7545397,7543524,7533117,7526884,7524753,7524012,7514756,7513686,7512418,7511119,7510354,7504863,7495479,7487669,7482113,7459428,7457960,7449290,7448706,7440955,7430801,7430206,7424408,7419791,7414905,7390034,7385496,7383019,7374632,7358952,7354640,7349864,7341662,7336852,7334099,7322238,7320736,7308995,7308434,7301855,7290935,7283829,7282962,7276417,7264983,7264102]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def p2 : ℕ := eval% (listedBits 0 z2)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem peq2 : listedBits 0 z2=p2 := by decide +kernel
end OMA.FourthBoundary.HighParts7100P

namespace OMA.FourthBoundary.HighParts7100P
open HighCommonProof HighJointProposal HighJoinGeometry71
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def r3 : List Move := eval% ((moves.drop 72).take 24)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def v3 : ℕ := eval% (moveWords row geo.total 1426099129 8388608 r3)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem eq3 : moveWords row geo.total 1426099129 8388608 r3=v3 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def z3 : List ℕ := [7262663,7260869,7258397,7254800,7235651,7230364,7208723,7198428,7186368,7181948,7178191,7172037,7159406,7149692,7136898,7136864,7136439,7131638,7126494,7116488,7114022,7113108,7100490,7100263,7089202,7082170,7079880,7060551,7058524,7053911,7052840,7043493,7043432,7039624,7037890,7017116,7003794,6989712,6989532,6978589,6971772,6970134,6965800,6961924,6959050,6947558,6943285,6927611,6927329,6925560,6901389,6876305,6875377,6870814,6870402,6867914,6860115,6787368,6786290,6785365,6772951,6771149,6771109]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def p3 : ℕ := eval% (listedBits 0 z3)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem peq3 : listedBits 0 z3=p3 := by decide +kernel
end OMA.FourthBoundary.HighParts7100P

namespace OMA.FourthBoundary.HighParts7100P
open HighCommonProof HighJointProposal HighJoinGeometry71
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def r4 : List Move := eval% ((moves.drop 96).take 24)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def v4 : ℕ := eval% (moveWords row geo.total 1426099129 8388608 r4)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem eq4 : moveWords row geo.total 1426099129 8388608 r4=v4 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def z4 : List ℕ := [6770134,6765764,6765387,6758563,6755282,6743286,6737347,6732893,6728830,6726688,6717413,6709151,6708821,6696445,6677075,6669677,6665726,6650881,6649219,6648988,6641025,6640080,6590491,6587254,6579372,6579111,6577836,6572244,6555828,6550846,6549350,6546131,6515667,6503114,6481344,6473014,6451033,6450030,6448834,6438395,6437059,6436770,6435943,6435535,6419974,6416388,6414517,6413622,6408601,6405745,6404477,6400176,6398809,6389462,6373785,6369487,6364639,6346602,6327813,6319562,6308290,6282608,6276619]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def p4 : ℕ := eval% (listedBits 0 z4)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem peq4 : listedBits 0 z4=p4 := by decide +kernel
end OMA.FourthBoundary.HighParts7100P

namespace OMA.FourthBoundary.HighParts7100P
open HighCommonProof HighJointProposal HighJoinGeometry71
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def r5 : List Move := eval% ((moves.drop 120).take 24)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def v5 : ℕ := eval% (moveWords row geo.total 1426099129 8388608 r5)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem eq5 : moveWords row geo.total 1426099129 8388608 r5=v5 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def z5 : List ℕ := [6276586,6267592,6266396,6261935,6233297,6229979,6219051,6218830,6199365,6184429,6184116,6180410,6177367,6170091,6166018,6161625,6156610,6148916,6147420,6117636,6115120,6109305,6094028,6083510,6074176,6063168,6061264,6059659,6053829,6053438,6047670,6035706,6034097,6031483,6025502,6024683,6021371,6020344,6015166,6006925,6004845,5995212,5984814,5973299,5952899,5948815,5934607,5924016,5904255,5902613,5897751,5894735,5888214,5883443,5878269,5861337,5849913,5823767,5800953,5800355,5797365,5756284,5746576]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def p5 : ℕ := eval% (listedBits 0 z5)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem peq5 : listedBits 0 z5=p5 := by decide +kernel
end OMA.FourthBoundary.HighParts7100P

namespace OMA.FourthBoundary.HighParts7100P
open HighCommonProof HighJointProposal HighJoinGeometry71
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def r6 : List Move := eval% ((moves.drop 144).take 24)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def v6 : ℕ := eval% (moveWords row geo.total 1426099129 8388608 r6)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem eq6 : moveWords row geo.total 1426099129 8388608 r6=v6 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def z6 : List ℕ := [5741844,5739532,5735537,5725452,5722283,5716752,5711216,5706525,5692619,5688685,5688583,5687671,5684690,5656873,5649541,5647246,5624194,5597854,5594607,5571170,5566965,5565809,5523785,5522935,5511868,5511222,5494626,5481842,5478276,5462459,5413812,5406304,5399447,5396393,5393367,5345682,5323661,5297362,5286023,5277108,5269760,5266932,5253002,5250415,5228614,5224676,5223990,5190459,5179025,5167465,5150917,5142645,5139636,5132519,5110549,5107785,5090142,5062813,5058757,5048788,5013230,4993480,4991045]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def p6 : ℕ := eval% (listedBits 0 z6)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem peq6 : listedBits 0 z6=p6 := by decide +kernel
end OMA.FourthBoundary.HighParts7100P

namespace OMA.FourthBoundary.HighParts7100P
open HighCommonProof HighJointProposal HighJoinGeometry71
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def r7 : List Move := eval% ((moves.drop 168).take 24)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def v7 : ℕ := eval% (moveWords row geo.total 1426099129 8388608 r7)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem eq7 : moveWords row geo.total 1426099129 8388608 r7=v7 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def z7 : List ℕ := [4978556,4961024,4947424,4933494,4933143,4926599,4925759,4919176,4916164,4914760,4894774,4885418,4878845,4874170,4839359,4832548,4827318,4808880,4774738,4739310,4714534,4702471,4687844,4676182,4643906,4633553,4624427,4597972,4588547,4578602,4558678,4536499,4524814,4512580,4508099,4478020,4462516,4453438,4443119,4363270,4360838,4311985,4293190,4270511,4253290,4247544,4237299,4179085,4174512,4144524,4130652,4130301,4111527,4102064,4083688,4050378,4045992,4010649,4000501,3986764,3958091,3933737,3928658]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def p7 : ℕ := eval% (listedBits 0 z7)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem peq7 : listedBits 0 z7=p7 := by decide +kernel
end OMA.FourthBoundary.HighParts7100P

namespace OMA.FourthBoundary.HighParts7100P
open HighCommonProof HighJointProposal HighJoinGeometry71
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def r8 : List Move := eval% ((moves.drop 192).take 24)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def v8 : ℕ := eval% (moveWords row geo.total 1426099129 8388608 r8)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem eq8 : moveWords row geo.total 1426099129 8388608 r8=v8 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def z8 : List ℕ := [3922289,3844599,3834314,3832489,3827787,3818674,3801436,3801063,3779761,3777919,3759878,3759225,3730751,3693463,3682164,3658722,3658358,3639586,3635704,3603862,3585122,3581735,3581076,3547586,3529804,3497708,3496994,3473139,3465755,3396490,3380969,3372969,3368606,3353929,3331477,3301977,3280369,3269772,3265097,3249916,3227918,3224501,3221220,3210391,3207637,3204216,3183429,3137206,3106364,3090586,3088898,3088586,3064509,3029732,3022337,3005150,2958594,2936997,2894650,2868181,2822162,2717873,2696566]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def p8 : ℕ := eval% (listedBits 0 z8)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem peq8 : listedBits 0 z8=p8 := by decide +kernel
end OMA.FourthBoundary.HighParts7100P

namespace OMA.FourthBoundary.HighParts7100P
open HighCommonProof HighJointProposal HighJoinGeometry71
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def r9 : List Move := eval% ((moves.drop 216).take 24)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def v9 : ℕ := eval% (moveWords row geo.total 1426099129 8388608 r9)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem eq9 : moveWords row geo.total 1426099129 8388608 r9=v9 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def z9 : List ℕ := [2670240,2669162,2633571,2605854,2582543,2572132,2532142,2521637,2450623,2429071,2389144,2341565,2338659,2337220,2322872,2289773,2288872,2248157,2174292,2169103,2162018,2143325,2137181,2099634,2061061,2027860,1992358,1977745,1927979,1908276,1869392,1846821,1816102,1795878,1747439,1710255,1698808,1678708,1671013,1667590,1650750,1647530,1644204,1626341,1611156,1569432,1559286,1552942,1552772,1448035,1436141,1421097,1411139,1393312,1366588,1359516,1300696,1272238,1264306,1232532,1192991,1074194,1071424]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def p9 : ℕ := eval% (listedBits 0 z9)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem peq9 : listedBits 0 z9=p9 := by decide +kernel
end OMA.FourthBoundary.HighParts7100P

namespace OMA.FourthBoundary.HighParts7100P
open HighCommonProof HighJointProposal HighJoinGeometry71
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def r10 : List Move := eval% ((moves.drop 240).take 24)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def v10 : ℕ := eval% (moveWords row geo.total 1426099129 8388608 r10)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem eq10 : moveWords row geo.total 1426099129 8388608 r10=v10 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def z10 : List ℕ := [1025806,973031,956378,953733,947490,935910,903355,803571,736660,718021,682549,654356,649630,527373,519920,498245,454266,438439,383944,334926,330597,329023,325548,314736,309337,274786,245642,231096,229595,129040,124438,76056,1018,8382896,8368259,8222644,8146194,8125709,8098537,7932175,7829801,7748758,7477663,7299554,7247908,6957497,6427029,6241406,6051533,5942223,5878173,5580462,5417609,4972424,4569762,4406120,4379980,3750022,3355866]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def p10 : ℕ := eval% (listedBits 0 z10)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem peq10 : listedBits 0 z10=p10 := by decide +kernel
end OMA.FourthBoundary.HighParts7100P

namespace OMA.FourthBoundary.HighParts7100P
open HighCommonProof HighJointProposal HighJoinGeometry71
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem rParts : moves=r0 ++ r1 ++ r2 ++ r3 ++ r4 ++ r5 ++ r6 ++ r7 ++ r8 ++ r9 ++ r10 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem zParts : offsets 1426099129 (pts.map Prod.fst++exceptions)=z0 ++ z1 ++ z2 ++ z3 ++ z4 ++ z5 ++ z6 ++ z7 ++ z8 ++ z9 ++ z10 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem filled : moveWords row geo.total 1426099129 8388608 moves ||| cut (listedBits 0 (offsets 1426099129 (pts.map Prod.fst++exceptions))) 8388608=mask 8388608 := by
  rw [rParts,zParts]
  simp only [move_append,listed_append,eq0,eq1,eq2,eq3,eq4,eq5,eq6,eq7,eq8,eq9,eq10,peq0,peq1,peq2,peq3,peq4,peq5,peq6,peq7,peq8,peq9,peq10]
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem actual (good : ∀ t i,(row t).testBit i=true → Hits geo.common.toFinset t i) (q : ℕ) (low : 1417710522≤q) (high : q≤1426099129) : QRep 6 q ∨ QRep 71 q := by
  have h:=band geo 71 row good 1426099129 8388608 moves moveValid pts valid exceptions filled q high (by omega)
  rcases h with yes|ex
  · exact Or.inr (forget_avoid yes)
  · apply Or.inl; apply six_exceptions
    have all : exceptions.toFinset ⊆ sixQs.toFinset := by decide +kernel
    exact List.mem_toFinset.mp (all (List.mem_toFinset.mpr ex))
end OMA.FourthBoundary.HighParts7100P

namespace OMA.FourthBoundary.HighParts7101P
open HighCommonProof HighJoinGeometry71
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def pts : List Point := [(1426138231,[197,281,311,331,359,379,389,401],[7,373,409,421,439]),(1426141858,[79,311,313,347,349,383,389,401],[7,373,409,421,449]),(1426172706,[19,31,311,353,359,389,397,401],[7,373,409,421,439]),(1426189594,[97,317,331,347,349,359,383,397],[7,373,409,419,439]),(1426194545,[137,233,331,337,359,383,389,401],[7,373,409,421,439]),(1426215995,[41,67,223,349,383,389,397,401],[7,373,409,421,431]),(1426218114,[103,313,317,347,367,389,397],[7,409,431,443]),(1426288534,[61,283,347,359,367,397,401],[7,421,433,449]),(1426290720,[227,269,331,349,367,383,397,401],[7,373,421,431,449]),(1426309488,[23,241,317,349,367,379,389,401],[7,373,409,419,443]),(1426313212,[191,293,307,311,349,397,401],[7,409,419,431]),(1426333761,[29,277,349,353,359,383,397,401],[7,373,421,431,449]),(1426361634,[67,211,331,353,359,383,389,401],[7,373,409,421,443]),(1426364127,[23,293,317,347,367,383,397],[7,409,419,443]),(1426382278,[271,277,307,317,359,379,389,397],[7,373,419,421,431]),(1426419512,[11,163,337,349,359,379,389,401],[7,373,409,419,439]),(1426461961,[67,283,317,347,353,367,389,397],[7,373,409,419,433]),(1426665186,[73,239,277,337,379,383,389,401],[7,373,409,421,433]),(1426711539,[103,181,331,359,367,389,397,401],[7,373,419,433,439]),(1426753052,[31,151,307,347,367,383,389,401],[7,373,409,421,431]),(1426847675,[131,281,311,359,367,383,389,397,401],[7,373,409,419,421,439]),(1426959150,[179,281,313,347,353,379,389,401],[7,373,409,421,443]),(1427016457,[17,317,337,347,353,359,383,397],[7,373,409,431,433]),(1427304703,[149,283,349,367,383,397],[373,419,439]),(1427459250,[257,283,293,337,349,383,389,401],[7,373,409,421,443]),(1427568135,[281,313,331,349,359,367,383,389,397],[7,373,409,419,431,433]),(1427569076,[83,293,317,353,359,367,397,401],[7,373,409,433,439]),(1427656150,[157,271,281,347,367,389,397,401],[7,373,409,433,439]),(1427675547,[257,313,317,347,359,383,389],[7,419,421,443]),(1427816916,[179,223,313,349,353,379,383,401],[7,373,409,419,431]),(1427919304,[223,251,271,349,367,389,397,401],[7,373,409,433,439]),(1427924376,[131,269,293,349,359,389,397],[7,409,419,431]),(1427940486,[89,229,311,347,367,389,397,401],[7,373,409,433,439]),(1427970919,[83,281,283,349,353,379,389,397],[7,373,409,419,431]),(1428007370,[41,151,317,353,359,383,389,397],[7,373,409,421,431]),(1428042196,[197,223,263,347,379,389,401],[7,409,421,431]),(1428046589,[151,241,281,353,367,383,397,401],[7,373,409,421,443]),(1428055225,[59,277,313,349,367,383,389,397],[7,373,409,431,439]),(1428431531,[61,163,283,337,367,397,401],[7,409,419,421]),(1428507075,[71,113,317,359,379,383,389],[7,409,419,431]),(1428533554,[127,281,331,347,367,383,397,401],[7,409,419,421,431]),(1428545216,[71,227,239,349,383,389,397,401],[7,373,409,421,443]),(1428592561,[179,347,349,383,389,397],[409,431,443]),(1428661609,[211,271,293,331,353,383,397,401],[7,373,409,421,439]),(1428729456,[109,179,347,349,359,383,389,401],[7,373,409,419,449]),(1428767355,[107,271,337,353,359,379,389,397],[7,373,409,431,443]),(1428806948,[211,277,337,359,367,379,389,397],[7,373,419,431,449]),(1428842274,[151,281,313,317,347,383,389,401],[7,373,409,419,431]),(1429001673,[67,263,331,353,379,383,389,401],[7,409,419,421,431]),(1429109684,[103,307,317,353,359,389,397],[7,419,431,433]),(1429138414,[89,239,313,349,367,383,397,401],[7,373,409,433,439]),(1429139428,[229,317,331,347,353,367,397],[7,419,421,439]),(1429204838,[17,107,281,353,367,379,383,401],[7,373,409,419,421]),(1429396695,[31,211,311,349,353,379,389,401],[7,373,409,419,431]),(1429446533,[181,239,293,347,367,379,397,401],[7,373,409,421,443]),(1429476561,[239,281,313,317,367,397,401],[7,409,431,439]),(1429642406,[131,229,293,349,367,383,389,401],[7,373,409,419,439]),(1429677426,[37,59,283,349,359,397,401],[7,409,419,421]),(1429774588,[127,163,313,347,349,379,383,401],[7,373,409,419,421]),(1429874049,[199,293,311,347,353,383,401],[7,419,421,433]),(1429890460,[83,283,313,349,359,367,389,401],[7,373,419,421,431]),(1430040332,[269,277,311,317,337,389,397,401],[7,373,409,419,449]),(1430309034,[241,251,293,347,359,379,383,389],[7,373,409,419,431]),(1430327088,[197,311,331,347,349,353,389,397],[7,373,409,421,443]),(1430901920,[193,271,317,353,367,379,389,397,401],[7,373,409,419,421,439]),(1431311837,[43,271,277,349,359,379,397,401],[7,373,419,421,431]),(1431799128,[163,241,277,331,359,367,397,401],[7,373,409,419,421]),(1431897803,[29,163,311,337,367,379,389,401],[7,373,409,419,431]),(1431911635,[41,239,313,353,367,383,389,401],[7,373,409,431,439]),(1431936359,[97,257,263,283,367,389,397,401],[7,373,409,419,421]),(1432042688,[59,179,241,353,383,389,397,401],[7,373,409,421,443]),(1432163054,[97,271,311,337,359,383,397,401],[7,373,409,419,449]),(1432342455,[43,127,263,347,353,383,397,401],[7,373,409,419,421]),(1432433898,[163,193,337,349,367,379,383,397],[7,373,409,421,443]),(1432506074,[19,223,331,359,367,383,389,401],[7,373,419,431,439]),(1433196773,[167,197,331,347,359,379,383,401],[7,373,409,421,439]),(1433393565,[23,53,331,347,349,383,397,401],[7,373,419,421,431]),(1433473832,[241,293,331,347,349,359,389,397],[7,373,409,431,439]),(1433584537,[83,97,311,349,367,383,397,401],[7,373,409,421,443]),(1433925556,[157,283,307,317,367,389,397],[7,409,421,433]),(1434144958,[37,271,347,349,353,383,389,397,401],[7,373,409,419,421,443])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def exceptions : List ℕ := [1426401544,1427887554,1429393023]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem valid : pts.all (checkPoint geo 71)=true := by decide +kernel
end OMA.FourthBoundary.HighParts7101P

namespace OMA.FourthBoundary.HighParts7101P
open HighCommonProof HighJointProposal HighJoinGeometry71
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def r0 : List Move := eval% ((moves.drop 0).take 48)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def v0 : ℕ := eval% (moveWords row geo.total 1434487737 8388608 r0)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem eq0 : moveWords row geo.total 1434487737 8388608 r0=v0 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def z0 : List ℕ := [8349506,8345879,8315031,8298143,8293192,8271742,8269623,8199203,8197017,8178249,8174525,8153976,8126103,8123610]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def p0 : ℕ := eval% (listedBits 0 z0)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem peq0 : listedBits 0 z0=p0 := by decide +kernel
end OMA.FourthBoundary.HighParts7101P

namespace OMA.FourthBoundary.HighParts7101P
open HighCommonProof HighJointProposal HighJoinGeometry71
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def r1 : List Move := eval% ((moves.drop 48).take 48)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def v1 : ℕ := eval% (moveWords row geo.total 1434487737 8388608 r1)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem eq1 : moveWords row geo.total 1434487737 8388608 r1=v1 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def z1 : List ℕ := [8105459,8068225,8025776,7822551,7776198,7734685,7640062,7528587,7471280,7183034,7028487,6919602,6918661,6831587]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def p1 : ℕ := eval% (listedBits 0 z1)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem peq1 : listedBits 0 z1=p1 := by decide +kernel
end OMA.FourthBoundary.HighParts7101P

namespace OMA.FourthBoundary.HighParts7101P
open HighCommonProof HighJointProposal HighJoinGeometry71
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def r2 : List Move := eval% ((moves.drop 96).take 48)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def v2 : ℕ := eval% (moveWords row geo.total 1434487737 8388608 r2)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem eq2 : moveWords row geo.total 1434487737 8388608 r2=v2 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def z2 : List ℕ := [6812190,6670821,6568433,6563361,6547251,6516818,6480367,6445541,6441148,6432512,6056206,5980662,5954183,5942521]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def p2 : ℕ := eval% (listedBits 0 z2)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem peq2 : listedBits 0 z2=p2 := by decide +kernel
end OMA.FourthBoundary.HighParts7101P

namespace OMA.FourthBoundary.HighParts7101P
open HighCommonProof HighJointProposal HighJoinGeometry71
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def r3 : List Move := eval% ((moves.drop 144).take 48)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def v3 : ℕ := eval% (moveWords row geo.total 1434487737 8388608 r3)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem eq3 : moveWords row geo.total 1434487737 8388608 r3=v3 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def z3 : List ℕ := [5895176,5826128,5758281,5720382,5680789,5645463,5486064,5378053,5349323,5348309,5282899,5091042,5041204,5011176]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def p3 : ℕ := eval% (listedBits 0 z3)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem peq3 : listedBits 0 z3=p3 := by decide +kernel
end OMA.FourthBoundary.HighParts7101P

namespace OMA.FourthBoundary.HighParts7101P
open HighCommonProof HighJointProposal HighJoinGeometry71
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def r4 : List Move := eval% ((moves.drop 192).take 48)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def v4 : ℕ := eval% (moveWords row geo.total 1434487737 8388608 r4)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem eq4 : moveWords row geo.total 1434487737 8388608 r4=v4 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def z4 : List ℕ := [4845331,4810311,4713149,4613688,4597277,4447405,4178703,4160649,3585817,3175900,2688609,2589934,2576102,2551378]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def p4 : ℕ := eval% (listedBits 0 z4)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem peq4 : listedBits 0 z4=p4 := by decide +kernel
end OMA.FourthBoundary.HighParts7101P

namespace OMA.FourthBoundary.HighParts7101P
open HighCommonProof HighJointProposal HighJoinGeometry71
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def r5 : List Move := eval% ((moves.drop 240).take 48)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def v5 : ℕ := eval% (moveWords row geo.total 1434487737 8388608 r5)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem eq5 : moveWords row geo.total 1434487737 8388608 r5=v5 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def z5 : List ℕ := [2445049,2324683,2145282,2053839,1981663,1290964,1094172,1013905,903200,562181,342779,8086193,6600183,5094714]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def p5 : ℕ := eval% (listedBits 0 z5)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem peq5 : listedBits 0 z5=p5 := by decide +kernel
end OMA.FourthBoundary.HighParts7101P

namespace OMA.FourthBoundary.HighParts7101P
open HighCommonProof HighJointProposal HighJoinGeometry71
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem rParts : moves=r0 ++ r1 ++ r2 ++ r3 ++ r4 ++ r5 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem zParts : offsets 1434487737 (pts.map Prod.fst++exceptions)=z0 ++ z1 ++ z2 ++ z3 ++ z4 ++ z5 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem filled : moveWords row geo.total 1434487737 8388608 moves ||| cut (listedBits 0 (offsets 1434487737 (pts.map Prod.fst++exceptions))) 8388608=mask 8388608 := by
  rw [rParts,zParts]
  simp only [move_append,listed_append,eq0,eq1,eq2,eq3,eq4,eq5,peq0,peq1,peq2,peq3,peq4,peq5]
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem actual (good : ∀ t i,(row t).testBit i=true → Hits geo.common.toFinset t i) (q : ℕ) (low : 1426099130≤q) (high : q≤1434487737) : QRep 6 q ∨ QRep 71 q := by
  have h:=band geo 71 row good 1434487737 8388608 moves moveValid pts valid exceptions filled q high (by omega)
  rcases h with yes|ex
  · exact Or.inr (forget_avoid yes)
  · apply Or.inl; apply six_exceptions
    have all : exceptions.toFinset ⊆ sixQs.toFinset := by decide +kernel
    exact List.mem_toFinset.mp (all (List.mem_toFinset.mpr ex))
end OMA.FourthBoundary.HighParts7101P

namespace OMA.FourthBoundary.HighParts7102P
open HighCommonProof HighJoinGeometry71
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def pts : List Point := [(1434763328,[17,97,307,331,359,383,397,401],[7,373,409,419,431]),(1434927747,[241,277,331,359,367,379,383],[7,421,431,433]),(1435102772,[283,293,317,347,353,389,397,401],[7,409,419,431,439]),(1435219892,[193,257,283,337,359,383,389,397],[7,373,409,421,433]),(1436265222,[197,233,269,349,353,379,389,401],[7,373,409,419,431]),(1436332774,[31,211,263,349,367,383,389,401],[7,373,409,421,431]),(1436539296,[167,241,307,331,359,379,389,397],[7,373,409,419,433]),(1436606310,[193,271,307,317,367,397,401],[7,409,421,443]),(1437367496,[11,193,281,353,367,383,397,401],[7,373,409,431,433]),(1437486009,[101,277,307,337,359,367,379,389],[7,373,409,419,421])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def exceptions : List ℕ := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem valid : pts.all (checkPoint geo 71)=true := by decide +kernel
end OMA.FourthBoundary.HighParts7102P

namespace OMA.FourthBoundary.HighParts7102P
open HighCommonProof HighJointProposal HighJoinGeometry71
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def r0 : List Move := eval% ((moves.drop 0).take 48)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def v0 : ℕ := eval% (moveWords row geo.total 1442876345 8388608 r0)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem eq0 : moveWords row geo.total 1442876345 8388608 r0=v0 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def z0 : List ℕ := [8113017,7948598]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def p0 : ℕ := eval% (listedBits 0 z0)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem peq0 : listedBits 0 z0=p0 := by decide +kernel
end OMA.FourthBoundary.HighParts7102P

namespace OMA.FourthBoundary.HighParts7102P
open HighCommonProof HighJointProposal HighJoinGeometry71
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def r1 : List Move := eval% ((moves.drop 48).take 48)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def v1 : ℕ := eval% (moveWords row geo.total 1442876345 8388608 r1)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem eq1 : moveWords row geo.total 1442876345 8388608 r1=v1 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def z1 : List ℕ := [7773573,7656453]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def p1 : ℕ := eval% (listedBits 0 z1)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem peq1 : listedBits 0 z1=p1 := by decide +kernel
end OMA.FourthBoundary.HighParts7102P

namespace OMA.FourthBoundary.HighParts7102P
open HighCommonProof HighJointProposal HighJoinGeometry71
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def r2 : List Move := eval% ((moves.drop 96).take 48)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def v2 : ℕ := eval% (moveWords row geo.total 1442876345 8388608 r2)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem eq2 : moveWords row geo.total 1442876345 8388608 r2=v2 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def z2 : List ℕ := [6611123,6543571]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def p2 : ℕ := eval% (listedBits 0 z2)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem peq2 : listedBits 0 z2=p2 := by decide +kernel
end OMA.FourthBoundary.HighParts7102P

namespace OMA.FourthBoundary.HighParts7102P
open HighCommonProof HighJointProposal HighJoinGeometry71
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def r3 : List Move := eval% ((moves.drop 144).take 48)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def v3 : ℕ := eval% (moveWords row geo.total 1442876345 8388608 r3)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem eq3 : moveWords row geo.total 1442876345 8388608 r3=v3 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def z3 : List ℕ := [6337049,6270035]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def p3 : ℕ := eval% (listedBits 0 z3)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem peq3 : listedBits 0 z3=p3 := by decide +kernel
end OMA.FourthBoundary.HighParts7102P

namespace OMA.FourthBoundary.HighParts7102P
open HighCommonProof HighJointProposal HighJoinGeometry71
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def r4 : List Move := eval% ((moves.drop 192).take 48)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def v4 : ℕ := eval% (moveWords row geo.total 1442876345 8388608 r4)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem eq4 : moveWords row geo.total 1442876345 8388608 r4=v4 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def z4 : List ℕ := [5508849,5390336]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def p4 : ℕ := eval% (listedBits 0 z4)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem peq4 : listedBits 0 z4=p4 := by decide +kernel
end OMA.FourthBoundary.HighParts7102P

namespace OMA.FourthBoundary.HighParts7102P
open HighCommonProof HighJointProposal HighJoinGeometry71
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def r5 : List Move := eval% ((moves.drop 240).take 48)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def v5 : ℕ := eval% (moveWords row geo.total 1442876345 8388608 r5)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem eq5 : moveWords row geo.total 1442876345 8388608 r5=v5 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def z5 : List ℕ := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def p5 : ℕ := eval% (listedBits 0 z5)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem peq5 : listedBits 0 z5=p5 := by decide +kernel
end OMA.FourthBoundary.HighParts7102P

namespace OMA.FourthBoundary.HighParts7102P
open HighCommonProof HighJointProposal HighJoinGeometry71
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem rParts : moves=r0 ++ r1 ++ r2 ++ r3 ++ r4 ++ r5 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem zParts : offsets 1442876345 (pts.map Prod.fst++exceptions)=z0 ++ z1 ++ z2 ++ z3 ++ z4 ++ z5 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem filled : moveWords row geo.total 1442876345 8388608 moves ||| cut (listedBits 0 (offsets 1442876345 (pts.map Prod.fst++exceptions))) 8388608=mask 8388608 := by
  rw [rParts,zParts]
  simp only [move_append,listed_append,eq0,eq1,eq2,eq3,eq4,eq5,peq0,peq1,peq2,peq3,peq4,peq5]
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem actual (good : ∀ t i,(row t).testBit i=true → Hits geo.common.toFinset t i) (q : ℕ) (low : 1434487738≤q) (high : q≤1442876345) : QRep 6 q ∨ QRep 71 q := by
  have h:=band geo 71 row good 1442876345 8388608 moves moveValid pts valid exceptions filled q high (by omega)
  rcases h with yes|ex
  · exact Or.inr (forget_avoid yes)
  · apply Or.inl; apply six_exceptions
    have all : exceptions.toFinset ⊆ sixQs.toFinset := by decide +kernel
    exact List.mem_toFinset.mp (all (List.mem_toFinset.mpr ex))
end OMA.FourthBoundary.HighParts7102P

namespace OMA.FourthBoundary.HighParts7103P
open HighCommonProof HighJoinGeometry71
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def pts : List Point := [(1443229123,[47,59,151,359,367,379,389,401],[7,373,409,419,421])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def exceptions : List ℕ := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem valid : pts.all (checkPoint geo 71)=true := by decide +kernel
end OMA.FourthBoundary.HighParts7103P

namespace OMA.FourthBoundary.HighParts7103P
open HighCommonProof HighJointProposal HighJoinGeometry71
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def r0 : List Move := eval% ((moves.drop 0).take 48)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def v0 : ℕ := eval% (moveWords row geo.total 1445006973 2130628 r0)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem eq0 : moveWords row geo.total 1445006973 2130628 r0=v0 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def z0 : List ℕ := [1777850]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def p0 : ℕ := eval% (listedBits 0 z0)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem peq0 : listedBits 0 z0=p0 := by decide +kernel
end OMA.FourthBoundary.HighParts7103P

namespace OMA.FourthBoundary.HighParts7103P
open HighCommonProof HighJointProposal HighJoinGeometry71
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def r1 : List Move := eval% ((moves.drop 48).take 48)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def v1 : ℕ := eval% (moveWords row geo.total 1445006973 2130628 r1)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem eq1 : moveWords row geo.total 1445006973 2130628 r1=v1 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def z1 : List ℕ := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def p1 : ℕ := eval% (listedBits 0 z1)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem peq1 : listedBits 0 z1=p1 := by decide +kernel
end OMA.FourthBoundary.HighParts7103P

namespace OMA.FourthBoundary.HighParts7103P
open HighCommonProof HighJointProposal HighJoinGeometry71
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def r2 : List Move := eval% ((moves.drop 96).take 48)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def v2 : ℕ := eval% (moveWords row geo.total 1445006973 2130628 r2)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem eq2 : moveWords row geo.total 1445006973 2130628 r2=v2 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def z2 : List ℕ := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def p2 : ℕ := eval% (listedBits 0 z2)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem peq2 : listedBits 0 z2=p2 := by decide +kernel
end OMA.FourthBoundary.HighParts7103P

namespace OMA.FourthBoundary.HighParts7103P
open HighCommonProof HighJointProposal HighJoinGeometry71
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def r3 : List Move := eval% ((moves.drop 144).take 48)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def v3 : ℕ := eval% (moveWords row geo.total 1445006973 2130628 r3)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem eq3 : moveWords row geo.total 1445006973 2130628 r3=v3 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def z3 : List ℕ := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def p3 : ℕ := eval% (listedBits 0 z3)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem peq3 : listedBits 0 z3=p3 := by decide +kernel
end OMA.FourthBoundary.HighParts7103P

namespace OMA.FourthBoundary.HighParts7103P
open HighCommonProof HighJointProposal HighJoinGeometry71
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def r4 : List Move := eval% ((moves.drop 192).take 48)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def v4 : ℕ := eval% (moveWords row geo.total 1445006973 2130628 r4)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem eq4 : moveWords row geo.total 1445006973 2130628 r4=v4 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def z4 : List ℕ := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def p4 : ℕ := eval% (listedBits 0 z4)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem peq4 : listedBits 0 z4=p4 := by decide +kernel
end OMA.FourthBoundary.HighParts7103P

namespace OMA.FourthBoundary.HighParts7103P
open HighCommonProof HighJointProposal HighJoinGeometry71
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def r5 : List Move := eval% ((moves.drop 240).take 48)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def v5 : ℕ := eval% (moveWords row geo.total 1445006973 2130628 r5)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem eq5 : moveWords row geo.total 1445006973 2130628 r5=v5 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def z5 : List ℕ := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def p5 : ℕ := eval% (listedBits 0 z5)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem peq5 : listedBits 0 z5=p5 := by decide +kernel
end OMA.FourthBoundary.HighParts7103P

namespace OMA.FourthBoundary.HighParts7103P
open HighCommonProof HighJointProposal HighJoinGeometry71
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem rParts : moves=r0 ++ r1 ++ r2 ++ r3 ++ r4 ++ r5 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem zParts : offsets 1445006973 (pts.map Prod.fst++exceptions)=z0 ++ z1 ++ z2 ++ z3 ++ z4 ++ z5 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem filled : moveWords row geo.total 1445006973 2130628 moves ||| cut (listedBits 0 (offsets 1445006973 (pts.map Prod.fst++exceptions))) 2130628=mask 2130628 := by
  rw [rParts,zParts]
  simp only [move_append,listed_append,eq0,eq1,eq2,eq3,eq4,eq5,peq0,peq1,peq2,peq3,peq4,peq5]
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem actual (good : ∀ t i,(row t).testBit i=true → Hits geo.common.toFinset t i) (q : ℕ) (low : 1442876346≤q) (high : q≤1445006973) : QRep 6 q ∨ QRep 71 q := by
  have h:=band geo 71 row good 1445006973 2130628 moves moveValid pts valid exceptions filled q high (by omega)
  rcases h with yes|ex
  · exact Or.inr (forget_avoid yes)
  · apply Or.inl; apply six_exceptions
    have all : exceptions.toFinset ⊆ sixQs.toFinset := by decide +kernel
    exact List.mem_toFinset.mp (all (List.mem_toFinset.mpr ex))
end OMA.FourthBoundary.HighParts7103P

namespace OMA.FourthBoundary.HighJoin71
open HighJointProposal HighJointBank HighJoinGeometry71
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem represents (t i : ℕ) (hit : (row t).testBit i=true) : Hits geo.common.toFinset t i := by
  have same : geo.common.toFinset=ps74.toFinset := by decide +kernel
  rw [same];apply HighJointRows.good t i;
  simpa only [←HighJointVerification.rows] using hit
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem complete (q : ℕ) (lo : 1417710522≤q) (hi : q<1445006974) : QRep 6 q ∨ QRep 71 q := by
  by_cases h0 : q≤1426099129
  · exact HighParts7100P.actual represents q (by omega) h0
  by_cases h1 : q≤1434487737
  · exact HighParts7101P.actual represents q (by omega) h1
  by_cases h2 : q≤1442876345
  · exact HighParts7102P.actual represents q (by omega) h2
  exact HighParts7103P.actual represents q (by omega) (by omega)
end OMA.FourthBoundary.HighJoin71

namespace OMA.FourthBoundary

theorem compact_four_quotient_windows :
    ∀ k q : ℕ,5≤k → k≤8 → (if k≤6 then 1417710522 else 1417710521)≤q →
      q≤(if k=5 then 1528486176 else if k=6 then 1659379393 else if k=7 then 1803159181 else 1949626369) →
      QRep k q ∨ QRep (k+65) q :=
  four_edge_criterion HighJoin69.complete WideSeven.original_seed HighJoin71.complete
    (fun q low high=>ExtendedSeven.with_holes WideSeven.restricted q low (by omega))

end OMA.FourthBoundary

namespace OMA.FourthBoundary
private theorem prime_scale {p : ℕ} (pr : p.Prime) (large : 7 ≤ p) : p^4 = 240*(p^4/240)+1 := by
  have cop (q : ℕ) (small : q=2 ∨ q=3 ∨ q=5) : ¬ q ∣ p := by
    intro dvd
    have := (Nat.dvd_prime_two_le pr (show 2 ≤ q by omega)).mp dvd
    omega
  have units : ∀ t : Fin 240, ¬ 2 ∣ t.val → ¬ 3 ∣ t.val → ¬ 5 ∣ t.val → t.val^4%240=1 := by
    set_option maxRecDepth 20000 in decide
  have modp (q : ℕ) (h : q=2 ∨ q=3 ∨ q=5) : ¬ q ∣ p%240 := by
    have divisor : q ∣ 240 := by rcases h with rfl | rfl | rfl <;> decide
    exact fun hmod => cop q h ((Nat.dvd_mod_iff divisor).mp hmod)
  have unit := units ⟨p%240,Nat.mod_lt _ (by decide)⟩ (modp 2 (by simp)) (modp 3 (by simp)) (modp 5 (by simp))
  have congruence := (Nat.mod_modEq p 240).symm.pow 4
  change p^4%240 = (p%240)^4%240 at congruence
  change (p%240)^4%240=1 at unit
  omega

private theorem scale_witness {j q : ℕ} (h : QRep j q) :
    ∃ s : Finset ℕ, (∀ p∈s,p.Prime ∧ 7≤p) ∧ s.card=j ∧ (∑p∈s,p^4)=240*q+s.card := by
  obtain ⟨s,pr,c,eq⟩ := h
  refine ⟨s,pr,c,?_⟩
  calc
    (∑p∈s,p^4) = ∑p∈s,(240*w p+1) := Finset.sum_congr rfl fun p hp => prime_scale (pr p hp).1 (pr p hp).2
    _ = 240*(∑p∈s,w p)+s.card := by rw [Finset.sum_add_distrib,Finset.mul_sum];simp
    _ = 240*q+s.card := by rw [eq]

theorem four_window_power_sums :
    ∀ k q : ℕ, 5≤k → k≤8 → (if k≤6 then 1417710522 else 1417710521)≤q →
       q≤(if k=5 then 1528486176 else if k=6 then 1659379393 else if k=7 then 1803159181 else 1949626369) →
       ∃ s : Finset ℕ, (∀ p∈s,p.Prime ∧ 7≤p) ∧ (s.card=k ∨ s.card=k+65) ∧ (∑p∈s,p^4)=240*q+s.card := by
  intro k q h₁ h₂ h₃ h₄
  rcases compact_four_quotient_windows k q h₁ h₂ h₃ h₄ with h|h
  · obtain ⟨s,pr,c,eq⟩ := scale_witness h
    exact ⟨s,pr,Or.inl c,eq⟩
  · obtain ⟨s,pr,c,eq⟩ := scale_witness h
    exact ⟨s,pr,Or.inr c,eq⟩
end OMA.FourthBoundary

theorem OMA.solution : OMA.R_oeis_a121571_R1_H2_R1.H3 :=
  OMA.FourthBoundary.four_window_power_sums
