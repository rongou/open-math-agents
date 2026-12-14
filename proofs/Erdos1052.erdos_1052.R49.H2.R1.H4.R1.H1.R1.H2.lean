import OMAReductions.R_Erdos1052_erdos_1052_R49_H2_R1_H4_R1_H1_R1
import Mathlib

-- Credit: @longvvy

/-!
# A single repeated odd prime z < 1269 with exponent two, z ≠ 5

Start with the odd factors [z,z] and numerator (z²+1)/2. A prime divisor
of this numerator either cancels from the list or forces a new simple
prime p. In the latter case replace p by p+1 in the numerator and record
that p can never appear again. This leaves only z = 3, 11, 139, 181,
199, 271. The mod-3 obstruction disposes of 139, 199 and 271.

For the other three cases we enumerate the possible least remaining
prime, using the odd part of p+1 and the reciprocal sum bound from
@longvvy's companion H1 proof (#266112). Here the enumeration allows
even the primes already removed, so it suffices to rule out a superset.
-/

-- The product formula and bounded-valuation theorem below are from the merged
-- proof proofs/Erdos1052.erdos_1052.R3.H1.lean.
/-
# Unitary perfect numbers of bounded two-adic valuation

Keep the unitary-divisor product formula and valuation count from the original proof.
In the remaining product, a positive integer gap bounds the smallest prime-power
component. Removing this component at most squares a scaled numerator. Iteration
gives an explicit bound on the number itself.
-/

namespace OMA.Helpers

theorem upn1052_sum_all (n : ℕ) (hn : 0 < n) :
    ∑ d ∈ n.divisors.filter (fun d => d.Coprime (n / d)), d
      = (∑ i ∈ Erdos1052.properUnitaryDivisors n, i) + n := by
  have hset : n.divisors.filter (fun d => d.Coprime (n / d))
      = insert n (Erdos1052.properUnitaryDivisors n) := by
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_insert,
      Erdos1052.properUnitaryDivisors, Finset.mem_Ico]
    constructor
    · rintro ⟨⟨hd, -⟩, hc⟩
      rcases (Nat.le_of_dvd hn hd).lt_or_eq with h | h
      · right; exact ⟨⟨Nat.pos_of_dvd_of_pos hd hn, h⟩, hd, hc⟩
      · left; exact h
    · rintro (rfl | ⟨⟨_, _⟩, hd, hc⟩)
      · refine ⟨⟨dvd_rfl, hn.ne'⟩, ?_⟩
        rw [Nat.div_self hn]; exact Nat.coprime_one_right _
      · exact ⟨⟨hd, hn.ne'⟩, hc⟩
  rw [hset, Finset.sum_insert, add_comm]
  simp [Erdos1052.properUnitaryDivisors]

theorem upn1052_prod_ne_zero (n : ℕ) (T : Finset ℕ) (hT : T ⊆ n.primeFactors) :
    (∏ p ∈ T, p ^ n.factorization p) ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun _ hp =>
    pow_ne_zero _ (Nat.mem_primeFactors.1 (hT hp)).1.ne_zero

theorem upn1052_sub_mem (n : ℕ) (hn : 0 < n) (T : Finset ℕ) (hT : T ⊆ n.primeFactors) :
    (∏ p ∈ T, p ^ n.factorization p) ∈ n.divisors.filter (fun d => d.Coprime (n / d)) := by
  have hn' : (∏ p ∈ n.primeFactors \ T, p ^ n.factorization p)
      * (∏ p ∈ T, p ^ n.factorization p) = n := by
    rw [Finset.prod_sdiff hT]
    exact (Nat.prod_primeFactors_pow_factorization hn.ne').symm
  have hd0 : 0 < ∏ p ∈ T, p ^ n.factorization p :=
    Nat.pos_of_ne_zero (upn1052_prod_ne_zero n T hT)
  have hdiv : n / (∏ p ∈ T, p ^ n.factorization p)
      = ∏ p ∈ n.primeFactors \ T, p ^ n.factorization p := by
    exact Nat.div_eq_of_eq_mul_left hd0 hn'.symm
  simp only [Finset.mem_filter, Nat.mem_divisors]
  refine ⟨⟨Dvd.intro_left _ hn', hn.ne'⟩, ?_⟩
  rw [hdiv]
  apply Nat.Coprime.prod_left
  intro p hp
  apply Nat.Coprime.prod_right
  intro q hq
  rw [Finset.mem_sdiff] at hq
  have hpP := (Nat.mem_primeFactors.1 (hT hp)).1
  have hqP := (Nat.mem_primeFactors.1 hq.1).1
  apply Nat.Coprime.pow
  rw [Nat.coprime_primes hpP hqP]
  rintro rfl
  exact hq.2 hp

theorem upn1052_fact_ne (n p : ℕ) (hp : p ∈ n.primeFactors) : n.factorization p ≠ 0 := by
  have h := Nat.mem_primeFactors.1 hp
  exact (Nat.Prime.factorization_pos_of_dvd h.1 h.2.2 h.2.1).ne'

theorem upn1052_pf_prod (n : ℕ) (T : Finset ℕ) (hT : T ⊆ n.primeFactors) :
    (∏ p ∈ T, p ^ n.factorization p).primeFactors = T := by
  ext p
  rw [Nat.mem_primeFactors]
  constructor
  · rintro ⟨hp, hdvd, -⟩
    obtain ⟨q, hq, hpq⟩ := (Prime.dvd_finsetProd_iff hp.prime _).1 hdvd
    have hqP := (Nat.mem_primeFactors.1 (hT hq)).1
    rw [(Nat.prime_dvd_prime_iff_eq hp hqP).1 (hp.dvd_of_dvd_pow hpq)]
    exact hq
  · intro hp
    have hpP := Nat.mem_primeFactors.1 (hT hp)
    refine ⟨hpP.1, ?_, upn1052_prod_ne_zero n T hT⟩
    exact dvd_trans (dvd_pow_self p (upn1052_fact_ne n p (hT hp)))
      (Finset.dvd_prod_of_mem _ hp)

theorem upn1052_right_inv (n : ℕ) (hn : 0 < n) (d : ℕ)
    (hd : d ∈ n.divisors.filter (fun d => d.Coprime (n / d))) :
    ∏ p ∈ d.primeFactors, p ^ n.factorization p = d := by
  simp only [Finset.mem_filter, Nat.mem_divisors] at hd
  obtain ⟨⟨hd, -⟩, hc⟩ := hd
  have hd0 : d ≠ 0 := ne_zero_of_dvd_ne_zero hn.ne' hd
  have hq0 : n / d ≠ 0 := (Nat.div_pos (Nat.le_of_dvd hn hd) (Nat.pos_of_ne_zero hd0)).ne'
  conv_rhs => rw [Nat.prod_primeFactors_pow_factorization hd0]
  apply Finset.prod_congr rfl
  intro p hp
  have hp' := Nat.mem_primeFactors.1 hp
  have hnd : n = d * (n / d) := (Nat.mul_div_cancel' hd).symm
  have hz : (n / d).factorization p = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    intro h
    have := Nat.dvd_gcd hp'.2.1 h
    rw [Nat.Coprime.gcd_eq_one hc] at this
    exact hp'.1.not_dvd_one this
  have h2 : n.factorization p = d.factorization p := by
    conv_lhs => rw [hnd]
    rw [Nat.factorization_mul hd0 hq0, Finsupp.add_apply, hz, add_zero]
  rw [h2]

theorem upn1052_sum_eq_prod (n : ℕ) (hn : 0 < n) :
    ∑ d ∈ n.divisors.filter (fun d => d.Coprime (n / d)), d
      = ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
  rw [Finset.prod_one_add]
  symm
  apply Finset.sum_nbij' (fun T => ∏ p ∈ T, p ^ n.factorization p) (fun d => d.primeFactors)
  · intro T hT
    rw [Finset.mem_powerset] at hT
    exact upn1052_sub_mem n hn T hT
  · intro d hd
    simp only [Finset.mem_filter, Nat.mem_divisors] at hd
    rw [Finset.mem_powerset]
    exact Nat.primeFactors_mono hd.1.1 hn.ne'
  · intro T hT
    rw [Finset.mem_powerset] at hT
    exact upn1052_pf_prod n T hT
  · intro d hd
    exact upn1052_right_inv n hn d hd
  · intro T _
    rfl

theorem upn1052_formula (n : ℕ) (h : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
  rw [← upn1052_sum_eq_prod n h.2, upn1052_sum_all n h.2, h.1]
  ring

theorem upn1052_card (n : ℕ) (hn : 0 < n)
    (h : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n) :
    n.primeFactors.card ≤ padicValNat 2 n + 2 := by
  have hdvd : 2 ^ (n.primeFactors.erase 2).card ∣ 2 * n := by
    rw [← h]
    calc 2 ^ (n.primeFactors.erase 2).card = ∏ p ∈ n.primeFactors.erase 2, 2 := by
          rw [Finset.prod_const]
      _ ∣ ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) := by
          apply Finset.prod_dvd_prod_of_dvd
          intro p hp
          have hp2 := Finset.ne_of_mem_erase hp
          have hpp := (Nat.mem_primeFactors.1 (Finset.mem_of_mem_erase hp)).1
          have hodd : Odd p := hpp.eq_two_or_odd'.resolve_left hp2
          exact even_iff_two_dvd.1 (Odd.add_odd odd_one (hodd.pow))
      _ ∣ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) :=
          Finset.prod_dvd_prod_of_subset _ _ _ (Finset.erase_subset _ _)
  have hle : (n.primeFactors.erase 2).card ≤ padicValNat 2 (2 * n) :=
    (padicValNat_dvd_iff_le (by omega)).1 hdvd
  rw [padicValNat.mul (by norm_num) hn.ne', padicValNat.self (by norm_num)] at hle
  have := Finset.pred_card_le_card_erase (s := n.primeFactors) (a := 2)
  omega

/-- If each factor is at least m + 1, the product of the successors differs
from the product of the factors by a controlled multiplicative amount. -/
private theorem tail_product (T : Finset ℕ) (x : ℕ → ℕ) (m : ℕ)
    (least : ∀ i ∈ T, m + 1 ≤ x i) :
    (m + 1) * (∏ i ∈ T, (x i + 1)) ≤ (m + 2 ^ T.card) * (∏ i ∈ T, x i) := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert i T hi ih =>
    have h := ih fun j hj => least j (Finset.mem_insert_of_mem hj)
    have hm := Nat.le_mul_of_pos_right m (by positivity : 0 < 2 ^ T.card)
    have hx := Nat.mul_le_mul_left (2 ^ T.card) (least i (Finset.mem_insert_self ..))
    have step : (m + 2 ^ T.card) * (x i + 1) ≤ (m + 2 ^ (T.card + 1)) * x i := by
      rw [pow_succ]
      nlinarith only [hm, hx]
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.card_insert_of_notMem hi]
    calc
      _ = ((m + 1) * ∏ j ∈ T, (x j + 1)) * (x i + 1) := by ring
      _ ≤ ((m + 2 ^ T.card) * ∏ j ∈ T, x j) * (x i + 1) := Nat.mul_le_mul_right _ h
      _ = ((m + 2 ^ T.card) * (x i + 1)) * ∏ j ∈ T, x j := by ring
      _ ≤ _ := by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_right (∏ j ∈ T, x j) step

/-- After removing a smallest component q, the new numerator is a * (q + 1).
Scaling both numerators by C makes the new one at most the square of the old one. -/
private theorem product_bound (T : Finset ℕ) (x : ℕ → ℕ) (a b C : ℕ)
    (ha : 0 < a) (hc : 2 ^ T.card ≤ C) (pos : ∀ i ∈ T, 0 < x i)
    (balance : a * (∏ i ∈ T, (x i + 1)) = b * (∏ i ∈ T, x i)) :
    b * (∏ i ∈ T, x i) * C ≤ (a * C) ^ (2 ^ T.card) := by
  induction T using Finset.strongInductionOn generalizing a b with
  | _ T ih =>
    rcases T.eq_empty_or_nonempty with rfl | hT
    · simp_all
    obtain ⟨s, hs, least⟩ := T.exists_min_image x hT
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (pos s hs).ne'
    let P := ∏ i ∈ T, x i
    let Q := ∏ i ∈ T, (x i + 1)
    change a * Q = b * P at balance
    have gap : a < b := by
      have h := Nat.mul_lt_mul_of_pos_left
        (Finset.prod_lt_prod_of_nonempty pos (fun i _ => Nat.lt_succ_self (x i)) hT) ha
      change a * P < a * Q at h
      rw [balance] at h
      exact lt_of_not_ge fun hba => (not_lt_of_ge (Nat.mul_le_mul_right P hba)) h
    have tail : (m + 1) * Q ≤ (m + 2 ^ T.card) * P :=
      tail_product T x m fun i hi => by simpa only [hm] using least i hi
    have ratio : (m + 1) * b ≤ a * (m + 2 ^ T.card) :=
      (Nat.mul_le_mul_right_iff (Finset.prod_pos pos)).mp (calc
        ((m + 1) * b) * P = (m + 1) * (b * P) := by ring
        _ = a * ((m + 1) * Q) := by rw [← balance]; ring
        _ ≤ a * ((m + 2 ^ T.card) * P) := Nat.mul_le_mul_left _ tail
        _ = _ := by ring)
    have small : x s + 1 ≤ a * C := by
      have h := Nat.mul_le_mul_left (m + 1) (show a + 1 ≤ b from gap)
      rw [hm]
      exact (show m + 1 + 1 ≤ a * 2 ^ T.card by nlinarith only [ratio, h, ha]).trans
        (Nat.mul_le_mul_left _ hc)
    have split : (a * (x s + 1)) * (∏ j ∈ T.erase s, (x j + 1)) =
        (b * x s) * (∏ j ∈ T.erase s, x j) := by
      rw [Nat.mul_assoc, Nat.mul_assoc, Finset.mul_prod_erase T (fun j => x j + 1) hs,
        Finset.mul_prod_erase T x hs]
      exact balance
    have rem := ih (T.erase s) (Finset.erase_ssubset hs) (a * (x s + 1)) (b * x s)
      (by positivity) ((Nat.pow_le_pow_right (by decide) (Finset.card_le_card (Finset.erase_subset s T))).trans hc)
      (fun j hj => pos j (Finset.mem_of_mem_erase hj)) split
    have square : a * (x s + 1) * C ≤ (a * C) ^ 2 := by
      simpa only [pow_two, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using
        Nat.mul_le_mul_left (a * C) small
    calc
      _ = (b * x s) * (∏ j ∈ T.erase s, x j) * C := by
        rw [Nat.mul_assoc b (x s), Finset.mul_prod_erase T x hs]
      _ ≤ _ := rem
      _ ≤ ((a * C) ^ 2) ^ (2 ^ (T.erase s).card) := Nat.pow_le_pow_left square _
      _ = _ := by rw [← pow_mul, ← Finset.card_erase_add_one hs, pow_succ' 2]

/-- With K = V + 2, every unitary perfect number of two-adic valuation at most V
is bounded by 2^(K * 2^K) / 2^(K + 1). -/
theorem unitaryPerfect_le (V : ℕ) {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hv : padicValNat 2 n ≤ V) : n ≤ 2 ^ ((V + 2) * 2 ^ (V + 2)) / 2 ^ (V + 3) := by
  let x (p : ℕ) := p ^ n.factorization p
  have pos (p : ℕ) (hp : p ∈ n.primeFactors) : 0 < x p :=
    pow_pos (Nat.prime_of_mem_primeFactors hp).pos _
  have form := upn1052_formula n h
  have card : n.primeFactors.card ≤ V + 2 := (upn1052_card n h.2 form).trans (by omega)
  have hc := Nat.pow_le_pow_right (by decide : 0 < 2) card
  have eqn : 1 * (∏ p ∈ n.primeFactors, (x p + 1)) = 2 * (∏ p ∈ n.primeFactors, x p) := by
    simpa only [one_mul, x, Nat.add_comm _ 1, ← Nat.prod_primeFactors_pow_factorization h.2.ne'] using form
  have bound := product_bound n.primeFactors x 1 2 (2 ^ (V + 2)) (by decide) hc pos eqn
  rw [one_mul, ← Nat.prod_primeFactors_pow_factorization h.2.ne'] at bound
  apply (Nat.le_div_iff_mul_le (by positivity)).2
  calc
    n * 2 ^ (V + 3) = 2 * n * 2 ^ (V + 2) := by rw [pow_succ]; ring
    _ ≤ _ := bound
    _ ≤ (2 ^ (V + 2)) ^ (2 ^ (V + 2)) := Nat.pow_le_pow_right (by positivity) hc
    _ = _ := (pow_mul 2 _ _).symm

end OMA.Helpers

namespace OtherSquares
open Finset

def splits (h : ℕ) : List ℕ → List (ℕ × List ℕ)
  | [] => [(1, [])]
  | r :: rs =>
    let xs := splits h rs
    xs.map (fun x => (x.1, r :: x.2)) ++
      (xs.filter fun x => decide (2 * (r * x.1) ≤ h)).map (fun x => (r * x.1, x.2))

def blocked (l : ℕ) (rs : List ℕ) : Bool :=
  decide (3 < l) && rs.all fun r => decide (r ≠ 3 ∧ (r % 3 ≠ 2 ∨ r % 4 ≠ 1))

def M : ℕ := 2 ^ 50

def cut (n r k : ℕ) : ℕ :=
  r * M * (2*k+4) / (r*M - n*(M+1)) + 2

/-- Trial products for finding proper divisors. Only a verified nontrivial
gcd smaller than the candidate can eliminate it. -/
def trial : List ℕ :=
  [6152020211882853557030893232015873882788019184647002110429189528226132378983342209660215667159152507031081101673187193754778432668730,
   13795008337275482828560990648179270241295062691894474951552085234903,
   38444059207452674776609951524182033976244387166164795716595659635,
   1243496528958090654675192646764141727095040390212949604741398508389,
   942447665837715654374481934930138271111586366761507927609992388505587,
   147126762403584807651923261144700041983106074729419817521902719387758343399,
   2415206372120473000058871786127179128906501580157609590171361172151833499250436419]

def composite (y : ℕ) : Bool :=
  decide (1 < Nat.gcd y (trial.headD 1)) &&
    trial.any fun d =>
      let g := Nat.gcd y d
      decide (1 < g ∧ g < y)

def row (ok : ℕ → ℕ → Bool) (l h d : ℕ) : ℕ → ℕ → Bool
  | 0, b => decide (h < b*d)
  | fuel+1, b =>
    let y := b*d - 1
    decide (h < b*d) ||
      ((decide (y < l) || composite y || ok y b) &&
        row ok l h d fuel (2*b))

abbrev Node := ℕ × ℕ × List ℕ

def search (stop : List Node) : ℕ → ℕ → ℕ → List ℕ → Bool
  | 0, _, _, _ => false
  | fuel+1, n, l, rs =>
    let r := rs.prod
    let h := cut n r rs.length
    decide ((n,l,rs) ∈ stop) || (decide (r ≤ n) || blocked l rs ||
      (decide (n * (M+1) < r*M) &&
       (decide (h ≤ l) ||
       (splits h rs).all fun x =>
         row (fun y b => search stop fuel (n*b) (y+1) (y :: x.2)) l h x.1 48 (2 ^ ((l/x.1).log2+1)))))

section Arithmetic

lemma split_exists {h d : ℕ} {rs : List ℕ} (hp : ∀ r ∈ rs, Nat.Prime r)
    (hd : d ∣ rs.prod) (hb : 2*d ≤ h) :
    ∃ u t : List ℕ, (d,t) ∈ splits h rs ∧ rs.Perm (u ++ t) ∧ u.prod = d := by
  induction rs generalizing d with
  | nil =>
    have : d = 1 := Nat.eq_one_of_dvd_one hd
    subst d
    exact ⟨[], [], by simp [splits], by simp, rfl⟩
  | cons r rs ih =>
    have hr := hp r (by simp)
    have ht : ∀ q ∈ rs, Nat.Prime q := fun q hq => hp q (by simp [hq])
    rw [List.prod_cons] at hd
    by_cases rd : r ∣ d
    · obtain ⟨e, rfl⟩ := rd
      have de := (Nat.mul_dvd_mul_iff_left hr.pos).mp hd
      have he : e ≤ r * e := Nat.le_mul_of_pos_left e hr.pos
      obtain ⟨u,t,hmem,perm,hu⟩ := ih ht de (by omega)
      refine ⟨r :: u,t,?_,perm.cons r,by simp [hu]⟩
      rw [splits]
      exact List.mem_append_right _ (List.mem_map.mpr
        ⟨(e,t), List.mem_filter.mpr ⟨hmem,decide_eq_true hb⟩,rfl⟩)
    · have de := (hr.coprime_iff_not_dvd.mpr rd).symm.dvd_of_dvd_mul_left hd
      obtain ⟨u,t,hmem,perm,hu⟩ := ih ht de hb
      refine ⟨u,r :: t,?_,(perm.cons r).trans ?_,hu⟩
      · rw [splits]
        exact List.mem_append_left _ (List.mem_map.mpr ⟨(d,t),hmem,rfl⟩)
      · exact List.perm_middle.symm

structure State (a n l : ℕ) (rs : List ℕ) (S : Finset ℕ) : Prop where
  big : 50 ≤ a
  low : 3 ≤ l
  roots : ∀ r ∈ rs, Nat.Prime r
  primes : ∀ p ∈ S, Nat.Prime p ∧ l ≤ p
  eqn : (2^a + 1)*n * (∏ p ∈ S, (p+1)) = 2^a * rs.prod * ∏ p ∈ S, p

variable {a n l : ℕ} {rs : List ℕ} {S : Finset ℕ}

lemma State.positive (s : State a n l rs S) : 0 < rs.prod := by
  exact List.prod_pos (fun r hr => (s.roots r hr).pos)

lemma State.less (s : State a n l rs S) : n < rs.prod := by
  have hq : 0 < ∏ p ∈ S, p := prod_pos fun p hp => (s.primes p hp).1.pos
  have he : (2^a + 1)*n ≤ 2^a * rs.prod := by
    apply Nat.le_of_mul_le_mul_right _ hq
    rw [← s.eqn]
    exact Nat.mul_le_mul_left _ (prod_le_prod' (fun i _ => Nat.le_succ i))
  have := s.positive
  by_contra! bad
  nlinarith [Nat.mul_le_mul_left (2^a) bad]

lemma State.peel (s : State a n l rs S) {p h : ℕ} (hp : p ∈ S)
    (hmin : ∀ q ∈ S, p ≤ q) (ph : p < h) :
    ∃ (j d : ℕ) (u t : List ℕ), 0 < j ∧ p+1 = 2^j*d ∧
      (d,t) ∈ splits h rs ∧ rs.Perm (u ++ t) ∧ u.prod = d ∧
      State a (n*2^j) (p+1) (p::t) (S.erase p) := by
  obtain ⟨pp,pl⟩ := s.primes p hp
  have lo := s.low
  obtain ⟨j,d,od,fac⟩ := Nat.exists_eq_two_pow_mul_odd (show p+1 ≠ 0 by omega)
  have hj : 0 < j := by
    by_contra! h0
    rw [Nat.eq_zero_of_le_zero h0, pow_zero, one_mul] at fac
    have := Nat.odd_iff.mp (pp.eq_two_or_odd'.resolve_left (by omega))
    have := Nat.odd_iff.mp od
    omega
  have j2 : 2 ≤ 2^j := by simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hj
  have h2d : 2*d ≤ p+1 := by rw [fac]; exact Nat.mul_le_mul_right d j2
  have dp : d ∣ p+1 := ⟨2^j, by rw [fac, mul_comm]⟩
  have cd : Nat.Coprime d (∏ q ∈ S, q) := by
    rw [Nat.coprime_prod_right_iff]
    intro q hq
    apply Nat.Coprime.symm
    apply (s.primes q hq).1.coprime_iff_not_dvd.mpr
    intro hqd
    have := Nat.le_of_dvd (show 0 < d by by_contra! h0; simp [Nat.eq_zero_of_le_zero h0] at fac) hqd
    have := hmin q hq
    omega
  have dr : d ∣ rs.prod := by
    have dv : d ∣ 2^a * rs.prod * ∏ q ∈ S, q := by
      rw [← s.eqn]
      exact dvd_mul_of_dvd_right (dp.trans (dvd_prod_of_mem (fun q : ℕ => q+1) hp)) _
    exact (Nat.coprime_two_right.mpr od |>.pow_right a).dvd_of_dvd_mul_left
      (cd.dvd_of_dvd_mul_right dv)
  obtain ⟨u,t,mem,perm,hu⟩ := split_exists s.roots dr (by omega : 2*d ≤ h)
  refine ⟨j,d,u,t,hj,fac,mem,perm,hu,s.big,by omega,?_,?_,?_⟩
  · intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact pp
    · exact s.roots r (perm.mem_iff.mpr (List.mem_append_right _ hr))
  · intro q hq
    obtain ⟨ne,mq⟩ := mem_erase.mp hq
    exact ⟨(s.primes q mq).1,lt_of_le_of_ne (hmin q mq) (Ne.symm ne)⟩
  · have E := s.eqn
    rw [← mul_prod_erase S (fun x => x+1) hp, ← mul_prod_erase S (fun x => x) hp,
        perm.prod_eq, List.prod_append, hu, fac] at E
    rw [List.prod_cons]
    apply Nat.eq_of_mul_eq_mul_left (show 0 < d by by_contra! h0; simp [Nat.eq_zero_of_le_zero h0] at fac)
    linear_combination E

end Arithmetic

section Obstruction

variable {a n l : ℕ} {rs : List ℕ} {S : Finset ℕ}

lemma list_factor {p : ℕ} (hp : Nat.Prime p) (hr : ∀ r ∈ rs, Nat.Prime r)
    (hd : p ∣ rs.prod) : p ∈ rs := by
  induction rs with
  | nil => exact (hp.not_dvd_one hd).elim
  | cons r rs ih =>
    rw [List.prod_cons] at hd
    rcases hp.dvd_mul.mp hd with h | h
    · exact List.mem_cons.mpr (.inl ((Nat.prime_dvd_prime_iff_eq hp (hr r (by simp))).mp h))
    · exact List.mem_cons.mpr (.inr (ih (fun q hq => hr q (by simp [hq])) h))

lemma set_factor {p : ℕ} (hp : Nat.Prime p) (hs : ∀ q ∈ S, Nat.Prime q)
    (hd : p ∣ ∏ q ∈ S, q) : p ∈ S := by
  obtain ⟨q,hq,d⟩ := (hp.prime.dvd_finsetProd_iff (fun x : ℕ => x)).mp hd
  exact ((Nat.prime_dvd_prime_iff_eq hp (hs q hq)).mp d).symm ▸ hq

-- The following elementary factor lemma is from the merged R49.H2.R1.H3.
private lemma exists_prime_mod3 : ∀ N : ℕ, N % 3 = 2 → ∃ p, p.Prime ∧ p ∣ N ∧ p % 3 = 2 := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro hN
    have hN1 : N ≠ 1 := by omega
    have hq := Nat.minFac_prime hN1
    have hqd := Nat.minFac_dvd N
    have h3 : N.minFac % 3 ≠ 0 := by
      intro h
      have : 3 ∣ N := (Nat.dvd_of_mod_eq_zero h).trans hqd
      omega
    by_cases h2 : N.minFac % 3 = 2
    · exact ⟨_, hq, hqd, h2⟩
    · have h1 : N.minFac % 3 = 1 := by omega
      obtain ⟨k, hk⟩ := hqd
      have hk2 : k % 3 = 2 := by
        have : (N.minFac * k) % 3 = 2 := by rw [← hk]; exact hN
        rw [Nat.mul_mod, h1] at this
        omega
      have hklt : k < N := by
        have := hq.two_le
        have hk0 : 0 < k := by omega
        calc k < N.minFac * k := by nlinarith
          _ = N := hk.symm
      obtain ⟨p, hp, hpd, hp2⟩ := ih k hklt hk2
      exact ⟨p, hp, hpd.trans (Dvd.intro_left _ hk.symm), hp2⟩


lemma State.unblocked (s : State a n l rs S) : blocked l rs = false := by
  by_contra! bad
  have hb : blocked l rs = true := by simpa using bad
  simp only [blocked, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hb
  have ps : ∀ q ∈ S, Nat.Prime q := fun q hq => (s.primes q hq).1
  have loc (p : ℕ) (hp : Nat.Prime p) (hne : p ≠ 2)
      (h : p ∣ (2^a + 1)*n * (∏ q ∈ S, (q+1))) : p ∈ rs ∨ p ∈ S := by
    rw [s.eqn] at h
    rcases hp.dvd_mul.mp h with h | h
    · rcases hp.dvd_mul.mp h with h | h
      · exact (hne ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h))).elim
      exact .inl (list_factor hp s.roots h)
    exact .inr (set_factor hp ps h)
  have no3 : ¬ 3 ∣ (2^a + 1)*n * (∏ q ∈ S, (q+1)) := by
    intro h
    rcases loc 3 (by decide) (by decide) h with h | h
    · exact (hb.2 _ h).1 rfl
    · exact (not_lt_of_ge (s.primes _ h).2) hb.1
  have rem : 2^a % 3 = 1 ∨ 2^a % 3 = 2 := by
    have nz : ¬ 3 ∣ 2^a := fun h => (by decide : ¬ 3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow h)
    omega
  have ha : 2^a % 3 = 1 := rem.resolve_right fun h =>
    no3 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by omega) _) _)
  have even : Even a := by
    rcases Nat.even_or_odd a with h | ⟨k,hk⟩
    · exact h
    · rw [hk,pow_succ,pow_mul,Nat.mul_mod,Nat.pow_mod] at ha
      norm_num at ha
  obtain ⟨p,hp,dv,mod3⟩ := exists_prime_mod3 (2^a+1) (by omega)
  obtain ⟨k,hk⟩ := even
  have odd : p ≠ 2 := by
    rintro rfl
    have : 2 ∣ 2^a := dvd_pow_self _ (show a ≠ 0 by have := s.big; omega)
    omega
  have : Fact p.Prime := ⟨hp⟩
  have hsq : ((2 : ZMod p)^k)^2 = -1 := by
    have z := (ZMod.natCast_eq_zero_iff (2^a+1) p).mpr dv
    rw [hk,pow_add] at z
    push_cast at z
    rw [sq]
    exact eq_neg_of_add_eq_zero_left z
  have mod4 := ZMod.mod_four_ne_three_of_sq_eq_neg_one hsq
  have op := Nat.odd_iff.mp (hp.eq_two_or_odd'.resolve_left odd)
  rcases loc p hp odd (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left dv _) _) with h | h
  · exact ((hb.2 p h).2.resolve_left (not_not.mpr mod3)) (by omega)
  · exact no3 (dvd_mul_of_dvd_right
      (dvd_trans (by omega : 3 ∣ p+1) (dvd_prod_of_mem (fun q : ℕ => q+1) h)) _)

end Obstruction

section Tail

variable {a n l : ℕ} {rs : List ℕ} {S : Finset ℕ}

/-- Each available odd factor pays for at most one future step. -/
def w (L r : ℕ) : ℚ := min (2 / ((L:ℚ)-1)) (1 / ((r:ℚ)-1))

lemma wpos {L r : ℕ} (L3 : 3 ≤ L) (pr : Nat.Prime r) : 0 ≤ w L r := by
  have hr : 1 < (r:ℚ) := by exact_mod_cast pr.one_lt
  have hl : 1 < (L:ℚ) := by exact_mod_cast (show 1 < L by omega)
  exact le_min (by positivity) (by positivity)

lemma wsum {L : ℕ} (L3 : 3 ≤ L) (hr : ∀ r ∈ rs, Nat.Prime r) :
    0 ≤ (rs.map (w L)).sum := by
  induction rs with
  | nil => simp
  | cons r t ih =>
    rw [List.map_cons,List.sum_cons]
    exact add_nonneg (wpos L3 (hr _ (by simp))) (ih (fun q hq => hr q (by simp [hq])))

lemma wcap (L : ℕ) (t : List ℕ) :
    (t.map (w L)).sum ≤ t.length * (2 / ((L:ℚ)-1)) := by
  induction t with
  | nil => simp
  | cons r t ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one]
    linarith [show w L r ≤ 2 / ((L:ℚ)-1) from min_le_left _ _]

/-- B tracks the smallest possible Mersenne prime. Such steps double B+1
and are paid for by a separate geometric series. -/
lemma charge (s : State a n l rs S) (L B : ℕ) (L3 : 3 ≤ L) (Ll : L ≤ l)
    (B3 : 3 ≤ B) (bm : ∀ p ∈ S, ∀ j : ℕ, p+1 = 2^j → B ≤ p) :
    ∑ p ∈ S, (1 / ((p:ℚ)+1)) ≤ (rs.map (w L)).sum + 4 / ((B:ℚ)-1) := by
  induction S using Finset.strongInductionOn generalizing n l rs B with
  | _ S ih =>
    have bq : 1 < (B:ℚ) := by exact_mod_cast (show 1 < B by omega)
    rcases S.eq_empty_or_nonempty with he | hs
    · rw [he,sum_empty]
      exact add_nonneg (wsum L3 s.roots) (by positivity)
    let p := S.min' hs
    have hp : p ∈ S := S.min'_mem hs
    have hmin : ∀ q ∈ S, p ≤ q := fun q hq => S.min'_le q hq
    have lp := (s.primes p hp).2
    obtain ⟨j,d,u,t,hj,fac,_,perm,hu,next⟩ := s.peel hp hmin (Nat.lt_succ_self p)
    have recu := fun b => ih _ (erase_ssubset hp) next b (by omega : L ≤ p+1)
    rw [← add_sum_erase _ _ hp, (perm.map _).sum_eq,List.map_append,List.sum_append]
    have pq : 1 < (p:ℚ) := by exact_mod_cast (show 1 < p by omega)
    have cost : 1 / ((p:ℚ)+1) + w L p ≤ 2 / ((p:ℚ)-1) := by
      have h1 : 1 / ((p:ℚ)+1) ≤ 1 / ((p:ℚ)-1) :=
        one_div_le_one_div_of_le (by linarith) (by linarith)
      exact (add_le_add h1 (show w L p ≤ 1 / ((p:ℚ)-1) from min_le_right _ _)).trans_eq (by ring)
    cases u with
    | nil =>
      have pow : p+1 = 2^j := by simpa [← hu] using fac
      have bp := bm p hp j pow
      have hn : ∀ q ∈ S.erase p, ∀ i : ℕ, q+1 = 2^i → 2*p+1 ≤ q := by
        intro q hq i qi
        have lt : p < q := lt_of_le_of_ne (hmin q (mem_of_mem_erase hq)) (ne_of_mem_erase hq).symm
        have ji : j < i := by
          by_contra! h
          have := Nat.pow_le_pow_right (by decide : 0 < 2) h
          omega
        have h2 := Nat.pow_le_pow_right (by decide : 0 < 2) (show j+1 ≤ i by omega)
        rw [pow_succ,← pow,← qi] at h2
        omega
      have h := recu (2*p+1) (by omega : 3 ≤ 2*p+1) hn
      simp only [List.map_cons,List.sum_cons,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,
        Nat.cast_one,add_sub_cancel_right] at h
      simp only [List.map_nil,List.sum_nil]
      have a1 : 2 / ((p:ℚ)-1) ≤ 2 / ((B:ℚ)-1) :=
        div_le_div_of_nonneg_left (by norm_num) (by linarith) (by gcongr)
      have a2 : 4 / (2*(p:ℚ)) ≤ 2 / ((p:ℚ)-1) := by
        rw [div_le_div_iff₀ (by positivity) (by linarith)]
        linarith
      rw [show 4 / ((B:ℚ)-1) = 2 / ((B:ℚ)-1) + 2 / ((B:ℚ)-1) by ring]
      linarith only [a1,a2,cost,h]
    | cons r u =>
      have h := recu B B3 (fun q hq => bm q (mem_of_mem_erase hq))
      have hru : ∀ x ∈ r::u, Nat.Prime x := fun x hx =>
        s.roots _ (perm.mem_iff.mpr (List.mem_append_left _ hx))
      have rp := hru r (by simp)
      have rd : r ∣ d := by rw [← hu,List.prod_cons]; exact dvd_mul_right _ _
      have rle : r ≤ d := Nat.le_of_dvd (by
        by_contra! hd
        simp [Nat.eq_zero_of_le_zero hd] at fac) rd
      have j2 : 2 ≤ 2^j := by simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hj
      have rr : 2*r ≤ p+1 := by rw [fac]; exact Nat.mul_le_mul j2 rle
      have pay : 2 / ((p:ℚ)-1) ≤ w L r := by
        have rq : 1 < (r:ℚ) := by exact_mod_cast rp.one_lt
        have rr' : 2*(r:ℚ) ≤ p+1 := by exact_mod_cast rr
        have lq : 1 < (L:ℚ) := by exact_mod_cast (show 1 < L by omega)
        apply le_min
        · exact div_le_div_of_nonneg_left (by norm_num) (by linarith)
            (by gcongr; omega)
        · rw [div_le_div_iff₀ (by linarith) (by linarith)]
          linarith
      simp only [List.map_cons,List.sum_cons] at h ⊢
      linarith [wsum (rs := u) L3 (fun x hx => hru _ (by simp [hx]))]

lemma loss (S : Finset ℕ) :
    1 - (∏ p ∈ S, (p:ℚ)) / (∏ p ∈ S, ((p:ℚ)+1)) ≤
      ∑ p ∈ S, 1 / ((p:ℚ)+1) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hp ih =>
    rw [prod_insert hp,prod_insert hp,sum_insert hp,mul_div_mul_comm]
    have le : (∏ q ∈ S, (q:ℚ)) / (∏ q ∈ S, ((q:ℚ)+1)) ≤ 1 := by
      apply div_le_one_of_le₀ _ (prod_nonneg fun _ _ => by positivity)
      exact prod_le_prod (fun _ _ => by positivity) (fun _ _ => by linarith)
    rw [show (p:ℚ)/(p+1) = 1-1/(p+1) by field_simp; ring]
    nlinarith [mul_le_mul_of_nonneg_left le (by positivity : 0 ≤ 1 / ((p:ℚ)+1))]

end Tail

section Horizon

variable {a n l : ℕ} {rs : List ℕ} {S : Finset ℕ}

lemma horizon (s : State a n l rs S) (good : n*(M+1) < rs.prod*M) :
    ∃ p ∈ S, p < cut n rs.prod rs.length := by
  by_contra! hn
  let L := max l (cut n rs.prod rs.length)
  have low (p : ℕ) (hp : p ∈ S) : L ≤ p := max_le (s.primes p hp).2 (hn p hp)
  have L3 : 3 ≤ L := le_trans s.low (le_max_left _ _)
  have high : State a n L rs S :=
    ⟨s.big,L3,s.roots,fun p hp => ⟨(s.primes p hp).1,low p hp⟩,s.eqn⟩
  have tail := charge high L L L3 le_rfl L3 (fun p hp _ _ => low p hp)
  have hl : 1 < (L:ℚ) := by exact_mod_cast (show 1 < L by omega)
  have hr : 0 < (rs.prod:ℚ) := by exact_mod_cast s.positive
  have hm : 0 < (M:ℚ) := by exact_mod_cast (show 0 < M by decide)
  have big : (M:ℚ) ≤ (2:ℚ)^a := by
    exact_mod_cast (Nat.pow_le_pow_right (by decide : 0 < 2) s.big)
  have denom : 0 < ∏ p ∈ S, ((p:ℚ)+1) := prod_pos fun _ _ => by positivity
  have eqn : ((2:ℚ)^a + 1)*n * (∏ p ∈ S, ((p:ℚ)+1)) =
      2^a * rs.prod * ∏ p ∈ S, (p:ℚ) := by
    have e := congrArg (fun x : ℕ => (x : ℚ)) s.eqn
    simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat,
      Nat.cast_prod] using e
  have frac : (∏ p ∈ S, (p:ℚ)) / (∏ p ∈ S, ((p:ℚ)+1)) ≤
      (n:ℚ)*(M+1)/(rs.prod*M) := by
    calc
      _ = ((2:ℚ)^a + 1)*n / (2^a * rs.prod) :=
        (div_eq_div_iff denom.ne' (by positivity)).mpr (by rw [mul_comm]; exact eqn.symm)
      _ ≤ _ := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith only [mul_le_mul_of_nonneg_left big (by positivity : 0 ≤ (n:ℚ)*rs.prod)]
  have bound : 1 - (n:ℚ)*(M+1)/(rs.prod*M) ≤
      (2*(rs.length:ℚ)+4) / ((L:ℚ)-1) := by
    calc
      _ ≤ _ := (sub_le_sub_left frac 1).trans ((loss S).trans tail)
      _ ≤ _ := (add_le_add (wcap L rs) le_rfl).trans_eq (by ring)
  have exactGap : rs.prod*M*(2*rs.length+4) < (L-1)*(rs.prod*M - n*(M+1)) := by
    apply (Nat.div_lt_iff_lt_mul (Nat.sub_pos_of_lt good)).mp
    have := le_max_right l (cut n rs.prod rs.length)
    unfold cut at this
    change _ < max l (cut n rs.prod rs.length) - 1
    unfold cut
    omega
  have strict : (rs.prod:ℚ)*M*(2*rs.length+4) <
      ((L:ℚ)-1)*(rs.prod*M - (n:ℚ)*(M+1)) := by
    have h := Nat.cast_lt (α := ℚ) |>.mpr exactGap
    rw [Nat.cast_mul (L-1),Nat.cast_sub (by omega : 1 ≤ L), Nat.cast_sub good.le] at h
    simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat] at h
    exact h
  have g := (le_div_iff₀ (by linarith : 0 < (L:ℚ)-1)).mp bound
  field_simp at g
  linarith only [strict,g]

end Horizon

section Soundness

lemma not_composite {p : ℕ} (pp : Nat.Prime p) : composite p = false := by
  by_contra! h
  have hh : composite p = true := by simpa using h
  obtain ⟨d,_,hd⟩ := List.any_eq_true.mp (Bool.and_eq_true_iff.mp hh).2
  have ht : 1 < Nat.gcd p d ∧ Nat.gcd p d < p := of_decide_eq_true hd
  rcases pp.eq_one_or_self_of_dvd _ (Nat.gcd_dvd_left p d) with e | e <;> omega

lemma row_sound {ok : ℕ → ℕ → Bool} {l h d p : ℕ}
    (pp : Nat.Prime p) (lp : l ≤ p) (ph : p < h)
    {j : ℕ} (fac : p+1 = 2^j*d) {fuel i : ℕ} (ij : i ≤ j)
    (yes : row ok l h d fuel (2^i) = true) : ok p (2^j) = true := by
  induction fuel generalizing i with
  | zero =>
    have le := Nat.mul_le_mul_right d (Nat.pow_le_pow_right (by decide : 0 < 2) ij)
    simp only [row,decide_eq_true_eq] at yes
    omega
  | succ f ih =>
    have le := Nat.mul_le_mul_right d (Nat.pow_le_pow_right (by decide : 0 < 2) ij)
    simp only [row,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at yes
    have y := yes.resolve_left (by omega)
    rcases ij.eq_or_lt with rfl | lt
    · have eq : 2^i*d-1 = p := by omega
      have here := y.1
      rw [eq,not_composite pp] at here
      exact here.resolve_left (by simp [not_lt.mpr lp])
    · exact ih (Nat.succ_le_of_lt lt) (by rw [pow_succ']; exact y.2)

def Excluded (v : Node) : Prop := ∀ {a S}, State a v.1 v.2.1 v.2.2 S → False

def Done (xs : List Node) : Prop := ∀ v ∈ xs, Excluded v

lemma done_nil : Done [] := by
  intro v hv
  cases hv

lemma done_cons {v : Node} {xs : List Node} (h : Excluded v) (hs : Done xs) :
    Done (v::xs) := by
  intro w hw
  rcases List.mem_cons.mp hw with e | m
  · exact e.symm ▸ h
  · exact hs _ m

lemma sound {stop : List Node} (hsafe : Done stop) {fuel a n l : ℕ} {rs : List ℕ} {S : Finset ℕ}
    (s : State a n l rs S) (ok : search stop fuel n l rs = true) : False := by
  induction fuel generalizing n l rs S with
  | zero => simp [search] at ok
  | succ fuel ih =>
    simp only [search, s.unblocked, Bool.or_false, Bool.or_eq_true, Bool.and_eq_true,
      decide_eq_true_eq,List.all_eq_true] at ok
    rcases ok with edge | ok
    · exact hsafe (n,l,rs) edge s
    obtain ⟨margin,chk⟩ := ok.resolve_left (not_le.mpr s.less)
    obtain ⟨q,hq,hq'⟩ := horizon s margin
    have hs : S.Nonempty := ⟨q,hq⟩
    let p := S.min' hs
    have hp : p ∈ S := S.min'_mem hs
    have hmin : ∀ r ∈ S, p ≤ r := fun r hr => S.min'_le _ hr
    have ph := lt_of_le_of_lt (hmin q hq) hq'
    obtain ⟨pp,lp⟩ := s.primes p hp
    obtain ⟨j,d,u,t,hj,fac,mem,_,_,next⟩ := s.peel hp hmin ph
    have hd : 0 < d := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at fac
    have start : (l/d).log2 + 1 ≤ j := by
      by_cases hz : l/d = 0
      · simpa [hz] using (show 1 ≤ j from hj)
      by_contra! bad
      have hh := (Nat.le_log2 hz).mp (show j ≤ (l/d).log2 by omega)
      have := (Nat.le_div_iff_mul_le hd).mp hh
      omega
    have rows := chk.resolve_left (not_le.mpr (lp.trans_lt ph))
    exact ih next (row_sound pp lp ph fac start (rows (d,t) mem))

def leaves : List Node := [(2,3,[3]), (64,3,[11,11]), (16384,3,[181,181])]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 12000000 in
theorem checked : Done leaves := by
  have c3 : search [] 24 2 3 [3] = true := by decide +kernel
  have c11 : search [] 24 64 3 [11,11] = true := by decide +kernel
  have c181 : search [] 24 16384 3 [181,181] = true := by decide +kernel
  unfold leaves
  refine done_cons (fun s => sound done_nil s c3) ?_
  refine done_cons (fun s => sound done_nil s c11) ?_
  exact done_cons (fun s => sound done_nil s c181) done_nil

end Soundness

section ForcedFactors

/-- A factorial gcd tests all potential divisors up to a square root. -/
def primeTest (p : ℕ) : Bool :=
  if p < 100 then decide p.Prime
  else
    let k := if p < 10000 then 99 else 999
    decide (p < (k+1)*(k+1) ∧ Nat.gcd p (Nat.factorial k) = 1)

lemma primeTest_sound {p : ℕ} (h : primeTest p = true) : Nat.Prime p := by
  unfold primeTest at h
  split at h
  · exact of_decide_eq_true h
  let k := if p < 10000 then 99 else 999
  have e : p < (k+1)*(k+1) ∧ Nat.gcd p (Nat.factorial k) = 1 :=
    of_decide_eq_true h
  have sq : p.sqrt < k + 1 := Nat.sqrt_lt.mpr e.1
  refine Nat.prime_def_le_sqrt.mpr ⟨by omega, ?_⟩
  intro m hm hs hd
  have dv := Nat.dvd_gcd hd (Nat.dvd_factorial (by omega : 0 < m) (by omega : m ≤ k))
  rw [e.2] at dv
  have := Nat.eq_one_of_dvd_one dv
  omega

/-- Look for an odd divisor. The caller checks primality and divisibility. -/
def findOdd (m : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => m
  | f+1, d =>
    if m < d*d then m else if m % d = 0 then d else findOdd m f (d+2)

def pick (n : ℕ) := findOdd (n / Nat.gcd n (2^40)) 450 3

def force : ℕ → ℕ → ℕ → List ℕ → List ℕ → Bool
  | 0, _, _, _, _ => false
  | f+1, n, l, rs, used =>
    decide (rs.prod ≤ n) || blocked l rs || decide ((n,l,rs) ∈ leaves) ||
    (let p := pick n
     (primeTest p && decide (p ≠ 2 ∧ p ∣ n)) &&
      (if p ∈ rs then force f (n/p) l (rs.erase p) used
       else decide (p ∈ used) ||
         force f (n/p*(p+1)) (if p = 3 then 4 else l) rs (p::used)))

variable {a n l : ℕ} {rs used : List ℕ} {S : Finset ℕ}

lemma cancel (s : State a n l rs S) {p : ℕ} (pp : p.Prime)
    (dv : p ∣ n) (mem : p ∈ rs) : State a (n/p) l (rs.erase p) S := by
  refine ⟨s.big,s.low,fun r hr => s.roots r (List.mem_of_mem_erase hr),s.primes,?_⟩
  have E := s.eqn
  apply Nat.eq_of_mul_eq_mul_left pp.pos
  conv at E =>
    lhs
    rw [← Nat.mul_div_cancel' dv]
  rw [← List.prod_erase mem] at E
  linear_combination E

lemma forced (s : State a n l rs S) {p : ℕ} (pp : p.Prime) (ne : p ≠ 2)
    (dv : p ∣ n) (mem : p ∉ rs) :
    p ∈ S ∧ State a (n/p*(p+1)) (if p = 3 then 4 else l) rs (S.erase p) := by
  have hd : p ∣ 2^a * rs.prod * ∏ q ∈ S, q := by
    rw [← s.eqn]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right dv _) _
  have hp : p ∈ S := by
    refine set_factor pp (fun q hq => (s.primes q hq).1) ((pp.dvd_mul.mp hd).resolve_left ?_)
    intro h
    rcases pp.dvd_mul.mp h with h | h
    · exact ne ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp (pp.dvd_of_dvd_pow h))
    · exact mem (list_factor pp s.roots h)
  have lo := s.low
  refine ⟨hp,s.big,by split <;> omega,s.roots,?_,?_⟩
  · intro q hq
    obtain ⟨diff,mq⟩ := mem_erase.mp hq
    obtain ⟨pq,lq⟩ := s.primes q mq
    exact ⟨pq,by split <;> omega⟩
  · have E := s.eqn
    rw [← mul_prod_erase S (fun q => q+1) hp, ← mul_prod_erase S (fun q => q) hp] at E
    apply Nat.eq_of_mul_eq_mul_left pp.pos
    conv at E =>
      lhs
      rw [← Nat.mul_div_cancel' dv]
    linear_combination E

lemma force_sound {f : ℕ} (s : State a n l rs S) (disj : ∀ q ∈ S, q ∉ used)
    (ok : force f n l rs used = true) : False := by
  induction f generalizing n l rs S used with
  | zero => simp [force] at ok
  | succ f ih =>
    rw [force] at ok
    simp only [s.unblocked, Bool.or_false, Bool.or_eq_true, Bool.and_eq_true,
      decide_eq_true_eq] at ok
    rcases ok with ((bad | leaf) | ⟨⟨prime,ne,dv⟩,next⟩)
    · exact (not_le.mpr s.less) bad
    · exact checked (n,l,rs) leaf s
    have pp := primeTest_sound prime
    by_cases m : pick n ∈ rs
    · rw [if_pos m] at next
      exact ih (cancel s pp dv m) disj next
    · obtain ⟨hp,t⟩ := forced s pp ne dv m
      rw [if_neg m] at next
      simp only [Bool.or_eq_true,decide_eq_true_eq] at next
      have recOk := next.resolve_left (disj _ hp)
      apply ih t _ recOk
      intro q hq h
      obtain ⟨diff,mq⟩ := mem_erase.mp hq
      exact (List.mem_cons.mp h).elim diff (disj q mq)

def test (z : ℕ) : Bool :=
  decide (z < 3 ∨ z = 5) || composite z ||
    force 12 ((z^2+1)/2) 3 [z,z] [z]

set_option maxRecDepth 6000 in
set_option maxHeartbeats 12000000 in
theorem allChecked : (List.range 1269).all test = true := by decide +kernel

end ForcedFactors

section Start

lemma eliminate {n z : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (lt : z < 1269) (ne : z ≠ 5)
    (hr : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z)
    (he : n.factorization z = 2) (ha : 50 ≤ padicValNat 2 n) : False := by
  obtain ⟨pz,ne2,dz⟩ := (hr z).mpr rfl
  have zl : 3 ≤ z := lt_of_le_of_ne pz.two_le ne2.symm
  have ok := List.all_eq_true.mp allChecked z (List.mem_range.mpr lt)
  simp only [test,not_composite pz,Bool.or_false,Bool.or_eq_true,decide_eq_true_eq] at ok
  have cert := ok.resolve_left (by omega)
  have nz := hn.2.ne'
  have h2 : 2 ∈ n.primeFactors := by
    exact Nat.mem_primeFactors.mpr ⟨Nat.prime_two,
      (dvd_pow_self 2 (show padicValNat 2 n ≠ 0 by omega)).trans pow_padicValNat_dvd,nz⟩
  have hz : z ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨pz,(dvd_pow_self z two_ne_zero).trans dz,nz⟩
  let P := (n.primeFactors.erase 2).erase z
  have facts (p : ℕ) (hp : p ∈ P) : p.Prime ∧ 3 ≤ p ∧ p ≠ z ∧ n.factorization p = 1 := by
    obtain ⟨diff,h⟩ := mem_erase.mp hp
    obtain ⟨diff2,hp'⟩ := mem_erase.mp h
    obtain ⟨pp,dv,-⟩ := Nat.mem_primeFactors.mp hp'
    have pos := pp.factorization_pos_of_dvd nz dv
    refine ⟨pp,lt_of_le_of_ne pp.two_le diff2.symm,diff,?_⟩
    by_contra! bad
    exact diff ((hr p).mp ⟨pp,diff2,(pp.pow_dvd_iff_le_factorization nz).mpr (by omega)⟩)
  have hz' : z ∈ n.primeFactors.erase 2 := mem_erase.mpr ⟨ne2,hz⟩
  have E := OMA.Helpers.upn1052_formula n hn
  have F := Nat.prod_primeFactors_pow_factorization nz
  rw [← mul_prod_erase _ _ h2, ← mul_prod_erase _ _ hz', he,
      Nat.factorization_def n Nat.prime_two] at E F
  have e1 : (∏ p ∈ P, (1+p ^ n.factorization p)) = ∏ p ∈ P, (p+1) :=
    prod_congr rfl fun p hp => by rw [(facts p hp).2.2.2,pow_one,add_comm]
  have e2 : (∏ p ∈ P, p ^ n.factorization p) = ∏ p ∈ P, p :=
    prod_congr rfl fun p hp => by rw [(facts p hp).2.2.2,pow_one]
  rw [e1] at E
  rw [e2] at F
  have odd : Odd (z^2) := (pz.eq_two_or_odd'.resolve_left ne2).pow
  have even : 2 ∣ z^2+1 := by have := Nat.odd_iff.mp odd; omega
  refine force_sound (S := P) (a := padicValNat 2 n) ?_ ?_ cert
  · refine ⟨ha,by decide,?_,fun p hp => ⟨(facts p hp).1,(facts p hp).2.1⟩,?_⟩
    · simpa using pz
    · simp only [List.prod_cons,List.prod_nil,mul_one]
      apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
      rw [← mul_assoc,← mul_assoc, mul_comm 2 (2 ^ padicValNat 2 n + 1),
        mul_assoc (2 ^ padicValNat 2 n + 1),Nat.mul_div_cancel' even]
      linear_combination E + 2*F
  · intro p hp
    simpa using (facts p hp).2.2.1

end Start

end OtherSquares

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R49_H2_R1_H4_R1_H1_R1.H2 := by
  unfold OMA.R_Erdos1052_erdos_1052_R49_H2_R1_H4_R1_H1_R1.H2
  apply (Set.finite_Iic (2 ^ ((50 + 2) * 2 ^ (50 + 2)) / 2 ^ (50 + 3) : ℕ)).subset
  rintro n ⟨hn,z,lt,hr,hz,ne⟩
  apply OMA.Helpers.unitaryPerfect_le 50 hn
  by_contra! large
  exact OtherSquares.eliminate hn lt ne hr hz large.le
