import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R5_H1_R3
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Order.WellQuasiOrder
import Mathlib.Data.Nat.Nth

-- Credit: @longvvy

/-!
For odd a, a prime q dividing 2^a+1 is 1 or 3 modulo 8. Except for 3,
its successor has an odd prime divisor. Thus a member of S dividing the
seed costs at least two odd factors on the left, one in the seed and
one in its successor. On the right it pays for just one. This bounds
the length in terms of the core and the number of nonseed primes.

The core separation follows the R2.H2.R12 normalization of @ubuwaits.
The quadratic residue argument follows prime_classes in
R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.R2. For the bounded length
argument we use the Dickson method of proofs/Erdos1052.erdos_1052.R2.H2.R12.H1.R2.H2.lean,
comparing the two balances directly over the natural numbers.
-/

namespace OddSeedBound

open ArithmeticFunction
open scoped ArithmeticFunction.Omega

private def weight (n : ℕ) : ℕ := Ω (ordCompl[2] n)

private lemma weight_mul {x y : ℕ} (hx : x ≠ 0) (hy : y ≠ 0) :
    weight (x * y) = weight x + weight y := by
  unfold weight
  rw [Nat.ordCompl_mul, cardFactors_mul (Nat.ordCompl_pos 2 hx).ne'
    (Nat.ordCompl_pos 2 hy).ne']

private lemma weight_prod (S : Finset ℕ) (f : ℕ → ℕ) (h : ∀ q ∈ S, f q ≠ 0) :
    weight (∏ q ∈ S, f q) = ∑ q ∈ S, weight (f q) := by
  induction S using Finset.induction_on with
  | empty => simp [weight]
  | @insert q S hq ih =>
    have hs : ∀ r ∈ S, f r ≠ 0 := fun r hr => h r (Finset.mem_insert_of_mem hr)
    rw [Finset.prod_insert hq, Finset.sum_insert hq,
      weight_mul (h q (Finset.mem_insert_self ..)) (Finset.prod_ne_zero_iff.mpr hs), ih hs]

private lemma weight_odd {x : ℕ} (hx : ¬ 2 ∣ x) : weight x = Ω x := by
  unfold weight
  rw [(Nat.ordCompl_eq_self_iff_zero_or_not_dvd _ Nat.prime_two).mpr (Or.inr hx)]

private lemma shift_cost {a q : ℕ} (ha : Odd a) (hq : q.Prime) (h2 : q ≠ 2)
    (h3 : q ≠ 3) (hd : q ∣ 2 ^ a + 1) : 1 ≤ weight (1 + q) := by
  have hm : q % 8 = 1 ∨ q % 8 = 3 := by
    let : Fact q.Prime := ⟨hq⟩
    apply (ZMod.exists_sq_eq_neg_two_iff h2).mp
    obtain ⟨k, hk⟩ := ha
    have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hd
    push_cast at hz
    rw [hk, pow_succ] at hz
    refine ⟨(2 : ZMod q) ^ k * 2, ?_⟩
    rw [mul_comm 2 k, pow_mul] at hz
    linear_combination -2 * hz
  have hq' := hq.two_le
  have hn : ordCompl[2] (1 + q) ≠ 1 := by
    intro h
    have he := Nat.ordProj_mul_ordCompl_eq_self (1 + q) 2
    rw [h, mul_one] at he
    have hk : 3 ≤ (1 + q).factorization 2 := by
      by_contra! hlt
      have hle := Nat.pow_le_pow_right (by decide : 0 < 2) (show (1+q).factorization 2 ≤ 2 by omega)
      omega
    have hd8 : 8 ∣ 1 + q := (pow_dvd_pow (2 : ℕ) hk).trans (dvd_of_eq he)
    omega
  have hp := Nat.ordCompl_pos 2 (show 1 + q ≠ 0 by omega)
  exact cardFactors_pos_iff_one_lt.mpr (show 1 < ordCompl[2] (1 + q) by omega)

private lemma length_bound {a c C L : ℕ} (ha : Odd a) (hc : Odd c) (hC : 0 < C)
    (S : Finset ℕ) (hs : ∀ q ∈ S, q.Prime ∧ ¬ q ∣ 2 ^ a * c)
    (bal : (2 ^ a + 1) * C * (∏ q ∈ S, (1 + q)) = 2 ^ (a+1) * (c * ∏ q ∈ S, q))
    (hl : (S.filter (fun q => ¬ q ∣ 2 ^ a + 1)).card ≤ L) :
    S.card ≤ Ω c + 2 * L + 1 := by
  let T := S.filter (fun q => q ∣ 2 ^ a + 1)
  have hd : 2 ∣ 2 ^ a := dvd_pow_self 2 ha.pos.ne'
  have hodd : ¬ 2 ∣ 2 ^ a + 1 := by omega
  have htwo (q) (hq : q ∈ S) : q ≠ 2 := by
    rintro rfl
    exact (hs 2 hq).2 (dvd_mul_of_dvd_left hd c)
  have seed : T.card ≤ weight (2 ^ a + 1) := by
    rw [weight_odd hodd, cardFactors_apply]
    have sub : T ⊆ (2 ^ a + 1 : ℕ).primeFactors := by
      intro q hq
      obtain ⟨hS, hq'⟩ := Finset.mem_filter.mp hq
      exact Nat.mem_primeFactors.mpr ⟨(hs q hS).1, hq', by positivity⟩
    exact (Finset.card_le_card sub).trans (List.toFinset_card_le _)
  have shifts : (T.erase 3).card ≤ ∑ q ∈ S, weight (1 + q) := by
    calc
      _ = ∑ _q ∈ T.erase 3, (1 : ℕ) := by simp
      _ ≤ ∑ q ∈ T.erase 3, weight (1 + q) := by
        refine Finset.sum_le_sum fun q hq => ?_
        obtain ⟨h3, ht⟩ := Finset.mem_erase.mp hq
        obtain ⟨hS, hq'⟩ := Finset.mem_filter.mp ht
        exact shift_cost ha (hs q hS).1 (htwo q hS) h3 hq'
      _ ≤ _ := Finset.sum_le_sum_of_subset ((Finset.erase_subset ..).trans
        (Finset.filter_subset _ _))
  have hprod : ∏ q ∈ S, q ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun q hq => (hs q hq).1.ne_zero
  have hshift : ∏ q ∈ S, (1 + q) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun _ _ => by positivity
  have hw := congrArg weight bal
  rw [weight_mul (by positivity) hshift, weight_mul (by positivity) hC.ne',
    weight_mul (by positivity) (mul_ne_zero hc.pos.ne' hprod), weight_mul hc.pos.ne' hprod,
    weight_prod S (fun q => 1 + q) (fun _ _ => by positivity),
    weight_prod S (fun q => q) (fun q hq => (hs q hq).1.ne_zero)] at hw
  have hw2 : weight (2 ^ (a+1)) = 0 := by
    unfold weight
    rw [Nat.ordCompl_self_pow Nat.prime_two, cardFactors_one]
  have hsum : (∑ q ∈ S, weight q) = S.card := by
    calc
      _ = ∑ _q ∈ S, (1 : ℕ) := by
        refine Finset.sum_congr rfl fun q hq => ?_
        rw [weight_odd (fun h => htwo q hq ((Nat.prime_dvd_prime_iff_eq
          Nat.prime_two (hs q hq).1).mp h).symm), cardFactors_apply_prime (hs q hq).1]
      _ = _ := by simp
  rw [hw2, weight_odd (show ¬ 2 ∣ c by obtain ⟨k, hk⟩ := hc; omega), hsum] at hw
  have ht : T.card + (S.filter (fun q => ¬ q ∣ 2 ^ a + 1)).card = S.card :=
    Finset.card_filter_add_card_filter_not (fun q => q ∣ 2 ^ a + 1)
  have herase : T.card ≤ (T.erase 3).card + 1 := by
    by_cases h : 3 ∈ T
    · exact (Finset.card_erase_add_one h).symm.le
    · rw [Finset.erase_eq_of_notMem h]; omega
  omega

private lemma split_core {a c : ℕ} (ha : 0 < a) (hc : Odd c) :
    (∏ q ∈ (2 ^ a * c).primeFactors, (1 + q ^ (2 ^ a * c).factorization q)) =
      (2 ^ a + 1) * ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q) := by
  have hn : ¬ 2 ∣ c := by obtain ⟨k, hk⟩ := hc; omega
  have hout : 2 ∉ c.primeFactors := fun h => hn (Nat.dvd_of_mem_primeFactors h)
  have hz := (Nat.two_pow_pos a).ne'
  have hf (q : ℕ) : (2 ^ a * c).factorization q =
      (if 2 = q then a else 0) + c.factorization q := by
    rw [Nat.factorization_mul hz hc.pos.ne', Nat.prime_two.factorization_pow]
    simp [Finsupp.single_apply, eq_comm]
  rw [Nat.primeFactors_mul hz hc.pos.ne', Nat.primeFactors_prime_pow ha.ne' Nat.prime_two,
    Finset.singleton_union, Finset.prod_insert hout, hf]
  simp only [if_true, Nat.factorization_eq_zero_of_not_dvd hn, add_zero, Nat.add_comm 1 (2 ^ a)]
  congr 1
  refine Finset.prod_congr rfl fun q hq => ?_
  have hne : 2 ≠ q := fun h => hout (h.symm ▸ hq)
  rw [hf, if_neg hne, zero_add]

/-- At fixed length, coordinatewise larger primes lower the shifted ratio,
while increasing the exponent strictly lowers the binary ratio. -/
private lemma fixed_length (c C k : ℕ) (hC : 0 < C) :
    {a : ℕ | ∃ v : Fin k → ℕ, (∀ i, 0 < v i) ∧
      (2 ^ a + 1) * C * (∏ i, (1 + v i)) = 2 ^ (a+1) * (c * ∏ i, v i)}.Finite := by
  classical
  let P := fun a : ℕ => ∃ v : Fin k → ℕ, (∀ i, 0 < v i) ∧
      (2 ^ a + 1) * C * (∏ i, (1 + v i)) = 2 ^ (a+1) * (c * ∏ i, v i)
  by_contra hinf
  change (Set.ofPred P).Infinite at hinf
  let a := Nat.nth P
  have ha : StrictMono a := Nat.nth_strictMono hinf
  have hx (j : ℕ) : P (a j) := Nat.nth_mem_of_infinite hinf j
  choose v hv he using hx
  obtain ⟨i, j, hij, hle⟩ := wellQuasiOrdered_le v
  let x : ℕ → ℕ := fun n => 2 ^ a n
  let U := fun n => ∏ t, (1 + v n t)
  let V := fun n => ∏ t, v n t
  have step (n) : (x n + 1) * C * U n = x n * 2 * (c * V n) := by
    simpa only [pow_succ] using he n
  have ratios : U j * V i ≤ U i * V j := by
    dsimp only [U, V]
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod (fun _ _ => Nat.zero_le _) fun t _ => ?_
    have ht : v i t ≤ v j t := hle t
    nlinarith
  have xp : x i < x j := Nat.pow_lt_pow_right (by decide : 1 < 2) (ha hij)
  have uv : 0 < U i * V j := Nat.mul_pos
    (Finset.prod_pos fun _ _ => by positivity) (Finset.prod_pos fun t _ => hv j t)
  have strict : (x j + 1) * x i < (x i + 1) * x j := by nlinarith
  have bad : (x j + 1) * C * U j * (x i * V i) < (x i + 1) * C * U i * (x j * V j) := by
    calc
      _ = ((x j + 1) * x i * C) * (U j * V i) := by ac_rfl
      _ ≤ ((x j + 1) * x i * C) * (U i * V j) := Nat.mul_le_mul_left _ ratios
      _ < ((x i + 1) * x j * C) * (U i * V j) :=
        Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right strict hC) uv
      _ = _ := by ac_rfl
  rw [step j, step i] at bad
  exact bad.ne (by ac_rfl)

end OddSeedBound

open OddSeedBound ArithmeticFunction
open scoped ArithmeticFunction.Omega

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R5_H1_R3.H1 := by
  classical
  intro c hc L
  let C := ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)
  have hC : 0 < C := Finset.prod_pos fun q _ => by positivity
  let K := Ω c + 2 * L + 1
  have finite := Set.finite_iUnion (fun k : Fin (K+1) => fixed_length c C k.val hC)
  obtain ⟨A, hA⟩ := finite.bddAbove
  refine ⟨A, ?_⟩
  intro a S
  dsimp only
  intro hs he ha hl
  rw [split_core ha.pos hc] at he
  have bal : (2 ^ a + 1) * C * (∏ q ∈ S, (1 + q)) = 2 ^ (a+1) * (c * ∏ q ∈ S, q) := by
    dsimp only [C]
    rw [pow_succ, he]
    ac_rfl
  have hk : S.card ≤ K := length_bound ha hc hC S hs bal hl
  apply hA
  apply Set.mem_iUnion.mpr
  let e := (Fintype.equivFinOfCardEq (show Fintype.card S = S.card by simp)).symm
  have prod (f : ℕ → ℕ) : (∏ i, f (e i)) = ∏ p ∈ S, f p :=
    (Fintype.prod_equiv e _ _ (fun _ => rfl)).trans (Finset.prod_finset_coe f S)
  refine ⟨⟨S.card, Nat.lt_succ_of_le hk⟩, fun i => e i, fun i => (hs _ (e i).2).1.pos, ?_⟩
  simpa only [prod (fun q => 1 + q), prod (fun q => q)] using bal
