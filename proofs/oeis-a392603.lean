import OMAStatements.S_oeis_a392603
import Mathlib

namespace OMA.Aux162
open OMA.S_oeis_a392603 Finset

theorem pf_succ (i : ℕ) : primorialFirst (i+1) = primorialFirst i * Nat.nth Nat.Prime i := by
  simp [primorialFirst, Finset.prod_range_succ]

theorem pf_pos (i : ℕ) : 0 < primorialFirst i :=
  Finset.prod_pos fun j _ => (Nat.prime_nth_prime j).pos

theorem pf_dvd {i j : ℕ} (h : i ≤ j) : primorialFirst i ∣ primorialFirst j :=
  Finset.prod_dvd_prod_of_subset _ _ _ (by intro x; simp; omega)

theorem pow_le_pf (i : ℕ) : 2 ^ i ≤ primorialFirst i := by
  induction i with
  | zero => simp [primorialFirst]
  | succ i ih => rw [pf_succ, pow_succ]; exact Nat.mul_le_mul ih (Nat.prime_nth_prime i).two_le

theorem lt_pf (i : ℕ) : i < primorialFirst i := lt_of_lt_of_le Nat.lt_two_pow_self (pow_le_pf i)

theorem sum_range_lt (i : ℕ) : ∑ j ∈ range i, primorialFirst j < primorialFirst i := by
  induction i with
  | zero => simp [primorialFirst]
  | succ i ih =>
    rw [Finset.sum_range_succ, pf_succ]
    have := (Nat.prime_nth_prime i).two_le
    nlinarith [pf_pos i]

theorem digit_sum (I : Finset ℕ) (i : ℕ) :
    primorialDigit (∑ j ∈ I, primorialFirst j) i = if i ∈ I then 1 else 0 := by
  have hsplit : ∀ j, primorialFirst j = (if j < i then primorialFirst j else 0) +
      (if j = i then primorialFirst j else 0) + (if i < j then primorialFirst j else 0) := by
    intro j
    rcases lt_trichotomy j i with h | h | h
    · simp [h, h.ne, not_lt.2 h.le]
    · simp [h]
    · simp [h, h.ne', not_lt.2 h.le]
  rw [Finset.sum_congr rfl (fun j _ => hsplit j), Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_ite_eq']
  set A := ∑ j ∈ I, (if j < i then primorialFirst j else 0) with hA
  have hAlt : A < primorialFirst i := by
    calc A ≤ ∑ j ∈ range i, primorialFirst j := by
          rw [hA, ← Finset.sum_filter]
          apply Finset.sum_le_sum_of_subset
          intro j; simp
      _ < _ := sum_range_lt i
  have hB : primorialFirst (i+1) ∣ ∑ j ∈ I, (if i < j then primorialFirst j else 0) := by
    apply Finset.dvd_sum
    intro j _
    split_ifs with h
    · exact pf_dvd h
    · exact dvd_zero _
  obtain ⟨m, hm⟩ := hB
  rw [hm, pf_succ]
  have hp := (Nat.prime_nth_prime i).two_le
  have key : A + (if i ∈ I then primorialFirst i else 0) + primorialFirst i * Nat.nth Nat.Prime i * m
      = A + primorialFirst i * ((if i ∈ I then 1 else 0) + Nat.nth Nat.Prime i * m) := by
    split_ifs <;> ring
  unfold primorialDigit
  rw [key, Nat.add_mul_div_left _ _ (pf_pos i), Nat.div_eq_of_lt hAlt, zero_add,
    Nat.add_mul_mod_self_left]
  split_ifs
  · exact Nat.mod_eq_of_lt (by omega)
  · simp

theorem mem_bound (I : Finset ℕ) (i : ℕ) (hi : i ∈ I) : i < ∑ j ∈ I, primorialFirst j + 1 := by
  have := Finset.single_le_sum (fun j _ => Nat.zero_le (primorialFirst j)) hi
  have := lt_pf i
  omega

theorem A276086_sum (I : Finset ℕ) :
    A276086 (∑ j ∈ I, primorialFirst j) = ∏ i ∈ I, Nat.nth Nat.Prime i := by
  have hsub : I ⊆ range (∑ j ∈ I, primorialFirst j + 1) := by
    intro i hi
    rw [Finset.mem_range]
    exact mem_bound I i hi
  unfold A276086
  rw [Finset.prod_congr rfl (fun i _ => show Nat.nth Nat.Prime i ^
      primorialDigit (∑ j ∈ I, primorialFirst j) i = if i ∈ I then Nat.nth Nat.Prime i else 1 by
        rw [digit_sum]; split_ifs <;> simp)]
  rw [Finset.prod_ite_mem, Finset.inter_eq_right.2 hsub]

theorem count_sum (I : Finset ℕ) : nonzeroDigitCount (∑ j ∈ I, primorialFirst j) = I.card := by
  unfold nonzeroDigitCount
  congr 1
  ext i
  simp only [Finset.mem_filter, digit_sum, Finset.mem_range]
  constructor
  · rintro ⟨_, h⟩
    by_contra hi
    simp [hi] at h
  · intro hi
    exact ⟨mem_bound I i hi, by simp [hi]⟩

theorem max_sum (I : Finset ℕ) : maxDigit (∑ j ∈ I, primorialFirst j) < 2 := by
  unfold maxDigit
  have : (range (∑ j ∈ I, primorialFirst j + 1)).sup
      (fun i => primorialDigit (∑ j ∈ I, primorialFirst j) i) ≤ 1 :=
    Finset.sup_le fun i _ => by rw [digit_sum]; split_ifs <;> simp
  omega

theorem A276086_bdd (m L : ℕ) (h : m < primorialFirst L) :
    A276086 m = ∏ i ∈ range L, Nat.nth Nat.Prime i ^ primorialDigit m i := by
  have hz : ∀ i, (L ≤ i ∨ m < i) → primorialDigit m i = 0 := by
    intro i hi
    unfold primorialDigit
    have : m < primorialFirst i := by
      rcases hi with hi | hi
      · exact lt_of_lt_of_le h (Nat.le_of_dvd (pf_pos i) (pf_dvd hi))
      · exact lt_trans hi (lt_pf i)
    rw [Nat.div_eq_of_lt this]
    simp
  unfold A276086
  calc ∏ i ∈ range (m+1), Nat.nth Nat.Prime i ^ primorialDigit m i
      = ∏ i ∈ range (max (m+1) L), Nat.nth Nat.Prime i ^ primorialDigit m i := by
        apply Finset.prod_subset
        · intro x; simp; omega
        · intro i hi hni
          simp at hi hni
          rw [hz i (by omega), pow_zero]
    _ = ∏ i ∈ range L, Nat.nth Nat.Prime i ^ primorialDigit m i := by
        symm
        apply Finset.prod_subset
        · intro x; simp; omega
        · intro i hi hni
          simp at hi hni
          rw [hz i (by omega), pow_zero]

theorem ppfree (L : ℕ) (E : ℕ → ℕ) (hE : ∀ i < L, E i < Nat.nth Nat.Prime i) :
    IsPpFree (∏ i ∈ range L, Nat.nth Nat.Prime i ^ E i) := by
  have hne : ∀ i ∈ range L, Nat.nth Nat.Prime i ^ E i ≠ 0 :=
    fun i _ => pow_ne_zero _ (Nat.prime_nth_prime i).ne_zero
  have hN : (∏ i ∈ range L, Nat.nth Nat.Prime i ^ E i) ≠ 0 := Finset.prod_ne_zero_iff.2 hne
  refine ⟨Nat.pos_of_ne_zero hN, fun p _ hp hdvd => ?_⟩
  rw [hp.pow_dvd_iff_le_factorization hN, Nat.factorization_prod hne, Finset.sum_apply'] at hdvd
  simp only [(Nat.prime_nth_prime _).factorization_pow] at hdvd
  by_cases hex : ∃ i ∈ range L, Nat.nth Nat.Prime i = p
  · obtain ⟨i, hi, hip⟩ := hex
    rw [Finset.sum_eq_single i] at hdvd
    · rw [hip, Finsupp.single_eq_same] at hdvd
      have := hE i (Finset.mem_range.1 hi)
      omega
    · intro j _ hji
      have : Nat.nth Nat.Prime j ≠ p := by
        rw [← hip]
        intro h
        exact hji (Nat.nth_injective Nat.infinite_setOfPred_prime h)
      simp [this]
    · intro h; exact absurd hi h
  · push Not at hex
    rw [Finset.sum_eq_zero] at hdvd
    · have := hp.two_le
      omega
    · intro i hi
      simp [hex i hi]

end OMA.Aux162
namespace OMA.Aux162
open OMA.S_oeis_a392603 Finset

theorem prime_Q : Nat.Prime 133515051217 := by
  apply lucas_primality 133515051217 10
  · reduce_mod_char
  · intro q hq hqd
    have h : (133515051217 - 1 : ℕ) = 2 ^ 4 * 3 * 31 ^ 2 * 2894447 := by norm_num
    have h7 : Nat.Prime 2894447 := by norm_num
    rw [h] at hqd
    have key : q = 2 ∨ q = 3 ∨ q = 31 ∨ q = 2894447 := by
      rcases (Nat.Prime.dvd_mul hq).1 hqd with h1 | h1
      · rcases (Nat.Prime.dvd_mul hq).1 h1 with h2 | h2
        · rcases (Nat.Prime.dvd_mul hq).1 h2 with h3 | h3
          · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).1 (hq.dvd_of_dvd_pow h3))
          · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).1 h3))
        · exact Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq (by norm_num)).1
            (hq.dvd_of_dvd_pow h2))))
      · exact Or.inr (Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hq h7).1 h1)))
    rcases key with rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

theorem prime_s : Nat.Prime 488665087454221 := by
  apply lucas_primality 488665087454221 6
  · reduce_mod_char
  · intro q hq hqd
    have h : (488665087454221 - 1 : ℕ) = 2 ^ 2 * 3 * 5 * 61 * 133515051217 := by norm_num
    rw [h] at hqd
    have key : q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 61 ∨ q = 133515051217 := by
      rcases (Nat.Prime.dvd_mul hq).1 hqd with h1 | h1
      · rcases (Nat.Prime.dvd_mul hq).1 h1 with h2 | h2
        · rcases (Nat.Prime.dvd_mul hq).1 h2 with h3 | h3
          · rcases (Nat.Prime.dvd_mul hq).1 h3 with h4 | h4
            · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).1 (hq.dvd_of_dvd_pow h4))
            · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).1 h4))
          · exact Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_five).1 h3)))
        · exact Or.inr (Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq (by norm_num)).1 h2))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hq prime_Q).1 h1))))
    rcases key with rfl | rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

def pl (i : ℕ) : ℕ := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59].getD i 0

theorem nth_pl : ∀ i < 17, Nat.nth Nat.Prime i = pl i := by
  intro i hi
  have hc : ∀ i < 17, Nat.count Nat.Prime (pl i) = i := by decide
  have hp : (pl i).Prime := by interval_cases i <;> norm_num [pl]
  calc Nat.nth Nat.Prime i = Nat.nth Nat.Prime (Nat.count Nat.Prime (pl i)) := by rw [hc i hi]
    _ = pl i := Nat.nth_count hp

theorem pf_pl (i : ℕ) (hi : i ≤ 17) : primorialFirst i = ∏ j ∈ range i, pl j := by
  unfold primorialFirst
  exact Finset.prod_congr rfl fun j hj => nth_pl j (by simp at hj; omega)

theorem memS (q : ℕ) (hq : q.Prime) (hd : q ∣ 2 * 3 * 41 * 911 * 488665087454221) :
    q ∈ ({2, 3, 41, 911, 488665087454221} : Finset ℕ) := by
  simp only [Finset.mem_insert, Finset.mem_singleton]
  rcases (Nat.Prime.dvd_mul hq).1 hd with h1 | h1
  · rcases (Nat.Prime.dvd_mul hq).1 h1 with h2 | h2
    · rcases (Nat.Prime.dvd_mul hq).1 h2 with h3 | h3
      · rcases (Nat.Prime.dvd_mul hq).1 h3 with h4 | h4
        · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).1 h4)
        · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).1 h4))
      · exact Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq (by norm_num)).1 h3)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq (by norm_num)).1 h2))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hq prime_s).1 h1))))

theorem primeS : ∀ x ∈ ({2, 3, 41, 911, 488665087454221} : Finset ℕ), x.Prime := by
  intro x hx
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_s

theorem A349394_prime (p : ℕ) (hp : p.Prime) : A349394 p = 1 := by
  unfold A349394
  rw [hp.factorization]
  simp

theorem A349394_other (d : ℕ) (hd : d ∣ 2 * 3 * 41 * 911 * 488665087454221)
    (hdS : d ∉ ({2, 3, 41, 911, 488665087454221} : Finset ℕ)) : A349394 d = 0 := by
  unfold A349394
  rw [if_neg]
  intro hcard
  obtain ⟨p, hp⟩ := Finset.card_eq_one.1 hcard
  have hd0 : d ≠ 0 := by rintro rfl; norm_num at hd
  have hpmem : p ∈ d.factorization.support := by rw [hp]; simp
  have hpf : p ∈ d.primeFactors := by rwa [Nat.support_factorization] at hpmem
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors hpf
  have hsingle := (Finsupp.support_eq_singleton.1 hp).2
  have hdeq := Nat.eq_pow_of_factorization_eq_single hd0 hsingle
  have he : d.factorization p ≠ 0 := Finsupp.mem_support_iff.1 hpmem
  have hpS := memS p hpp (dvd_trans (Nat.dvd_of_mem_primeFactors hpf) hd)
  by_cases h1 : d.factorization p = 1
  · rw [h1, pow_one] at hdeq
    exact hdS (hdeq ▸ hpS)
  · have h2 : p ^ 2 ∣ 2 * 3 * 41 * 911 * 488665087454221 := by
      refine dvd_trans ?_ hd
      nth_rewrite 1 [hdeq]
      exact Nat.pow_dvd_pow p (by omega)
    have hno : ∀ x ∈ ({2, 3, 41, 911, 488665087454221} : Finset ℕ),
        ¬ x ^ 2 ∣ 2 * 3 * 41 * 911 * 488665087454221 := by decide
    exact hno p hpS h2

end OMA.Aux162
namespace OMA.Aux162
open OMA.S_oeis_a392603 Finset

theorem A380459_eq : A380459 (2 * 3 * 41 * 911 * 488665087454221) =
    ∏ x ∈ ({2, 3, 41, 911, 488665087454221} : Finset ℕ),
      A276086 (2 * 3 * 41 * 911 * 488665087454221 / x) := by
  unfold A380459
  rw [Finset.prod_congr rfl (fun x hx => show A276086 (2 * 3 * 41 * 911 * 488665087454221 / x) =
      A276086 (2 * 3 * 41 * 911 * 488665087454221 / x) ^ A349394 x by
        rw [A349394_prime x (primeS x hx), pow_one])]
  symm
  apply Finset.prod_subset
  · intro x hx
    rw [Nat.mem_divisors]
    refine ⟨?_, by norm_num⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num
  · intro d hd hdS
    rw [A349394_other d (Nat.dvd_of_mem_divisors hd) hdS, pow_zero]

theorem check : ∀ i < 17, ∑ x ∈ ({2, 3, 41, 911, 488665087454221} : Finset ℕ),
    (2 * 3 * 41 * 911 * 488665087454221 / x / ∏ j ∈ range i, pl j) % pl i < pl i := by
  decide

theorem bound : ∀ x ∈ ({2, 3, 41, 911, 488665087454221} : Finset ℕ),
    2 * 3 * 41 * 911 * 488665087454221 / x < ∏ j ∈ range 17, pl j := by
  decide

theorem ppS : IsPpFree (A380459 (2 * 3 * 41 * 911 * 488665087454221)) := by
  rw [A380459_eq]
  rw [Finset.prod_congr rfl (fun x hx => A276086_bdd _ 17 (by rw [pf_pl 17 le_rfl]; exact bound x hx))]
  rw [Finset.prod_comm]
  simp only [Finset.prod_pow_eq_pow_sum]
  apply ppfree
  intro i hi
  rw [nth_pl i hi]
  unfold primorialDigit
  rw [pf_pl i (by omega), nth_pl i hi]
  exact check i hi

theorem injS : Set.InjOn (Nat.count Nat.Prime)
    (↑({2, 3, 41, 911, 488665087454221} : Finset ℕ) : Set ℕ) := by
  intro x hx y hy hxy
  rw [← Nat.nth_count (primeS x hx), ← Nat.nth_count (primeS y hy), hxy]

end OMA.Aux162

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a392603.main) := by
  intro h
  let S : Finset ℕ := {2, 3, 41, 911, 488665087454221}
  let I : Finset ℕ := S.image (Nat.count Nat.Prime)
  have hcard : I.card = 5 := by
    rw [Finset.card_image_of_injOn OMA.Aux162.injS]
    decide
  have hprod : ∏ i ∈ I, Nat.nth Nat.Prime i = 2 * 3 * 41 * 911 * 488665087454221 := by
    rw [Finset.prod_image OMA.Aux162.injS]
    rw [Finset.prod_congr rfl (fun x hx => Nat.nth_count (OMA.Aux162.primeS x hx))]
    decide
  have hk := h (∑ j ∈ I, OMA.S_oeis_a392603.primorialFirst j)
    ⟨OMA.Aux162.max_sum I, by
      rw [OMA.Aux162.A276086_sum, hprod]
      unfold OMA.S_oeis_a392603.A380467
      rw [if_pos OMA.Aux162.ppS]⟩
  rw [OMA.Aux162.count_sum, hcard] at hk
  omega
