import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R5
import Mathlib

/-!
# Positive Reciprocal Mass of Exceptional Odd Prime Divisors (`Erdos1052.R3.H2.R5.H1`)

For a unitary perfect number `n` with `7 ≤ padicValNat 2 n`, let `E` be the set of odd prime
factors `q ≥ 5` with either `2 ≤ n.factorization q` or `q % 3 = 2`, and let `S₁` be the remaining
odd prime factors `p ≥ 7` (all satisfying `n.factorization p = 1` and `p % 6 = 1`).
Assuming `∑ q ∈ E, 1 / q ≤ 1 / 25`, every `q ∈ E` satisfies `29 ≤ q`. Applying Graham's
increasing-path bound on `S₁` with mod-6 tightened weights at `{7, 13, 31, 61, 127}`, splitting
roots into Mersenne roots and `E`-smooth non-Mersenne roots, and bounding the latter by a finite
rational Euler product gives
`2 = ∏ p ∈ n.primeFactors, (1 + 1 / p ^ v_p(n)) < 1.99 < 2`, a contradiction.
-/

open scoped Classical BigOperators
open Finset

namespace OMAProofR3H2R5H1

/- ### Section 1: Unitary divisor product formula -/

private lemma mem_udiv {n d : ℕ} :
    d ∈ filter (fun d => Nat.Coprime d (n / d)) n.divisors ↔
      d ∣ n ∧ n ≠ 0 ∧ d.Coprime (n / d) := by
  simp [and_assoc]

private lemma self_mem_udiv {n : ℕ} (hn : n ≠ 0) :
    n ∈ filter (fun d => Nat.Coprime d (n / d)) n.divisors := by
  rw [mem_udiv, Nat.div_self (Nat.pos_of_ne_zero hn)]
  exact ⟨dvd_rfl, hn, Nat.coprime_one_right n⟩

private lemma proper_eq_erase (n : ℕ) :
    Erdos1052.properUnitaryDivisors n =
      (filter (fun d => Nat.Coprime d (n / d)) n.divisors).erase n := by
  ext d
  simp only [Erdos1052.properUnitaryDivisors, mem_filter, mem_Ico, mem_erase,
    Nat.mem_divisors]
  constructor
  · rintro ⟨⟨h1, h2⟩, hd, hc⟩
    exact ⟨h2.ne, ⟨hd, by omega⟩, hc⟩
  · rintro ⟨hne, ⟨hd, hn⟩, hc⟩
    have hd0 : d ≠ 0 := by rintro rfl; exact hn (zero_dvd_iff.mp hd)
    exact ⟨⟨Nat.pos_of_ne_zero hd0,
      lt_of_le_of_ne (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd) hne⟩, hd, hc⟩

private lemma ppart_ne_zero {n : ℕ} {S : Finset ℕ} (hS : S ⊆ n.primeFactors) :
    ∏ p ∈ S, p ^ n.factorization p ≠ 0 :=
  prod_ne_zero_iff.mpr fun _p hp =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors (hS hp)).ne_zero

private lemma factorization_ppart {n : ℕ} {S : Finset ℕ} (hS : S ⊆ n.primeFactors) (q : ℕ) :
    (∏ p ∈ S, p ^ n.factorization p).factorization q =
      if q ∈ S then n.factorization q else 0 := by
  rw [Nat.factorization_prod (fun p hp =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors (hS hp)).ne_zero), Finsupp.finsetSum_apply]
  rw [sum_congr rfl (fun p hp => by
    rw [(Nat.prime_of_mem_primeFactors (hS hp)).factorization_pow, Finsupp.single_apply])]
  exact sum_ite_eq' S q _

private lemma primeFactors_ppart {n : ℕ} {S : Finset ℕ} (hS : S ⊆ n.primeFactors) :
    (∏ p ∈ S, p ^ n.factorization p).primeFactors = S := by
  ext q
  rw [← Nat.support_factorization, Finsupp.mem_support_iff, factorization_ppart hS]
  split_ifs with h
  · simp only [h, iff_true]
    exact Finsupp.mem_support_iff.mp (by rw [Nat.support_factorization]; exact hS h)
  · simp [h]

private lemma factorization_of_mem_udiv {n d : ℕ}
    (h : d ∈ filter (fun d => Nat.Coprime d (n / d)) n.divisors) (p : ℕ) :
    d.factorization p = if p ∈ d.primeFactors then n.factorization p else 0 := by
  obtain ⟨hd, hn, hc⟩ := mem_udiv.mp h
  have hd0 : d ≠ 0 := by rintro rfl; exact hn (zero_dvd_iff.mp hd)
  have hq : n / d ≠ 0 :=
    (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd) (Nat.pos_of_ne_zero hd0)).ne'
  have hmul : n = d * (n / d) := (Nat.mul_div_cancel' hd).symm
  split_ifs with hp
  · have hpp := Nat.prime_of_mem_primeFactors hp
    have hpd := Nat.dvd_of_mem_primeFactors hp
    have hnd : ¬ p ∣ n / d := fun h' => by
      have := Nat.dvd_gcd hpd h'
      rw [hc.gcd_eq_one] at this
      exact hpp.not_dvd_one this
    conv_rhs => rw [hmul]
    rw [Nat.factorization_mul hd0 hq, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hnd, add_zero]
  · by_contra h'
    exact hp (Nat.support_factorization d ▸ Finsupp.mem_support_iff.mpr h')

private lemma ppart_mem_udiv {n : ℕ} (hn : n ≠ 0) {S : Finset ℕ} (hS : S ⊆ n.primeFactors) :
    (∏ p ∈ S, p ^ n.factorization p) ∈
      filter (fun d => Nat.Coprime d (n / d)) n.divisors := by
  have h0 := ppart_ne_zero hS
  have hdvd : (∏ p ∈ S, p ^ n.factorization p) ∣ n := by
    rw [← Nat.factorization_le_iff_dvd h0 hn]
    intro q
    rw [factorization_ppart hS]
    split_ifs <;> simp
  refine mem_udiv.mpr ⟨hdvd, hn, Nat.coprime_of_dvd fun p hp h1 h2 => ?_⟩
  have hq : n / (∏ p ∈ S, p ^ n.factorization p) ≠ 0 :=
    (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdvd) (Nat.pos_of_ne_zero h0)).ne'
  have e1 := (hp.dvd_iff_one_le_factorization h0).mp h1
  have e2 := (hp.dvd_iff_one_le_factorization hq).mp h2
  rw [factorization_ppart hS] at e1
  rw [Nat.factorization_div hdvd, Finsupp.tsub_apply, factorization_ppart hS] at e2
  split_ifs at e1 e2 <;> omega

private lemma eq_ppart_of_mem_udiv {n d : ℕ}
    (h : d ∈ filter (fun d => Nat.Coprime d (n / d)) n.divisors) :
    d = ∏ p ∈ d.primeFactors, p ^ n.factorization p := by
  obtain ⟨hd, hn, -⟩ := mem_udiv.mp h
  have hd0 : d ≠ 0 := by rintro rfl; exact hn (zero_dvd_iff.mp hd)
  have hsub := Nat.primeFactors_mono hd hn
  exact Nat.eq_of_factorization_eq hd0 (ppart_ne_zero hsub) fun q => by
    rw [factorization_of_mem_udiv h, factorization_ppart hsub]

private lemma unitary_prod_eq_two_mul {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    0 < n ∧ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
  obtain ⟨hs, hpos⟩ := h
  refine ⟨hpos, ?_⟩
  have hsum : ∑ d ∈ filter (fun d => Nat.Coprime d (n / d)) n.divisors, d = 2 * n := by
    rw [← sum_erase_add _ _ (self_mem_udiv hpos.ne'), ← proper_eq_erase, hs]
    ring
  rw [← hsum, prod_one_add]
  symm
  exact sum_nbij' (fun d => d.primeFactors) (fun S => ∏ p ∈ S, p ^ n.factorization p)
    (fun d hd => mem_powerset.mpr (Nat.primeFactors_mono (mem_udiv.mp hd).1 hpos.ne'))
    (fun S hS => ppart_mem_udiv hpos.ne' (mem_powerset.mp hS))
    (fun d hd => (eq_ppart_of_mem_udiv hd).symm)
    (fun S hS => primeFactors_ppart (mem_powerset.mp hS))
    (fun d hd => eq_ppart_of_mem_udiv hd)

private lemma unitary_ratio_eq_two {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (1 + 1 / ((p : ℚ) ^ n.factorization p)) = 2 := by
  obtain ⟨hpos, hprod⟩ := unitary_prod_eq_two_mul h
  have hself : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n :=
    (eq_ppart_of_mem_udiv (self_mem_udiv hpos.ne')).symm
  have hprodQ : ∏ p ∈ n.primeFactors, ((1 : ℚ) + (p : ℚ) ^ n.factorization p) = 2 * (n : ℚ) := by
    exact_mod_cast hprod
  have hselfQ : ∏ p ∈ n.primeFactors, ((p : ℚ) ^ n.factorization p) = (n : ℚ) := by
    exact_mod_cast hself
  have hnQ : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
  have hmul : (∏ p ∈ n.primeFactors, (1 + 1 / ((p : ℚ) ^ n.factorization p))) *
      (∏ p ∈ n.primeFactors, ((p : ℚ) ^ n.factorization p)) =
      ∏ p ∈ n.primeFactors, ((1 : ℚ) + (p : ℚ) ^ n.factorization p) := by
    rw [← prod_mul_distrib]
    refine prod_congr rfl fun p hp => ?_
    have hp0 : ((p : ℚ) ^ n.factorization p) ≠ 0 :=
      pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero)
    field_simp [hp0]; ring
  rw [hselfQ, hprodQ] at hmul
  exact mul_right_cancel₀ hnQ hmul

/- ### Section 2: Rational product and finite-sum utilities -/

private lemma prod_one_add_le_inv_one_sub {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (a : ι → ℚ) (hnn : ∀ i ∈ s, 0 ≤ a i) (hsum : ∑ i ∈ s, a i < 1) :
    ∏ i ∈ s, (1 + a i) ≤ 1 / (1 - ∑ i ∈ s, a i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [sum_insert hx] at hsum ⊢
    rw [prod_insert hx]
    have hax : 0 ≤ a x := hnn x (mem_insert_self x s)
    have hnn' : ∀ i ∈ s, 0 ≤ a i := fun i hi => hnn i (mem_insert_of_mem hi)
    have hS0 : 0 ≤ ∑ i ∈ s, a i := sum_nonneg hnn'
    have hS1 : ∑ i ∈ s, a i < 1 := by linarith
    have hih := ih hnn' hS1
    calc
      (1 + a x) * ∏ i ∈ s, (1 + a i)
          ≤ (1 + a x) * (1 / (1 - ∑ i ∈ s, a i)) :=
            mul_le_mul_of_nonneg_left hih (by linarith)
      _ ≤ 1 / (1 - (a x + ∑ i ∈ s, a i)) := by
            rw [mul_one_div, div_le_div_iff₀ (by linarith) (by linarith)]
            nlinarith

private lemma sum_half_pow_same_parity (K : Finset ℕ) (hpos : ∀ k ∈ K, 1 ≤ k)
    (hpar : ∀ k1 ∈ K, ∀ k2 ∈ K, k1 % 2 = k2 % 2) :
    ∑ k ∈ K, (1 / 2 : ℚ) ^ k ≤ 2 / 3 := by
  by_cases hne : K.Nonempty
  · obtain ⟨k0, hk0⟩ := hne
    let M : ℕ := K.sup id + 1
    have hgeom : ∑ m ∈ range M, (1 / 4 : ℚ) ^ m ≤ 4 / 3 := by
      rw [geom_sum_eq (by norm_num : (1 / 4 : ℚ) ≠ 1)]
      have hnn : (0 : ℚ) ≤ (1 / 4 : ℚ) ^ M := by positivity
      have hsimp : ((1 / 4 : ℚ) ^ M - 1) / (1 / 4 - 1) = (4 / 3 : ℚ) * (1 - (1 / 4 : ℚ) ^ M) := by
        ring
      rw [hsimp]
      linarith
    by_cases hodd : k0 % 2 = 1
    · have hall : ∀ k ∈ K, k % 2 = 1 := fun k hk => (hpar k hk k0 hk0).trans hodd
      have hsub : K.image (fun k => k / 2) ⊆ range M := by
        intro m hm
        obtain ⟨k, hk, rfl⟩ := mem_image.mp hm
        have hle : k ≤ K.sup id := le_sup (f := id) hk
        exact mem_range.mpr (by dsimp [M]; omega)
      have hinj : (K : Set ℕ).InjOn (fun k => k / 2) := by
        intro a ha b hb hab
        dsimp only at hab
        have ha1 := hall a ha
        have hb1 := hall b hb
        omega
      have heq : ∑ k ∈ K, (1 / 2 : ℚ) ^ k =
          ∑ m ∈ K.image (fun k => k / 2), (1 / 2 : ℚ) ^ (2 * m + 1) := by
        rw [sum_image hinj]
        refine sum_congr rfl fun k hk => ?_
        have hk1 := hall k hk
        congr 1; omega
      rw [heq]
      calc
        ∑ m ∈ K.image (fun k => k / 2), (1 / 2 : ℚ) ^ (2 * m + 1)
            ≤ ∑ m ∈ range M, (1 / 2 : ℚ) ^ (2 * m + 1) :=
              sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
        _ = (1 / 2 : ℚ) * ∑ m ∈ range M, (1 / 4 : ℚ) ^ m := by
              rw [mul_sum]
              refine sum_congr rfl fun m _ => ?_
              rw [pow_succ', pow_mul]
              norm_num
        _ ≤ (1 / 2 : ℚ) * (4 / 3) := by linarith
        _ = 2 / 3 := by norm_num
    · have heven : ∀ k ∈ K, k % 2 = 0 := fun k hk => by
        have h1 := hpar k hk k0 hk0
        omega
      have hsub : K.image (fun k => k / 2 - 1) ⊆ range M := by
        intro m hm
        obtain ⟨k, hk, rfl⟩ := mem_image.mp hm
        have hle : k ≤ K.sup id := le_sup (f := id) hk
        exact mem_range.mpr (by dsimp [M]; omega)
      have hinj : (K : Set ℕ).InjOn (fun k => k / 2 - 1) := by
        intro a ha b hb hab
        dsimp only at hab
        have ha0 := heven a ha
        have hb0 := heven b hb
        have hap := hpos a ha
        have hbp := hpos b hb
        omega
      have heq : ∑ k ∈ K, (1 / 2 : ℚ) ^ k =
          ∑ m ∈ K.image (fun k => k / 2 - 1), (1 / 2 : ℚ) ^ (2 * m + 2) := by
        rw [sum_image hinj]
        refine sum_congr rfl fun k hk => ?_
        have hk0' := heven k hk
        have hkp := hpos k hk
        congr 1; omega
      rw [heq]
      calc
        ∑ m ∈ K.image (fun k => k / 2 - 1), (1 / 2 : ℚ) ^ (2 * m + 2)
            ≤ ∑ m ∈ range M, (1 / 2 : ℚ) ^ (2 * m + 2) :=
              sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
        _ = (1 / 4 : ℚ) * ∑ m ∈ range M, (1 / 4 : ℚ) ^ m := by
              rw [mul_sum]
              refine sum_congr rfl fun m _ => ?_
              rw [pow_add, pow_mul]
              norm_num; ring
        _ ≤ (1 / 4 : ℚ) * (4 / 3) := by linarith
        _ ≤ 2 / 3 := by norm_num
  · rw [not_nonempty_iff_eq_empty.mp hne, sum_empty]; norm_num

private lemma sum_inv_smooth_le (E U : Finset ℕ) (hE : ∀ q ∈ E, q.Prime)
    (hUpos : ∀ v ∈ U, 1 < v) (hUpf : ∀ v ∈ U, v.primeFactors ⊆ E) :
    ∑ v ∈ U, (1 / (v : ℚ)) ≤ (∏ q ∈ E, (1 + 1 / ((q : ℚ) - 1))) - 1 := by
  let U1 : Finset ℕ := insert 1 U
  have h1not : (1 : ℕ) ∉ U := fun h => by have := hUpos 1 h; omega
  let M : ℕ := U.sup id + 1
  have hprod_eq : ∀ v ∈ U1, (v : ℚ) = ∏ q ∈ E, (q : ℚ) ^ v.factorization q := by
    intro v hv
    have hv0 : v ≠ 0 := by
      rcases mem_insert.mp hv with rfl | hvU
      · decide
      · have := hUpos v hvU; omega
    have hvpf : v.primeFactors ⊆ E := by
      rcases mem_insert.mp hv with rfl | hvU
      · simp
      · exact hUpf v hvU
    have hnat : v = ∏ q ∈ E, q ^ v.factorization q := by
      have h1 : ∏ q ∈ v.primeFactors, q ^ v.factorization q = v :=
        Nat.prod_factorization_pow_eq_self hv0
      refine h1.symm.trans (prod_subset hvpf fun q _ hq => ?_)
      have hz : v.factorization q = 0 := by
        by_contra hnz
        exact hq (Nat.support_factorization v ▸ Finsupp.mem_support_iff.mpr hnz)
      rw [hz, pow_zero]
    exact_mod_cast hnat
  let expVec (v : ℕ) : (q : E) → ℕ := fun q => v.factorization q.1
  have hexp_mem : ∀ v ∈ U1, expVec v ∈ Fintype.piFinset (fun _ : E => range M) := by
    intro v hv
    rw [Fintype.mem_piFinset]
    intro q
    rw [mem_range]
    rcases mem_insert.mp hv with rfl | hvU
    · simp [expVec, M]
    · have hvpos : 0 < v := by have := hUpos v hvU; omega
      have hq2 : 2 ≤ q.1 := (hE q.1 q.2).two_le
      have hpow_le : q.1 ^ v.factorization q.1 ≤ v :=
        Nat.le_of_dvd hvpos (Nat.ordProj_dvd v q.1)
      have hlt1 : v.factorization q.1 < 2 ^ v.factorization q.1 := Nat.lt_two_pow_self
      have hlt2 : 2 ^ v.factorization q.1 ≤ q.1 ^ v.factorization q.1 :=
        Nat.pow_le_pow_left hq2 _
      have hvM : v ≤ U.sup id := le_sup (f := id) hvU
      dsimp [expVec, M]; omega
  have hexp_inj : (U1 : Set ℕ).InjOn expVec := by
    intro v1 hv1 v2 hv2 heq
    have h1 := hprod_eq v1 hv1
    have h2 := hprod_eq v2 hv2
    have hpe : (v1 : ℚ) = (v2 : ℚ) := by
      rw [h1, h2]
      refine prod_congr rfl fun q hq => ?_
      have hqeq : v1.factorization q = v2.factorization q := congrFun heq ⟨q, hq⟩
      rw [hqeq]
    exact_mod_cast hpe
  have hterm : ∀ v ∈ U1, (1 / (v : ℚ)) = ∏ q : E, (1 / (q.1 : ℚ)) ^ (expVec v q) := by
    intro v hv
    rw [hprod_eq v hv, ← prod_coe_sort E (fun q => (q : ℚ) ^ v.factorization q)]
    simp only [one_div, prod_inv_distrib, inv_pow, expVec]
  have hsum_le : ∑ v ∈ U1, (1 / (v : ℚ)) ≤
      ∏ q ∈ E, ∑ j ∈ range M, (1 / (q : ℚ)) ^ j := by
    calc
      ∑ v ∈ U1, (1 / (v : ℚ))
          = ∑ v ∈ U1, ∏ q : E, (1 / (q.1 : ℚ)) ^ (expVec v q) :=
            sum_congr rfl hterm
      _ = ∑ f ∈ U1.image expVec, ∏ q : E, (1 / (q.1 : ℚ)) ^ (f q) :=
            (sum_image
              (f := fun f : (q : E) → ℕ => ∏ q : E, (1 / (q.1 : ℚ)) ^ (f q)) hexp_inj).symm
      _ ≤ ∑ f ∈ Fintype.piFinset (fun _ : E => range M),
            ∏ q : E, (1 / (q.1 : ℚ)) ^ (f q) := by
            refine sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ =>
              prod_nonneg fun _ _ => by positivity
            intro f hf
            obtain ⟨v, hv, rfl⟩ := mem_image.mp hf
            exact hexp_mem v hv
      _ = ∏ q : E, ∑ j ∈ range M, (1 / (q.1 : ℚ)) ^ j :=
            sum_prod_piFinset (range M) fun (q : E) j => (1 / (q.1 : ℚ)) ^ j
      _ = ∏ q ∈ E, ∑ j ∈ range M, (1 / (q : ℚ)) ^ j := by
            rw [prod_coe_sort E (fun q => ∑ j ∈ range M, (1 / (q : ℚ)) ^ j)]
  have hprod_le : ∏ q ∈ E, ∑ j ∈ range M, (1 / (q : ℚ)) ^ j ≤
      ∏ q ∈ E, (1 + 1 / ((q : ℚ) - 1)) := by
    refine prod_le_prod (fun q _ => sum_nonneg fun _ _ => by positivity) ?_
    intro q hq
    have hq2 : (2 : ℚ) ≤ (q : ℚ) := by exact_mod_cast (hE q hq).two_le
    have hne : (1 / (q : ℚ)) ≠ 1 := by
      intro h
      have h1 : (q : ℚ) = 1 := by field_simp at h; linarith
      linarith
    rw [geom_sum_eq hne]
    have hpow0 : (0 : ℚ) ≤ (1 / (q : ℚ)) ^ M := by positivity
    have hden_neg : (1 / (q : ℚ)) - 1 < 0 := by
      have : (1 / (q : ℚ)) < 1 := by rw [div_lt_one (by linarith)]; linarith
      linarith
    have h1 : ((1 / (q : ℚ)) ^ M - 1) / ((1 / (q : ℚ)) - 1) ≤
        1 / (1 - 1 / (q : ℚ)) := by
      have hpos1 : (0 : ℚ) < 1 - 1 / (q : ℚ) := by linarith
      rw [show ((1 / (q : ℚ)) ^ M - 1) / ((1 / (q : ℚ)) - 1) =
          (1 - (1 / (q : ℚ)) ^ M) / (1 - 1 / (q : ℚ)) by rw [← neg_div_neg_eq]; congr 1 <;> ring]
      exact div_le_div_of_nonneg_right (by linarith) hpos1.le
    have h2 : 1 / (1 - 1 / (q : ℚ)) = 1 + 1 / ((q : ℚ) - 1) := by
      have hq0 : (q : ℚ) ≠ 0 := by linarith
      have hqm1 : (q : ℚ) - 1 ≠ 0 := by linarith
      field_simp [hq0, hqm1]; ring
    exact h2 ▸ h1
  have hU1_eq : ∑ v ∈ U1, (1 / (v : ℚ)) = 1 + ∑ v ∈ U, (1 / (v : ℚ)) := by
    dsimp [U1]
    rw [sum_insert h1not]
    norm_num
  linarith [hsum_le.trans hprod_le]

/- ### Section 3: Graham increasing-path telescoping bound with mod-6 weights -/

private def B (p : ℕ) : ℚ := ((p : ℚ) + 1) / ((p : ℚ) - 1)

private def β (p : ℕ) : ℚ :=
  if p = 7 then 64 / 51
  else if p = 13 then 56 / 51
  else if p = 31 then 256 / 243
  else if p = 61 then 248 / 243
  else if p = 127 then 512 / 507
  else B p

private lemma B_step {c p : ℕ} (hc : 2 ≤ c) (hp : 2 * c ≤ p + 1) :
    (1 + 1 / (c : ℚ)) * B p ≤ B c := by
  have hc' : (2 : ℚ) ≤ c := by exact_mod_cast hc
  have hp' : 2 * (c : ℚ) ≤ p + 1 := by exact_mod_cast hp
  have e : (1 + 1 / (c : ℚ)) = ((c : ℚ) + 1) / c := by field_simp
  dsimp [B]
  rw [e, div_mul_div_comm, div_le_div_iff₀ (by nlinarith) (by linarith)]
  nlinarith [mul_nonneg (by linarith : (0 : ℚ) ≤ (c : ℚ) + 1)
    (by linarith : (0 : ℚ) ≤ (p : ℚ) + 1 - 2 * c)]

private lemma B_anti {a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) : B b ≤ B a := by
  have ha' : (2 : ℚ) ≤ a := by exact_mod_cast ha
  have hab' : (a : ℚ) ≤ b := by exact_mod_cast hab
  dsimp [B]
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

private lemma β_le_B {p : ℕ} (hp : 7 ≤ p) : β p ≤ B p := by
  dsimp [β, B]
  split_ifs with h1 h2 h3 h4 h5
  · subst h1; norm_num
  · subst h2; norm_num
  · subst h3; norm_num
  · subst h4; norm_num
  · subst h5; norm_num
  · exact le_rfl

private lemma one_add_le_β {p : ℕ} (hp : 7 ≤ p) : 1 + 1 / (p : ℚ) ≤ β p := by
  dsimp [β, B]
  split_ifs with h1 h2 h3 h4 h5
  · subst h1; norm_num
  · subst h2; norm_num
  · subst h3; norm_num
  · subst h4; norm_num
  · subst h5; norm_num
  · have hp' : (7 : ℚ) ≤ p := by exact_mod_cast hp
    have e : (1 + 1 / (p : ℚ)) = ((p : ℚ) + 1) / p := by field_simp
    rw [e, div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith

private lemma β_step_mod6 {c p : ℕ} (hc7 : 7 ≤ c) (hc6 : c % 6 = 1)
    (hpP : p.Prime) (hp6 : p % 6 = 1) (hdvd : c ∣ p + 1) :
    (1 + 1 / (c : ℚ)) * β p ≤ β c := by
  obtain ⟨m, hm⟩ := hdvd
  have hm_mod : m % 6 = 2 := by
    have h1 : (p + 1) % 6 = 2 := by omega
    have h2 : (c * m) % 6 = ((c % 6) * (m % 6)) % 6 := Nat.mul_mod c m 6
    rw [← hm, h1, hc6, one_mul] at h2
    omega
  have hm_cases : m = 2 ∨ 8 ≤ m := by omega
  have h2c : 2 * c ≤ p + 1 := by
    rw [hm, mul_comm 2 c]
    exact Nat.mul_le_mul_left c (by omega)
  have hp7 : 7 ≤ p := by omega
  have hβp_le : β p ≤ B p := β_le_B hp7
  by_cases h7 : c = 7
  · subst h7
    by_cases hp13 : p = 13
    · subst hp13; norm_num [β]
    · have hp55 : 55 ≤ p := by rcases hm_cases with rfl | h8 <;> omega
      have hBp : β p ≤ B 55 := hβp_le.trans (B_anti (by decide) hp55)
      have hnum : (1 + 1 / (7 : ℚ)) * B 55 ≤ β 7 := by norm_num [B, β]
      exact (mul_le_mul_of_nonneg_left hBp (by norm_num)).trans hnum
  · by_cases h13 : c = 13
    · subst h13
      have hm2 : m ≠ 2 := by
        intro hm2; subst hm2
        have hp25 : p = 25 := by omega
        subst hp25; norm_num at hpP
      have hp103 : 103 ≤ p := by rcases hm_cases with rfl | h8; exact absurd rfl hm2; omega
      have hBp : β p ≤ B 103 := hβp_le.trans (B_anti (by decide) hp103)
      have hnum : (1 + 1 / (13 : ℚ)) * B 103 ≤ β 13 := by norm_num [B, β]
      exact (mul_le_mul_of_nonneg_left hBp (by norm_num)).trans hnum
    · by_cases h31 : c = 31
      · subst h31
        by_cases hp61 : p = 61
        · subst hp61; norm_num [β]
        · have hp247 : 247 ≤ p := by rcases hm_cases with rfl | h8 <;> omega
          have hBp : β p ≤ B 247 := hβp_le.trans (B_anti (by decide) hp247)
          have hnum : (1 + 1 / (31 : ℚ)) * B 247 ≤ β 31 := by norm_num [B, β]
          exact (mul_le_mul_of_nonneg_left hBp (by norm_num)).trans hnum
      · by_cases h61 : c = 61
        · subst h61
          have hm2 : m ≠ 2 := by
            intro hm2; subst hm2
            have hp121 : p = 121 := by omega
            subst hp121; norm_num at hpP
          have hp487 : 487 ≤ p := by rcases hm_cases with rfl | h8; exact absurd rfl hm2; omega
          have hBp : β p ≤ B 487 := hβp_le.trans (B_anti (by decide) hp487)
          have hnum : (1 + 1 / (61 : ℚ)) * B 487 ≤ β 61 := by norm_num [B, β]
          exact (mul_le_mul_of_nonneg_left hBp (by norm_num)).trans hnum
        · by_cases h127 : c = 127
          · subst h127
            have hm2 : m ≠ 2 := by
              intro hm2; subst hm2
              have hp253 : p = 253 := by omega
              subst hp253; norm_num at hpP
            have hp1015 : 1015 ≤ p := by rcases hm_cases with rfl | h8; exact absurd rfl hm2; omega
            have hBp : β p ≤ B 1015 := hβp_le.trans (B_anti (by decide) hp1015)
            have hnum : (1 + 1 / (127 : ℚ)) * B 1015 ≤ β 127 := by norm_num [B, β]
            exact (mul_le_mul_of_nonneg_left hBp (by norm_num)).trans hnum
          · have hβc : β c = B c := by simp [β, h7, h13, h31, h61, h127]
            rw [hβc]
            exact (mul_le_mul_of_nonneg_left hβp_le (by positivity)).trans
              (B_step (by omega) h2c)

private lemma path_bound (g : ℕ → ℕ) (w : ℕ → ℚ) :
    ∀ (k : ℕ) (P : Finset ℕ), P.card = k →
      (∀ p ∈ P, 0 < p) →
      (∀ p ∈ P, g p ∈ P → g p < p) →
      (∀ p ∈ P, ∀ p' ∈ P, g p ∈ P → g p = g p' → p = p') →
      (∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ w p) →
      (∀ p ∈ P, g p ∈ P → (1 + 1 / ((g p : ℕ) : ℚ)) * w p ≤ w (g p)) →
      ∏ p ∈ P, (1 + 1 / (p : ℚ)) ≤ ∏ q ∈ P.filter (fun q => g q ∉ P), w q := by
  intro k
  induction k with
  | zero =>
    intro P hP _ _ _ _ _
    rw [card_eq_zero.mp hP]
    simp
  | succ k ih =>
    intro P hcard hpos hlt hinj hw hstep
    have hne : P.Nonempty := card_pos.mp (by omega)
    obtain ⟨q, hqP, hqmin⟩ : ∃ q ∈ P, ∀ p ∈ P, q ≤ p :=
      ⟨P.min' hne, min'_mem P hne, fun p hp => min'_le P p hp⟩
    have hgq : g q ∉ P := fun h => absurd (hqmin _ h) (not_le.mpr (hlt q hqP h))
    have hwpos : ∀ p ∈ P, 0 < w p := fun p hp => by
      have h0 : (0 : ℚ) ≤ 1 / (p : ℚ) := by positivity
      linarith [hw p hp]
    have hmem : ∀ x, x ∈ P.erase q → x ∈ P := fun _ hx => mem_of_mem_erase hx
    have ih' := ih (P.erase q) (by rw [card_erase_of_mem hqP, hcard]; rfl)
      (fun p hp => hpos p (hmem p hp))
      (fun p hp hg => hlt p (hmem p hp) (hmem _ hg))
      (fun p hp p' hp' hg he => hinj p (hmem p hp) p' (hmem p' hp') (hmem _ hg) he)
      (fun p hp => hw p (hmem p hp))
      (fun p hp hg => hstep p (hmem p hp) (hmem _ hg))
    have hqL : q ∈ P.filter (fun q => g q ∉ P) := mem_filter.mpr ⟨hqP, hgq⟩
    have hrest0 : 0 ≤ ∏ x ∈ (P.filter (fun q => g q ∉ P)).erase q, w x :=
      prod_nonneg fun x hx =>
        (hwpos x (mem_filter.mp (mem_of_mem_erase hx)).1).le
    have hq0 : (0 : ℚ) ≤ 1 + 1 / (q : ℚ) := by positivity
    have key : (1 + 1 / (q : ℚ)) * ∏ x ∈ (P.erase q).filter (fun x => g x ∉ P.erase q), w x ≤
        w q * ∏ x ∈ (P.filter (fun q => g q ∉ P)).erase q, w x := by
      by_cases hpar : ∃ p ∈ P, g p = q
      · obtain ⟨p, hpP, hpq⟩ := hpar
        have hpne : p ≠ q := by
          intro h
          have := hlt p hpP (hpq ▸ hqP)
          omega
        have hset : (P.erase q).filter (fun x => g x ∉ P.erase q) =
            insert p ((P.filter (fun q => g q ∉ P)).erase q) := by
          ext x
          simp only [mem_filter, mem_erase, mem_insert, not_and]
          constructor
          · rintro ⟨⟨hxq, hxP⟩, hx⟩
            by_cases hgx : g x = q
            · left
              exact (hinj p hpP x hxP (hpq ▸ hqP) (hpq.trans hgx.symm)).symm
            · right
              exact ⟨hxq, hxP, fun h => hx hgx h⟩
          · rintro (rfl | ⟨hxq, hxP, hx⟩)
            · exact ⟨⟨hpne, hpP⟩, fun h => absurd hpq h⟩
            · exact ⟨⟨hxq, hxP⟩, fun _ h => hx h⟩
        have hnotin : p ∉ (P.filter (fun q => g q ∉ P)).erase q := fun h =>
          (mem_filter.mp (mem_of_mem_erase h)).2 (hpq ▸ hqP)
        rw [hset, prod_insert hnotin, ← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ hrest0
        have := hstep p hpP (hpq ▸ hqP)
        rwa [hpq] at this
      · have hset : (P.erase q).filter (fun x => g x ∉ P.erase q) =
            (P.filter (fun q => g q ∉ P)).erase q := by
          ext x
          simp only [mem_filter, mem_erase, not_and]
          constructor
          · rintro ⟨⟨hxq, hxP⟩, hx⟩
            exact ⟨hxq, hxP, fun h => hx (fun hgx => hpar ⟨x, hxP, hgx⟩) h⟩
          · rintro ⟨hxq, hxP, hx⟩
            exact ⟨⟨hxq, hxP⟩, fun _ h => hx h⟩
        rw [hset]
        exact mul_le_mul_of_nonneg_right (hw q hqP) hrest0
    calc
      ∏ p ∈ P, (1 + 1 / (p : ℚ))
          = (1 + 1 / (q : ℚ)) * ∏ p ∈ P.erase q, (1 + 1 / (p : ℚ)) :=
            (mul_prod_erase P (fun p : ℕ => (1 + 1 / (p : ℚ))) hqP).symm
      _ ≤ (1 + 1 / (q : ℚ)) * ∏ x ∈ (P.erase q).filter (fun x => g x ∉ P.erase q), w x :=
            mul_le_mul_of_nonneg_left ih' hq0
      _ ≤ w q * ∏ x ∈ (P.filter (fun q => g q ∉ P)).erase q, w x := key
      _ = ∏ q ∈ P.filter (fun q => g q ∉ P), w q := mul_prod_erase _ w hqL

end OMAProofR3H2R5H1

open OMAProofR3H2R5H1

set_option maxHeartbeats 800000 in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R3_H2_R5.H1 := by
  intro n hup ha7
  let E : Finset ℕ := ((n.primeFactors.erase 2).erase 3).filter
    (fun p => 2 ≤ n.factorization p ∨ p % 3 = 2)
  change (1 / 25 : ℝ) < ∑ p ∈ E, (p : ℝ)⁻¹
  by_contra hleR
  push Not at hleR
  have hEsum : ∑ p ∈ E, (1 / (p : ℚ)) ≤ 1 / 25 := by
    have hcast : ((∑ p ∈ E, (1 / (p : ℚ)) : ℚ) : ℝ) ≤ ((1 / 25 : ℚ) : ℝ) := by
      push_cast
      simpa only [one_div] using hleR
    exact_mod_cast hcast
  obtain ⟨hnpos, hprod_nat⟩ := unitary_prod_eq_two_mul hup
  have hratio : ∏ p ∈ n.primeFactors, (1 + 1 / ((p : ℚ) ^ n.factorization p)) = 2 :=
    unitary_ratio_eq_two hup
  have hv2 : 7 ≤ n.factorization 2 := by
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    rwa [← Nat.factorization_def n Nat.prime_two] at ha7
  have h2mem : 2 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two,
      (Nat.prime_two.dvd_iff_one_le_factorization hnpos.ne').mpr (by omega), hnpos.ne'⟩
  let S1 : Finset ℕ := ((n.primeFactors.erase 2).erase 3).filter
    (fun p => n.factorization p = 1 ∧ p % 3 = 1)
  have hE_prime : ∀ q ∈ E, q.Prime := fun q hq =>
    Nat.prime_of_mem_primeFactors (mem_of_mem_erase (mem_of_mem_erase
      (mem_filter.mp hq).1))
  have hE_ge29 : ∀ q ∈ E, 29 ≤ q := by
    intro q hq
    have hqP := hE_prime q hq
    have hqpos : (0 : ℚ) < (q : ℚ) := by exact_mod_cast hqP.pos
    have h1 : (1 / (q : ℚ)) ≤ 1 / 25 :=
      (single_le_sum (fun _ _ => by positivity) hq).trans hEsum
    have hq25 : 25 ≤ q := by
      have : (25 : ℚ) ≤ (q : ℚ) := by
        rw [div_le_div_iff₀ hqpos (by norm_num)] at h1
        linarith
      exact_mod_cast this
    by_contra hlt
    interval_cases q <;> norm_num at hqP
  have hS1_props : ∀ p ∈ S1, p.Prime ∧ p ≠ 2 ∧ p ≠ 3 ∧ n.factorization p = 1 ∧
      p % 6 = 1 ∧ 7 ≤ p := by
    intro p hp
    obtain ⟨hmem, hfac, hmod3⟩ := mem_filter.mp hp
    obtain ⟨hne3, hmem2⟩ := mem_erase.mp hmem
    obtain ⟨hne2, hpf⟩ := mem_erase.mp hmem2
    have hpP := Nat.prime_of_mem_primeFactors hpf
    have hodd : p % 2 = 1 := by
      rcases hpP.eq_two_or_odd with h2 | ho
      · exact absurd h2 hne2
      · exact ho
    have hp2 : 2 ≤ p := hpP.two_le
    exact ⟨hpP, hne2, hne3, hfac, by omega, by omega⟩
  have hdisj_ES1 : Disjoint E S1 := by
    rw [disjoint_left]
    intro p hpE hpS
    have h1 := (mem_filter.mp hpE).2
    have h2 := (mem_filter.mp hpS).2
    omega
  have hunion_ES1 : E ∪ S1 = (n.primeFactors.erase 2).erase 3 := by
    ext p
    simp only [mem_union, mem_filter, E, S1]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h
      obtain ⟨hne3, hmem2⟩ := mem_erase.mp h
      obtain ⟨hne2, hpf⟩ := mem_erase.mp hmem2
      have hpP := Nat.prime_of_mem_primeFactors hpf
      have hfac1 : 1 ≤ n.factorization p :=
        (hpP.dvd_iff_one_le_factorization hnpos.ne').mp (Nat.dvd_of_mem_primeFactors hpf)
      have hmod3 : p % 3 ≠ 0 := by
        intro h0
        have hd3 : 3 ∣ p := Nat.dvd_of_mod_eq_zero h0
        exact hne3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hpP).mp hd3).symm
      by_cases hf : n.factorization p = 1 ∧ p % 3 = 1
      · exact Or.inr ⟨h, hf⟩
      · exact Or.inl ⟨h, by omega⟩
  have hprod_split : (2 : ℚ) ≤ (129 / 128 : ℚ) * (4 / 3 : ℚ) *
      (∏ q ∈ E, (1 + 1 / (q : ℚ))) * (∏ p ∈ S1, (1 + 1 / (p : ℚ))) := by
    let f (p : ℕ) : ℚ := 1 + 1 / ((p : ℚ) ^ n.factorization p)
    have hf_pos : ∀ p, 0 ≤ f p := fun p => by dsimp [f]; positivity
    have h2val : f 2 ≤ 129 / 128 := by
      dsimp [f]
      have hpow : (2 : ℚ) ^ 7 ≤ (2 : ℚ) ^ n.factorization 2 := by
        exact_mod_cast Nat.pow_le_pow_right (by decide) hv2
      have hdiv : 1 / ((2 : ℚ) ^ n.factorization 2) ≤ 1 / ((2 : ℚ) ^ 7) :=
        one_div_le_one_div_of_le (by norm_num) hpow
      linarith [show (1 : ℚ) / (2 : ℚ) ^ 7 = 1 / 128 by norm_num]
    have hstep2 : ∏ p ∈ n.primeFactors, f p = f 2 * ∏ p ∈ n.primeFactors.erase 2, f p :=
      (mul_prod_erase n.primeFactors f h2mem).symm
    have hstep3 : ∏ p ∈ n.primeFactors.erase 2, f p ≤
        (4 / 3 : ℚ) * ∏ p ∈ (n.primeFactors.erase 2).erase 3, f p := by
      by_cases h3 : 3 ∈ n.primeFactors.erase 2
      · rw [← mul_prod_erase (n.primeFactors.erase 2) f h3]
        have h3fac : 1 ≤ n.factorization 3 :=
          (Nat.prime_three.dvd_iff_one_le_factorization hnpos.ne').mp
            (Nat.dvd_of_mem_primeFactors (mem_of_mem_erase h3))
        have h3val : f 3 ≤ 4 / 3 := by
          dsimp [f]
          have hpow : (3 : ℚ) ^ 1 ≤ (3 : ℚ) ^ n.factorization 3 := by
            exact_mod_cast Nat.pow_le_pow_right (by decide) h3fac
          have hdiv : 1 / ((3 : ℚ) ^ n.factorization 3) ≤ 1 / ((3 : ℚ) ^ 1) :=
            one_div_le_one_div_of_le (by norm_num) hpow
          linarith [show (1 : ℚ) / (3 : ℚ) ^ 1 = 1 / 3 by norm_num]
        exact mul_le_mul_of_nonneg_right h3val (prod_nonneg fun p _ => hf_pos p)
      · rw [erase_eq_of_notMem h3]
        have hnn : 0 ≤ ∏ p ∈ n.primeFactors.erase 2, f p := prod_nonneg fun p _ => hf_pos p
        linarith
    have hE_le : ∏ q ∈ E, f q ≤ ∏ q ∈ E, (1 + 1 / (q : ℚ)) := by
      refine prod_le_prod (fun q _ => hf_pos q) fun q hq => ?_
      dsimp [f]
      have hqP := hE_prime q hq
      have hqfac : 1 ≤ n.factorization q :=
        (hqP.dvd_iff_one_le_factorization hnpos.ne').mp
          (Nat.dvd_of_mem_primeFactors (mem_of_mem_erase (mem_of_mem_erase
            (mem_filter.mp hq).1)))
      have hpow : (q : ℚ) ^ 1 ≤ (q : ℚ) ^ n.factorization q := by
        exact_mod_cast Nat.pow_le_pow_right hqP.pos hqfac
      have hdiv : 1 / ((q : ℚ) ^ n.factorization q) ≤ 1 / ((q : ℚ) ^ 1) :=
        one_div_le_one_div_of_le (pow_pos (by exact_mod_cast hqP.pos) 1) hpow
      rw [pow_one] at hdiv
      linarith
    have hS1_eq : ∏ p ∈ S1, f p = ∏ p ∈ S1, (1 + 1 / (p : ℚ)) := by
      refine prod_congr rfl fun p hp => ?_
      dsimp [f]
      rw [(hS1_props p hp).2.2.2.1, pow_one]
    have hES1 : ∏ p ∈ (n.primeFactors.erase 2).erase 3, f p =
        (∏ q ∈ E, f q) * (∏ p ∈ S1, f p) := by
      rw [← hunion_ES1, prod_union hdisj_ES1]
    have hnnE : 0 ≤ ∏ q ∈ E, (1 + 1 / (q : ℚ)) := prod_nonneg fun _ _ => by positivity
    have hnnS : 0 ≤ ∏ p ∈ S1, (1 + 1 / (p : ℚ)) := prod_nonneg fun _ _ => by positivity
    calc
      (2 : ℚ) = ∏ p ∈ n.primeFactors, f p := hratio.symm
      _ = f 2 * ∏ p ∈ n.primeFactors.erase 2, f p := hstep2
      _ ≤ (129 / 128 : ℚ) * ((4 / 3 : ℚ) * ∏ p ∈ (n.primeFactors.erase 2).erase 3, f p) := by
            exact mul_le_mul h2val hstep3 (prod_nonneg fun _ _ => hf_pos _) (by norm_num)
      _ = (129 / 128 : ℚ) * (4 / 3 : ℚ) * ((∏ q ∈ E, f q) * (∏ p ∈ S1, f p)) := by
            rw [hES1]; ring
      _ ≤ (129 / 128 : ℚ) * (4 / 3 : ℚ) *
            ((∏ q ∈ E, (1 + 1 / (q : ℚ))) * (∏ p ∈ S1, (1 + 1 / (p : ℚ)))) := by
            rw [hS1_eq]
            gcongr
      _ = (129 / 128 : ℚ) * (4 / 3 : ℚ) * (∏ q ∈ E, (1 + 1 / (q : ℚ))) *
            (∏ p ∈ S1, (1 + 1 / (p : ℚ))) := by ring
  have hE_prod_bound : ∏ q ∈ E, (1 + 1 / (q : ℚ)) ≤ 25 / 24 := by
    have h1 := prod_one_add_le_inv_one_sub E (fun q => 1 / (q : ℚ))
      (fun _ _ => by positivity) (by linarith)
    have h2 : 1 / (1 - ∑ q ∈ E, (1 / (q : ℚ))) ≤ 25 / 24 := by
      rw [show (25 / 24 : ℚ) = 1 / (1 - 1 / 25) by norm_num]
      exact one_div_le_one_div_of_le (by norm_num) (by linarith)
    exact h1.trans h2
  -- Graham path bound on S1
  let g (p : ℕ) : ℕ :=
    if h : (S1.filter (fun r => r ∣ p + 1)).Nonempty then
      (S1.filter (fun r => r ∣ p + 1)).min' h
    else 0
  have hg_dvd : ∀ p ∈ S1, g p ∈ S1 → g p ∣ p + 1 := by
    intro p _ hgp
    by_cases hne : (S1.filter (fun r => r ∣ p + 1)).Nonempty
    · have hmem : g p ∈ S1.filter (fun r => r ∣ p + 1) := by
        dsimp [g]; rw [dif_pos hne]; exact min'_mem _ hne
      exact (mem_filter.mp hmem).2
    · have hz : g p = 0 := by dsimp [g]; rw [dif_neg hne]
      rw [hz] at hgp
      have := (hS1_props 0 hgp).2.2.2.2.2
      omega
  have hg_lt : ∀ p ∈ S1, g p ∈ S1 → g p < p := by
    intro p hp hgp
    have hd := hg_dvd p hp hgp
    have hp6 := (hS1_props p hp).2.2.2.2.1
    have hr6 := (hS1_props (g p) hgp).2.2.2.2.1
    obtain ⟨m, hm⟩ := hd
    have hm2 : 2 ≤ m := by
      have h1 : (p + 1) % 6 = 2 := by omega
      have h2 : (g p * m) % 6 = ((g p % 6) * (m % 6)) % 6 := Nat.mul_mod _ _ 6
      rw [← hm, h1, hr6, one_mul] at h2
      omega
    have hr7 := (hS1_props (g p) hgp).2.2.2.2.2
    nlinarith
  have hg_inj : ∀ p ∈ S1, ∀ p' ∈ S1, g p ∈ S1 → g p = g p' → p = p' := by
    intro p hp p' hp' hgp heq
    by_contra hne
    have hrP := (hS1_props (g p) hgp).1
    have hrne2 := (hS1_props (g p) hgp).2.1
    have hr_fac := (hS1_props (g p) hgp).2.2.2.1
    have hd1 : g p ∣ p + 1 := hg_dvd p hp hgp
    have hd2 : g p ∣ p' + 1 := heq ▸ hg_dvd p' hp' (heq ▸ hgp)
    have hpp1 : p ∈ n.primeFactors :=
      mem_of_mem_erase (mem_of_mem_erase (mem_filter.mp hp).1)
    have hpp2 : p' ∈ n.primeFactors :=
      mem_of_mem_erase (mem_of_mem_erase (mem_filter.mp hp').1)
    have hpair_sub : ({p, p'} : Finset ℕ) ⊆ n.primeFactors := by
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have hprod_dvd : (∏ x ∈ ({p, p'} : Finset ℕ), (1 + x ^ n.factorization x)) ∣ 2 * n := by
      rw [← hprod_nat]
      exact prod_dvd_prod_of_subset ({p, p'} : Finset ℕ) n.primeFactors _ hpair_sub
    rw [prod_pair hne, (hS1_props p hp).2.2.2.1, (hS1_props p' hp').2.2.2.1,
      pow_one, pow_one, add_comm 1 p, add_comm 1 p'] at hprod_dvd
    have hsq_dvd : g p ^ 2 ∣ 2 * n := by
      rw [sq]
      exact (mul_dvd_mul hd1 hd2).trans hprod_dvd
    have hcop : Nat.Coprime (g p ^ 2) 2 :=
      ((Nat.prime_two.coprime_iff_not_dvd).mpr fun h2 =>
        hrne2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hrP).mp h2).symm).symm.pow_left 2
    have hsq_n : g p ^ 2 ∣ n := hcop.dvd_of_dvd_mul_left hsq_dvd
    have hle2 : 2 ≤ n.factorization (g p) := by
      have h := (Nat.factorization_le_iff_dvd (pow_ne_zero 2 hrP.ne_zero) hnpos.ne').mpr hsq_n (g p)
      rw [hrP.factorization_pow, Finsupp.single_eq_same] at h
      exact h
    omega
  let R : Finset ℕ := S1.filter (fun p => g p ∉ S1)
  have hS1_path : ∏ p ∈ S1, (1 + 1 / (p : ℚ)) ≤ ∏ r ∈ R, β r :=
    path_bound g β S1.card S1 rfl
      (fun p hp => (hS1_props p hp).1.pos)
      hg_lt hg_inj
      (fun p hp => one_add_le_β (hS1_props p hp).2.2.2.2.2)
      (fun p hp hgp => β_step_mod6
        (hS1_props (g p) hgp).2.2.2.2.2 (hS1_props (g p) hgp).2.2.2.2.1
        (hS1_props p hp).1 (hS1_props p hp).2.2.2.2.1 (hg_dvd p hp hgp))
  have hR_pf : ∀ r ∈ R, ∀ q : ℕ, q.Prime → q ∣ r + 1 → q = 2 ∨ q ∈ E := by
    intro r hr q hqP hq_dvd
    obtain ⟨hrS1, hgr_not⟩ := mem_filter.mp hr
    have hr_pf : r ∈ n.primeFactors :=
      mem_of_mem_erase (mem_of_mem_erase (mem_filter.mp hrS1).1)
    have hr_dvd_2n : r + 1 ∣ 2 * n := by
      have h1 : 1 + r ^ n.factorization r ∣ ∏ x ∈ n.primeFactors, (1 + x ^ n.factorization x) :=
        dvd_prod_of_mem _ hr_pf
      rw [hprod_nat, (hS1_props r hrS1).2.2.2.1, pow_one, add_comm] at h1
      exact h1
    have hq_2n : q ∣ 2 * n := hq_dvd.trans hr_dvd_2n
    by_cases hq2 : q = 2
    · exact Or.inl hq2
    · right
      have hqn : q ∣ n := (hqP.dvd_mul.mp hq_2n).resolve_left fun h =>
        hq2 ((Nat.prime_dvd_prime_iff_eq hqP Nat.prime_two).mp h)
      have hq3 : q ≠ 3 := by
        intro h3; subst h3
        have hr6 := (hS1_props r hrS1).2.2.2.2.1
        omega
      have hq_in : q ∈ (n.primeFactors.erase 2).erase 3 :=
        mem_erase.mpr ⟨hq3, mem_erase.mpr ⟨hq2,
          Nat.mem_primeFactors.mpr ⟨hqP, hqn, hnpos.ne'⟩⟩⟩
      rw [← hunion_ES1] at hq_in
      rcases mem_union.mp hq_in with hqE | hqS1
      · exact hqE
      · exfalso
        have hne : (S1.filter (fun s => s ∣ r + 1)).Nonempty :=
          ⟨q, mem_filter.mpr ⟨hqS1, hq_dvd⟩⟩
        have hmem : g r ∈ S1.filter (fun s => s ∣ r + 1) := by
          dsimp [g]; rw [dif_pos hne]; exact min'_mem _ hne
        exact hgr_not (mem_filter.mp hmem).1
  let RM : Finset ℕ := R.filter (fun r => ∃ k : ℕ, r + 1 = 2 ^ k)
  let RNM : Finset ℕ := R.filter (fun r => ¬ ∃ k : ℕ, r + 1 = 2 ^ k)
  have hR_split : ∏ r ∈ R, β r =
      (∏ r ∈ RM, β r) * (∏ r ∈ RNM, β r) := by
    have hdisj : Disjoint RM RNM := disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
    have hunion : RM ∪ RNM = R := by
      ext r; simp only [mem_union, mem_filter, RM, RNM]; tauto
    rw [← prod_union hdisj, hunion]
  have hβ_ge1 : ∀ r ∈ R, (1 : ℚ) ≤ β r := fun r hr => by
    have h1 := one_add_le_β (hS1_props r (mem_filter.mp hr).1).2.2.2.2.2
    have h0 : (0 : ℚ) ≤ 1 / (r : ℚ) := by positivity
    linarith
  -- Bound on Mersenne roots RM
  have hRM_bound : ∏ r ∈ RM, β r ≤
      (64 / 51 : ℚ) * (256 / 243 : ℚ) * (512 / 507 : ℚ) * (4096 / 4093 : ℚ) := by
    let small : Finset ℕ := {7, 31, 127}
    let RM_sm : Finset ℕ := RM.filter (fun r => r ∈ small)
    let RM_big : Finset ℕ := RM.filter (fun r => r ∉ small)
    have hsm_le : ∏ r ∈ RM_sm, β r ≤
        (64 / 51 : ℚ) * (256 / 243 : ℚ) * (512 / 507 : ℚ) := by
      have hsub : RM_sm ⊆ small := fun r hr => (mem_filter.mp hr).2
      have hge1 : ∀ r ∈ small, (1 : ℚ) ≤ β r := by
        intro r hr
        simp only [small, mem_insert, mem_singleton] at hr
        rcases hr with rfl | rfl | rfl <;> norm_num [β]
      have hsub_le : ∏ r ∈ RM_sm, β r ≤
          ∏ r ∈ small, β r := by
        have hdisj_sm : Disjoint RM_sm (small \ RM_sm) := disjoint_sdiff
        have hunion_sm : RM_sm ∪ (small \ RM_sm) = small := union_sdiff_of_subset hsub
        rw [← hunion_sm, prod_union hdisj_sm]
        exact le_mul_of_one_le_right
          (prod_nonneg fun r hr => le_trans (by norm_num) (hge1 r (hsub hr)))
          (one_le_prod fun r hr => hge1 r (sdiff_subset hr))
      calc
        ∏ r ∈ RM_sm, β r
            ≤ ∏ r ∈ small, β r := hsub_le
        _ = (64 / 51 : ℚ) * (256 / 243 : ℚ) * (512 / 507 : ℚ) := by
              simp [small, β]; ring
    have hbig_k : ∀ r ∈ RM_big, 13 ≤ Nat.log 2 (r + 1) ∧ r + 1 = 2 ^ Nat.log 2 (r + 1) := by
      intro r hr
      obtain ⟨hrM, hrnot⟩ := mem_filter.mp hr
      obtain ⟨hrR, k, hk⟩ := mem_filter.mp hrM
      have hrP := (hS1_props r (mem_filter.mp hrR).1).1
      have hr7 := (hS1_props r (mem_filter.mp hrR).1).2.2.2.2.2
      have hklog : Nat.log 2 (r + 1) = k := by rw [hk, Nat.log_pow (by decide : 1 < 2)]
      rw [hklog]
      refine ⟨?_, hk⟩
      by_contra hlt
      have hk12 : k ≤ 12 := by omega
      have hnot7 : r ≠ 7 := fun h => hrnot (by simp [small, h])
      have hnot31 : r ≠ 31 := fun h => hrnot (by simp [small, h])
      have hnot127 : r ≠ 127 := fun h => hrnot (by simp [small, h])
      have hr_val : r = 2 ^ k - 1 := by omega
      interval_cases k <;> (try omega) <;> (rw [hr_val] at hrP; norm_num at hrP)
    have hbig_le : ∏ r ∈ RM_big, β r ≤ 4096 / 4093 := by
      let K : Finset ℕ := RM_big.image (fun r => Nat.log 2 (r + 1))
      have hinj : (RM_big : Set ℕ).InjOn (fun r => Nat.log 2 (r + 1)) := by
        intro r1 h1 r2 h2 heq
        have e1 := (hbig_k r1 h1).2
        have e2 := (hbig_k r2 h2).2
        dsimp only at heq
        rw [heq] at e1
        omega
      have hsum_K : ∑ k ∈ K, (3 : ℚ) / (2 : ℚ) ^ k ≤ 3 / 4096 := by
        let M : ℕ := max 13 (K.sup id + 1)
        have hKsub : K ⊆ Ico 13 M := by
          intro k hk
          obtain ⟨r, hr, rfl⟩ := mem_image.mp hk
          have h13 := (hbig_k r hr).1
          have hle : Nat.log 2 (r + 1) ≤ K.sup id := le_sup (f := id) hk
          exact mem_Ico.mpr ⟨h13, by dsimp [M]; omega⟩
        have hIco : ∑ k ∈ Ico 13 M, (3 : ℚ) / (2 : ℚ) ^ k ≤ 3 / 4096 := by
          have hbij : ∑ k ∈ Ico 13 M, (3 : ℚ) / (2 : ℚ) ^ k =
              (3 / 8192 : ℚ) * ∑ j ∈ range (M - 13), (1 / 2 : ℚ) ^ j := by
            rw [mul_sum]
            refine sum_nbij' (fun k => k - 13) (fun j => j + 13)
              (fun k hk => mem_range.mpr (by have := mem_Ico.mp hk; omega))
              (fun j hj => mem_Ico.mpr (by have := mem_range.mp hj; omega))
              (fun k hk => by have := mem_Ico.mp hk; omega)
              (fun j _ => by omega)
              (fun k hk => ?_)
            have h13 : 13 ≤ k := (mem_Ico.mp hk).1
            have hk_eq : k = (k - 13) + 13 := by omega
            conv_lhs => rw [hk_eq]
            rw [pow_add, one_div, inv_pow]
            norm_num; ring
          rw [hbij, geom_sum_eq (by norm_num : (1 / 2 : ℚ) ≠ 1)]
          have hnn : (0 : ℚ) ≤ (1 / 2 : ℚ) ^ (M - 13) := by positivity
          have hsimp : (3 / 8192 : ℚ) * (((1 / 2 : ℚ) ^ (M - 13) - 1) / (1 / 2 - 1)) =
              3 / 4096 * (1 - (1 / 2 : ℚ) ^ (M - 13)) := by ring
          rw [hsimp]
          linarith
        exact (sum_le_sum_of_subset_of_nonneg hKsub fun _ _ _ => by positivity).trans hIco
      have hterm_le : ∀ r ∈ RM_big,
          β r ≤ 1 + (3 : ℚ) / (2 : ℚ) ^ Nat.log 2 (r + 1) := by
        intro r hr
        have h13 := (hbig_k r hr).1
        have heq := (hbig_k r hr).2
        have hβB := β_le_B
          (hS1_props r (mem_filter.mp (mem_filter.mp (mem_filter.mp hr).1).1).1).2.2.2.2.2
        have hpow8192 : 8192 ≤ 2 ^ Nat.log 2 (r + 1) :=
          (show 8192 = 2 ^ 13 by norm_num) ▸ Nat.pow_le_pow_right (by decide) h13
        have hr8191 : (8191 : ℚ) ≤ (r : ℚ) := by exact_mod_cast (show 8191 ≤ r by omega)
        have heqQ : ((r : ℚ) + 1) = (2 : ℚ) ^ Nat.log 2 (r + 1) := by exact_mod_cast heq
        have hB_le : B r ≤ 1 + (3 : ℚ) / ((r : ℚ) + 1) := by
          dsimp [B]
          rw [show (1 : ℚ) + 3 / ((r : ℚ) + 1) = ((r : ℚ) + 4) / ((r : ℚ) + 1) by
            field_simp [show (r : ℚ) + 1 ≠ 0 by linarith]; ring]
          rw [div_le_div_iff₀ (by linarith) (by linarith)]
          nlinarith
        exact hβB.trans (heqQ ▸ hB_le)
      have hsum_R : ∑ r ∈ RM_big, (3 : ℚ) / (2 : ℚ) ^ Nat.log 2 (r + 1) ≤ 3 / 4096 := by
        have heq : ∑ k ∈ K, (3 : ℚ) / (2 : ℚ) ^ k =
            ∑ r ∈ RM_big, (3 : ℚ) / (2 : ℚ) ^ Nat.log 2 (r + 1) :=
          sum_image (f := fun k => (3 : ℚ) / (2 : ℚ) ^ k) hinj
        linarith
      calc
        ∏ r ∈ RM_big, β r
            ≤ ∏ r ∈ RM_big, (1 + (3 : ℚ) / (2 : ℚ) ^ Nat.log 2 (r + 1)) :=
              prod_le_prod (fun r hr => le_trans (by norm_num)
                (hβ_ge1 r (mem_filter.mp (mem_filter.mp hr).1).1)) hterm_le
        _ ≤ 1 / (1 - ∑ r ∈ RM_big, (3 : ℚ) / (2 : ℚ) ^ Nat.log 2 (r + 1)) :=
              prod_one_add_le_inv_one_sub RM_big _
                (fun _ _ => by positivity) (by linarith)
        _ ≤ 4096 / 4093 := by
              rw [show (4096 / 4093 : ℚ) = 1 / (1 - 3 / 4096) by norm_num]
              exact one_div_le_one_div_of_le (by norm_num) (by linarith)
    have hdisj : Disjoint RM_sm RM_big := disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
    have hunion : RM_sm ∪ RM_big = RM := by
      ext r; simp only [mem_union, mem_filter, RM_sm, RM_big]; tauto
    rw [← hunion, prod_union hdisj]
    exact mul_le_mul hsm_le hbig_le
      (prod_nonneg fun r hr => le_trans (by norm_num)
        (hβ_ge1 r (mem_filter.mp (mem_filter.mp hr).1).1))
      (by norm_num)
  -- Bound on non-Mersenne roots RNM via finite Euler product over E
  have hRNM_bound : ∏ r ∈ RNM, β r ≤ 14091 / 13250 := by
    let kr (r : ℕ) : ℕ := (r + 1).factorization 2
    let ur (r : ℕ) : ℕ := ordCompl[2] (r + 1)
    have hfact_r : ∀ r ∈ RNM, r + 1 = 2 ^ kr r * ur r ∧ 1 ≤ kr r ∧ 1 < ur r ∧
        (ur r).primeFactors ⊆ E ∧ 29 ≤ ur r ∧ 58 ≤ r + 1 := by
      intro r hr
      obtain ⟨hrR, hrnot⟩ := mem_filter.mp hr
      have hrS1 := (mem_filter.mp hrR).1
      have hr6 := (hS1_props r hrS1).2.2.2.2.1
      have hfac : 2 ^ kr r * ur r = r + 1 := Nat.ordProj_mul_ordCompl_eq_self (r + 1) 2
      have h2dvd : 2 ∣ r + 1 := by omega
      have hk1 : 1 ≤ kr r :=
        (Nat.prime_two.dvd_iff_one_le_factorization (by omega)).mp h2dvd
      have hu_ne0 : ur r ≠ 0 := by
        intro h0; rw [h0, mul_zero] at hfac; omega
      have hu_gt1 : 1 < ur r := by
        by_contra hle
        have hu1 : ur r = 1 := by omega
        rw [hu1, mul_one] at hfac
        exact hrnot ⟨kr r, hfac.symm⟩
      have hu_pf : (ur r).primeFactors ⊆ E := by
        intro q hq
        have hqP := Nat.prime_of_mem_primeFactors hq
        have hqdvd : q ∣ ur r := Nat.dvd_of_mem_primeFactors hq
        have hq_r : q ∣ r + 1 := hqdvd.trans (Nat.ordCompl_dvd (r + 1) 2)
        have hq_ne2 : q ≠ 2 := fun h2 => Nat.not_dvd_ordCompl Nat.prime_two (by omega) (h2 ▸ hqdvd)
        exact (hR_pf r hrR q hqP hq_r).resolve_left hq_ne2
      obtain ⟨q0, hq0P, hq0dvd⟩ := Nat.exists_prime_and_dvd (by omega : ur r ≠ 1)
      have hq0E : q0 ∈ E := hu_pf (Nat.mem_primeFactors.mpr ⟨hq0P, hq0dvd, hu_ne0⟩)
      have hq0_29 : 29 ≤ q0 := hE_ge29 q0 hq0E
      have hu_29 : 29 ≤ ur r := hq0_29.trans (Nat.le_of_dvd (by omega) hq0dvd)
      have hpow2 : 2 ≤ 2 ^ kr r :=
        (show 2 = 2 ^ 1 by norm_num) ▸ Nat.pow_le_pow_right (by decide) hk1
      have hr58 : 58 ≤ r + 1 := by
        have : 2 * 29 ≤ 2 ^ kr r * ur r := Nat.mul_le_mul hpow2 hu_29
        linarith [hfac]
      exact ⟨hfac.symm, hk1, hu_gt1, hu_pf, hu_29, hr58⟩
    let U : Finset ℕ := RNM.image ur
    have hU_sum : ∑ v ∈ U, (1 / (v : ℚ)) ≤ 29 / 671 := by
      have hUpos : ∀ v ∈ U, 1 < v := by
        intro v hv; obtain ⟨r, hr, rfl⟩ := mem_image.mp hv; exact (hfact_r r hr).2.2.1
      have hUpf : ∀ v ∈ U, v.primeFactors ⊆ E := by
        intro v hv; obtain ⟨r, hr, rfl⟩ := mem_image.mp hv; exact (hfact_r r hr).2.2.2.1
      have h1 := sum_inv_smooth_le E U hE_prime hUpos hUpf
      have hsum_qm1 : ∑ q ∈ E, (1 / ((q : ℚ) - 1)) ≤ 29 / 700 := by
        calc
          ∑ q ∈ E, (1 / ((q : ℚ) - 1))
              ≤ ∑ q ∈ E, ((29 / 28 : ℚ) * (1 / (q : ℚ))) := by
                refine sum_le_sum fun q hq => ?_
                have hq29 : (29 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hE_ge29 q hq
                rw [mul_one_div, div_le_div_iff₀ (by linarith) (by linarith)]
                nlinarith
          _ = (29 / 28 : ℚ) * ∑ q ∈ E, (1 / (q : ℚ)) := (mul_sum _ _ _).symm
          _ ≤ (29 / 28 : ℚ) * (1 / 25) := by linarith
          _ = 29 / 700 := by norm_num
      have hprod_qm1 : ∏ q ∈ E, (1 + 1 / ((q : ℚ) - 1)) ≤ 700 / 671 := by
        have hp1 := prod_one_add_le_inv_one_sub E (fun q => 1 / ((q : ℚ) - 1))
          (fun q hq => by
            have hq29 : (29 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hE_ge29 q hq
            exact div_nonneg (by norm_num) (by linarith))
          (by linarith)
        have hp2 : 1 / (1 - ∑ q ∈ E, (1 / ((q : ℚ) - 1))) ≤ 700 / 671 := by
          rw [show (700 / 671 : ℚ) = 1 / (1 - 29 / 700) by norm_num]
          exact one_div_le_one_div_of_le (by norm_num) (by linarith)
        exact hp1.trans hp2
      linarith
    have hRNM_inv_sum : ∑ r ∈ RNM, (1 / ((r : ℚ) + 1)) ≤ (2 / 3 : ℚ) * ∑ v ∈ U, (1 / (v : ℚ)) := by
      have hgroup : ∑ r ∈ RNM, (1 / ((r : ℚ) + 1)) =
          ∑ v ∈ U, ∑ r ∈ RNM.filter (fun r => ur r = v), (1 / ((r : ℚ) + 1)) := by
        rw [sum_fiberwise_of_maps_to]
        intro r hr; exact mem_image_of_mem ur hr
      rw [hgroup, mul_sum]
      refine sum_le_sum fun v _ => ?_
      let Fv : Finset ℕ := RNM.filter (fun r => ur r = v)
      have hFv_eq : ∑ r ∈ Fv, (1 / ((r : ℚ) + 1)) =
          (1 / (v : ℚ)) * ∑ r ∈ Fv, (1 / 2 : ℚ) ^ (kr r) := by
        rw [mul_sum]
        refine sum_congr rfl fun r hr => ?_
        obtain ⟨hrN, hrv⟩ := mem_filter.mp hr
        have hfac := (hfact_r r hrN).1
        rw [hrv] at hfac
        have hfacQ : ((r : ℚ) + 1) = (2 : ℚ) ^ (kr r) * (v : ℚ) := by exact_mod_cast hfac
        rw [hfacQ, one_div, mul_inv_rev, one_div, one_div, inv_pow]
      rw [hFv_eq]
      have hFv_inj : (Fv : Set ℕ).InjOn kr := by
        intro r1 h1 r2 h2 heq
        obtain ⟨hr1, hv1⟩ := mem_filter.mp h1
        obtain ⟨hr2, hv2⟩ := mem_filter.mp h2
        have e1 := (hfact_r r1 hr1).1
        have e2 := (hfact_r r2 hr2).1
        rw [hv1] at e1
        rw [hv2] at e2
        rw [heq] at e1
        omega
      have hFv_par : ∀ r1 ∈ Fv, ∀ r2 ∈ Fv, kr r1 % 2 = kr r2 % 2 := by
        intro r1 h1 r2 h2
        obtain ⟨hr1, hv1⟩ := mem_filter.mp h1
        obtain ⟨hr2, hv2⟩ := mem_filter.mp h2
        have h6_1 := (hS1_props r1 (mem_filter.mp (mem_filter.mp hr1).1).1).2.2.2.2.1
        have h6_2 := (hS1_props r2 (mem_filter.mp (mem_filter.mp hr2).1).1).2.2.2.2.1
        have e1 := (hfact_r r1 hr1).1
        have e2 := (hfact_r r2 hr2).1
        rw [hv1] at e1
        rw [hv2] at e2
        have hpow_mod : ∀ t : ℕ, (2 ^ t) % 3 = if t % 2 = 0 then 1 else 2 := by
          intro t
          induction t with
          | zero => simp
          | succ t ih =>
            rw [pow_succ, Nat.mul_mod, ih]
            split_ifs <;> omega
        have hm1 : (2 ^ kr r1 * v) % 3 = 2 := by rw [← e1]; omega
        have hm2 : (2 ^ kr r2 * v) % 3 = 2 := by rw [← e2]; omega
        rw [Nat.mul_mod, hpow_mod] at hm1 hm2
        split_ifs at hm1 hm2 <;> omega
      have hKv_sum : ∑ r ∈ Fv, (1 / 2 : ℚ) ^ (kr r) ≤ 2 / 3 := by
        rw [← sum_image hFv_inj]
        refine sum_half_pow_same_parity (Fv.image kr) ?_ ?_
        · intro k hk
          obtain ⟨r, hr, rfl⟩ := mem_image.mp hk
          exact (hfact_r r (mem_filter.mp hr).1).2.1
        · intro k1 h1 k2 h2
          obtain ⟨r1, hr1, rfl⟩ := mem_image.mp h1
          obtain ⟨r2, hr2, rfl⟩ := mem_image.mp h2
          exact hFv_par r1 hr1 r2 hr2
      have hv_nn : (0 : ℚ) ≤ 1 / (v : ℚ) := by positivity
      calc
        (1 / (v : ℚ)) * ∑ r ∈ Fv, (1 / 2 : ℚ) ^ (kr r)
            ≤ (1 / (v : ℚ)) * (2 / 3) := mul_le_mul_of_nonneg_left hKv_sum hv_nn
        _ = (2 / 3 : ℚ) * (1 / (v : ℚ)) := by ring
    have hRNM_2sum : ∑ r ∈ RNM, (2 : ℚ) / ((r : ℚ) - 1) ≤ 841 / 14091 := by
      calc
        ∑ r ∈ RNM, (2 : ℚ) / ((r : ℚ) - 1)
            ≤ ∑ r ∈ RNM, ((29 / 14 : ℚ) * (1 / ((r : ℚ) + 1))) := by
              refine sum_le_sum fun r hr => ?_
              have hr58 : (58 : ℚ) ≤ (r : ℚ) + 1 := by exact_mod_cast (hfact_r r hr).2.2.2.2.2
              rw [mul_one_div, div_le_div_iff₀ (by linarith) (by linarith)]
              nlinarith
        _ = (29 / 14 : ℚ) * ∑ r ∈ RNM, (1 / ((r : ℚ) + 1)) := (mul_sum _ _ _).symm
        _ ≤ (29 / 14 : ℚ) * ((2 / 3 : ℚ) * ∑ v ∈ U, (1 / (v : ℚ))) := by linarith
        _ ≤ (29 / 14 : ℚ) * ((2 / 3 : ℚ) * (29 / 671 : ℚ)) := by linarith
        _ = 841 / 14091 := by norm_num
    have hterm_NM : ∀ r ∈ RNM, β r ≤ 1 + (2 : ℚ) / ((r : ℚ) - 1) := by
      intro r hr
      have hr7 := (hS1_props r (mem_filter.mp (mem_filter.mp hr).1).1).2.2.2.2.2
      have hr7Q : (7 : ℚ) ≤ (r : ℚ) := by exact_mod_cast hr7
      have hβB := β_le_B hr7
      have hBeq : B r = 1 + (2 : ℚ) / ((r : ℚ) - 1) := by
        dsimp [B]
        field_simp [show (r : ℚ) - 1 ≠ 0 by linarith]; ring
      exact hBeq ▸ hβB
    calc
      ∏ r ∈ RNM, β r
          ≤ ∏ r ∈ RNM, (1 + (2 : ℚ) / ((r : ℚ) - 1)) :=
            prod_le_prod (fun r hr => le_trans (by norm_num)
              (hβ_ge1 r (mem_filter.mp hr).1)) hterm_NM
      _ ≤ 1 / (1 - ∑ r ∈ RNM, (2 : ℚ) / ((r : ℚ) - 1)) :=
            prod_one_add_le_inv_one_sub RNM _
              (fun r hr => by
                have hr58 : (58 : ℚ) ≤ (r : ℚ) + 1 := by exact_mod_cast (hfact_r r hr).2.2.2.2.2
                exact div_nonneg (by norm_num) (by linarith))
              (by linarith)
      _ ≤ 14091 / 13250 := by
            rw [show (14091 / 13250 : ℚ) = 1 / (1 - 841 / 14091) by norm_num]
            exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hS1_bound : ∏ p ∈ S1, (1 + 1 / (p : ℚ)) ≤
      (64 / 51 : ℚ) * (256 / 243 : ℚ) * (512 / 507 : ℚ) * (4096 / 4093 : ℚ) *
        (14091 / 13250 : ℚ) := by
    calc
      ∏ p ∈ S1, (1 + 1 / (p : ℚ))
          ≤ ∏ r ∈ R, β r := hS1_path
      _ = (∏ r ∈ RM, β r) * (∏ r ∈ RNM, β r) := hR_split
      _ ≤ ((64 / 51 : ℚ) * (256 / 243 : ℚ) * (512 / 507 : ℚ) * (4096 / 4093 : ℚ)) *
            (14091 / 13250 : ℚ) :=
            mul_le_mul hRM_bound hRNM_bound
              (prod_nonneg fun r hr => le_trans (by norm_num)
                (hβ_ge1 r (mem_filter.mp hr).1))
              (by norm_num)
  have hfinal : (2 : ℚ) ≤ (129 / 128 : ℚ) * (4 / 3 : ℚ) * (25 / 24 : ℚ) *
      ((64 / 51 : ℚ) * (256 / 243 : ℚ) * (512 / 507 : ℚ) * (4096 / 4093 : ℚ) *
        (14091 / 13250 : ℚ)) := by
    have hnnE : (0 : ℚ) ≤ ∏ q ∈ E, (1 + 1 / (q : ℚ)) := prod_nonneg fun _ _ => by positivity
    have hnnS : (0 : ℚ) ≤ ∏ p ∈ S1, (1 + 1 / (p : ℚ)) := prod_nonneg fun _ _ => by positivity
    have hprod_ES : (∏ q ∈ E, (1 + 1 / (q : ℚ))) * (∏ p ∈ S1, (1 + 1 / (p : ℚ))) ≤
        (25 / 24 : ℚ) * ((64 / 51 : ℚ) * (256 / 243 : ℚ) * (512 / 507 : ℚ) *
          (4096 / 4093 : ℚ) * (14091 / 13250 : ℚ)) :=
      mul_le_mul hE_prod_bound hS1_bound hnnS (by norm_num)
    linarith
  norm_num at hfinal
