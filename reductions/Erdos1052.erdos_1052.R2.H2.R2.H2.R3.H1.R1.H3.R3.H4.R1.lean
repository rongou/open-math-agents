import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R3_H1_R1_H3_R3

/-! Uniform bounds for seed roots and branching excess imply the Mersenne bound. -/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R3_H1_R1_H3_R3_H4_R1

open Finset
open scoped BigOperators ArithmeticFunction.Omega

theorem numerator_pos (b : ℕ) : 0 < (∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)) := by
  exact Finset.prod_pos (fun p _ => by omega)

theorem split_numerator {a c : ℕ} (ha : a ≠ 0) (hc : Odd c) :
    (∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)) = (1 + 2 ^ a) * (∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p)) := by
  have hc0 : c ≠ 0 := by
    obtain ⟨d, hd⟩ := hc
    omega
  have hcn : ¬ 2 ∣ c := by
    rintro ⟨d, hd⟩
    obtain ⟨e, he⟩ := hc
    omega
  have hnot : 2 ∉ c.primeFactors := fun h => hcn (Nat.dvd_of_mem_primeFactors h)
  have hpow : 2 ^ a ≠ 0 := by positivity
  have h2 : (2 ^ a * c).factorization 2 = a := by
    rw [Nat.factorization_mul hpow hc0, Finsupp.add_apply,
      Nat.factorization_pow_self Nat.prime_two, Nat.factorization_eq_zero_of_not_dvd hcn, add_zero]
  have hpval {p : ℕ} (hp : p ∈ c.primeFactors) :
      (2 ^ a * c).factorization p = c.factorization p := by
    have hne : p ≠ 2 := fun h => hnot (h ▸ hp)
    have hd : ¬ p ∣ 2 ^ a := by
      intro h
      exact hne ((Nat.prime_dvd_prime_iff_eq (Nat.prime_of_mem_primeFactors hp) Nat.prime_two).mp
        ((Nat.prime_of_mem_primeFactors hp).dvd_of_dvd_pow h))
    rw [Nat.factorization_mul hpow hc0, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hd, zero_add]
  rw [Nat.primeFactors_mul hpow hc0, Nat.primeFactors_prime_pow ha Nat.prime_two,
    Finset.singleton_union, Finset.prod_insert hnot, h2]
  congr 1
  exact Finset.prod_congr rfl (fun p hp => by rw [hpval hp])

/-- A number whose odd part is one is a power of two. -/
theorem pow_two_of_ordCompl_one {n : ℕ} (h : ordCompl[2] n = 1) :
    ∃ k : ℕ, n = 2^k := by
  refine ⟨n.factorization 2, ?_⟩
  simpa [h] using (Nat.ordProj_mul_ordCompl_eq_self n 2).symm


private theorem prime_factorization_product {p : ℕ} {S : Finset ℕ}
    (hS : ∀ q ∈ S, q.Prime) :
    (∏ q ∈ S, q).factorization p = if p ∈ S then 1 else 0 := by
  classical
  rw [Nat.factorization_prod_apply (fun q hq => (hS q hq).ne_zero)]
  rw [Finset.sum_congr rfl (g := fun q => if p = q then 1 else 0)]
  · simp
  · intro q hq
    simp [Nat.Prime.factorization (hS q hq), Finsupp.single_apply, eq_comm]

/-- At a large prime, the balance is a multiplicity-one identity for the seed and successors. -/
theorem large_factorization {a c T p : ℕ} {S : Finset ℕ} (h : 0 < a ∧ Odd c ∧ (∀ q ∈ S, q.Prime ∧ 3 ≤ q) ∧
      (∏ p ∈ (2^a*c).primeFactors, (1 + p ^ (2^a*c).factorization p)) * (∏ q ∈ S, (1+q)) = (2*(2^a*c)) * (∏ q ∈ S, q))
    (hT : max c ((∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p))) ≤ T) (hT3 : 3 ≤ T) (_hp : p.Prime) (hlarge : T < p) :
    (1+2^a).factorization p + (∑ q ∈ S, (1+q).factorization p) =
      if p ∈ S then 1 else 0 := by
  have hc : c ≠ 0 := by
    obtain ⟨k,hk⟩ := h.2.1
    omega
  have hcdiv : ¬ p ∣ c := fun hd =>
    (not_le_of_gt ((le_max_left c _).trans hT |>.trans_lt hlarge))
      (Nat.le_of_dvd (Nat.pos_of_ne_zero hc) hd)
  have hCdiv : ¬ p ∣ (∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p)) := fun hd =>
    (not_le_of_gt ((le_max_right c _).trans hT |>.trans_lt hlarge))
      (Nat.le_of_dvd (numerator_pos c) hd)
  have htwo : ¬ p ∣ 2 := fun hd =>
    (not_le_of_gt (show 2 < p by omega)) (Nat.le_of_dvd (by decide) hd)
  have hz := congrArg (fun n : ℕ => n.factorization p) h.2.2.2
  rw [split_numerator h.1.ne' h.2.1,
    Nat.factorization_mul (mul_ne_zero (by positivity) (numerator_pos c).ne')
      (Finset.prod_ne_zero_iff.mpr (fun q _ => by omega)),
    Nat.factorization_mul (by positivity) (numerator_pos c).ne',
    Finsupp.add_apply, Finsupp.add_apply,
    Nat.factorization_prod_apply (fun q (_ : q ∈ S) => show 1+q ≠ 0 by omega),
    Nat.factorization_mul (by positivity) (Finset.prod_ne_zero_iff.mpr
      (fun q hq => (h.2.2.1 q hq).1.ne_zero)),
    Nat.factorization_mul (by decide : (2 : ℕ) ≠ 0) (mul_ne_zero (by positivity) hc),
    Nat.factorization_mul (by positivity) hc, Nat.factorization_pow,
    Finsupp.add_apply, Finsupp.add_apply, Finsupp.add_apply,
    prime_factorization_product (fun q hq => (h.2.2.1 q hq).1)] at hz
  simpa [Nat.factorization_eq_zero_of_not_dvd hcdiv,
    Nat.factorization_eq_zero_of_not_dvd hCdiv,
    Nat.factorization_eq_zero_of_not_dvd htwo] using hz

private theorem dvd_indicator {p n : ℕ} (hp : p.Prime) (hn : n ≠ 0)
    (hle : n.factorization p ≤ 1) :
    n.factorization p = if p ∣ n then 1 else 0 := by
  split
  · have := hp.factorization_pos_of_dvd hn (by assumption)
    omega
  · exact Nat.factorization_eq_zero_of_not_dvd (by assumption)

theorem large_source_count {a c T p : ℕ} {S : Finset ℕ} (h : 0 < a ∧ Odd c ∧ (∀ q ∈ S, q.Prime ∧ 3 ≤ q) ∧
      (∏ p ∈ (2^a*c).primeFactors, (1 + p ^ (2^a*c).factorization p)) * (∏ q ∈ S, (1+q)) = (2*(2^a*c)) * (∏ q ∈ S, q))
    (hT : max c ((∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p))) ≤ T) (hT3 : 3 ≤ T) (hp : p.Prime) (hlarge : T < p) :
    (if p ∣ 1+2^a then 1 else 0) + (∑ q ∈ S, if p ∣ 1+q then 1 else 0) =
      if p ∈ S then 1 else 0 := by
  have hf := large_factorization h hT hT3 hp hlarge
  have hle : (1+2^a).factorization p + (∑ q ∈ S, (1+q).factorization p) ≤ 1 := by
    rw [hf]
    split <;> decide
  rw [dvd_indicator hp (by positivity) (by omega)] at hf
  rw [Finset.sum_congr rfl (g := fun q => if p ∣ 1+q then 1 else 0)] at hf
  · exact hf
  · intro q hq
    have := Finset.single_le_sum (f := fun q => (1+q).factorization p)
      (fun x _ => Nat.zero_le _) hq
    exact dvd_indicator hp (by omega) (by omega)

/-- Only larger simple primes can supply a large prime in a successor. -/
theorem child_lt {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hq3 : 3 ≤ q)
    (hp2 : p ≠ 2) (hd : p ∣ 1+q) : p < q := by
  have hle := Nat.le_of_dvd (by omega : 0 < 1+q) hd
  have hne : p ≠ q := fun he => by
    subst p
    have hh := (Nat.dvd_add_iff_left (dvd_refl q)).2 hd
    exact hq.not_dvd_one hh
  have hn : p ≠ 1+q := fun he => by
    have hqodd := hq.odd_of_ne_two (by omega)
    have hpodd := hp.odd_of_ne_two hp2
    obtain ⟨x,hx⟩ := hqodd
    obtain ⟨y,hy⟩ := hpodd
    omega
  omega


theorem restricted_source_count {a c T p : ℕ} {S : Finset ℕ} (h : 0 < a ∧ Odd c ∧ (∀ q ∈ S, q.Prime ∧ 3 ≤ q) ∧
      (∏ p ∈ (2^a*c).primeFactors, (1 + p ^ (2^a*c).factorization p)) * (∏ q ∈ S, (1+q)) = (2*(2^a*c)) * (∏ q ∈ S, q))
    (hT : max c ((∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p))) ≤ T) (hT3 : 3 ≤ T) (hp : p ∈ (S.filter (T < ·))) :
    (if p ∣ 1+2^a then 1 else 0) + (∑ q ∈ (S.filter (T < ·)), if p ∣ 1+q then 1 else 0) = 1 := by
  obtain ⟨hmem, hlarge⟩ := Finset.mem_filter.mp hp
  have hpp := (h.2.2.1 p hmem).1
  have hc := large_source_count h hT hT3 hpp hlarge
  rw [if_pos hmem] at hc
  have he : (∑ q ∈ (S.filter (T < ·)), if p ∣ 1+q then 1 else 0) =
      ∑ q ∈ S, if p ∣ 1+q then 1 else 0 := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro q hq
    by_cases hd : p ∣ 1+q
    · have hlt := child_lt hpp (h.2.2.1 q hq).1 (h.2.2.1 q hq).2 (by omega) hd
      simp [hd, hlarge.trans hlt]
    · simp [hd]
  rwa [he]

private theorem card_filter_as_sum (S : Finset ℕ) (P : ℕ → Prop) [DecidablePred P] :
    (S.filter P).card = ∑ p ∈ S, if P p then 1 else 0 := by
  rw [Finset.card_eq_sum_ones, Finset.sum_filter]

/-- Every large vertex appears once across seed roots and child sets. -/
theorem root_add_edges {a c T : ℕ} {S : Finset ℕ} (h : 0 < a ∧ Odd c ∧ (∀ q ∈ S, q.Prime ∧ 3 ≤ q) ∧
      (∏ p ∈ (2^a*c).primeFactors, (1 + p ^ (2^a*c).factorization p)) * (∏ q ∈ S, (1+q)) = (2*(2^a*c)) * (∏ q ∈ S, q))
    (hT : max c ((∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p))) ≤ T) (hT3 : 3 ≤ T) :
    (((S.filter (T < ·)).filter (· ∣ 1+2^a))).card + (∑ q ∈ (S.filter (T < ·)), (((S.filter (T < ·)).filter (· ∣ 1+q))).card) = ((S.filter (T < ·))).card := by
  simp only [card_filter_as_sum]
  rw [Finset.sum_comm (s := (S.filter (T < ·))) (t := (S.filter (T < ·))), ← Finset.sum_add_distrib]
  rw [← card_filter_as_sum S (T < ·), Finset.card_eq_sum_ones (S.filter (T < ·))]
  exact Finset.sum_congr rfl (fun p hp => restricted_source_count h hT hT3 hp)

private theorem count_and_excess (X : Finset ℕ) (degree : ℕ → ℕ) :
    X.card + (∑ q ∈ X, (degree q - 1)) =
      (X.filter (fun q => degree q = 0)).card + (∑ q ∈ X, degree q) := by
  rw [card_filter_as_sum, Finset.card_eq_sum_ones, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro q _
  by_cases hd : degree q = 0
  · simp [hd]
  · simp [hd]
    omega

/-- The leaf count is the root count plus the sum of each vertex's branching excess. -/
theorem leaf_count {a c T : ℕ} {S : Finset ℕ} (h : 0 < a ∧ Odd c ∧ (∀ q ∈ S, q.Prime ∧ 3 ≤ q) ∧
      (∏ p ∈ (2^a*c).primeFactors, (1 + p ^ (2^a*c).factorization p)) * (∏ q ∈ S, (1+q)) = (2*(2^a*c)) * (∏ q ∈ S, q))
    (hT : max c ((∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p))) ≤ T) (hT3 : 3 ≤ T) :
    (((S.filter (T < ·)).filter (fun q => ((S.filter (T < ·)).filter (· ∣ 1+q)).card = 0))).card =
      (((S.filter (T < ·)).filter (· ∣ 1+2^a))).card + (∑ q ∈ (S.filter (T < ·)), ((((S.filter (T < ·)).filter (· ∣ 1+q))).card - 1)) := by
  have hcount := count_and_excess ((S.filter (T < ·))) (fun q => (((S.filter (T < ·)).filter (· ∣ 1+q))).card)
  have hroot := root_add_edges h hT hT3
  omega


/-- A large Mersenne vertex is a leaf. -/
theorem mersenne_leaf {a c T p : ℕ} {S : Finset ℕ} (h : 0 < a ∧ Odd c ∧ (∀ q ∈ S, q.Prime ∧ 3 ≤ q) ∧
      (∏ p ∈ (2^a*c).primeFactors, (1 + p ^ (2^a*c).factorization p)) * (∏ q ∈ S, (1+q)) = (2*(2^a*c)) * (∏ q ∈ S, q))
    (hT3 : 3 ≤ T) (hp : p ∈ (S.filter (T < ·))) (hm : ordCompl[2] (1+p) = 1) :
    p ∈ ((S.filter (T < ·)).filter (fun q => ((S.filter (T < ·)).filter (· ∣ 1+q)).card = 0)) := by
  refine Finset.mem_filter.mpr ⟨hp, Finset.card_eq_zero.mpr ?_⟩
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro q hq
  obtain ⟨hql,hd⟩ := Finset.mem_filter.mp hq
  obtain ⟨hqs,hqT⟩ := Finset.mem_filter.mp hql
  have hqp := (h.2.2.1 q hqs).1
  obtain ⟨e,he⟩ := pow_two_of_ordCompl_one hm
  rw [he] at hd
  have h2 := (Nat.prime_dvd_prime_iff_eq hqp Nat.prime_two).mp (hqp.dvd_of_dvd_pow hd)
  omega


/-- The exact forest identity, split by whether a leaf is Mersenne. -/
theorem mersenne_add_ordinary {a c T : ℕ} {S : Finset ℕ} (h : 0 < a ∧ Odd c ∧ (∀ q ∈ S, q.Prime ∧ 3 ≤ q) ∧
      (∏ p ∈ (2^a*c).primeFactors, (1 + p ^ (2^a*c).factorization p)) * (∏ q ∈ S, (1+q)) = (2*(2^a*c)) * (∏ q ∈ S, q))
    (hT : max c ((∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p))) ≤ T) (hT3 : 3 ≤ T) :
    (((S.filter (T < ·)).filter (fun q => ordCompl[2] (1+q) = 1))).card + ((((S.filter (T < ·)).filter (fun q => ((S.filter (T < ·)).filter (· ∣ 1+q)).card = 0)).filter (fun q => ordCompl[2] (1+q) ≠ 1))).card =
      (((S.filter (T < ·)).filter (· ∣ 1+2^a))).card + (∑ q ∈ (S.filter (T < ·)), ((((S.filter (T < ·)).filter (· ∣ 1+q))).card - 1)) := by
  have hfilter : (((S.filter (T < ·)).filter (fun q => ((S.filter (T < ·)).filter (· ∣ 1+q)).card = 0))).filter (fun q => ordCompl[2] (1+q) = 1) =
      ((S.filter (T < ·)).filter (fun q => ordCompl[2] (1+q) = 1)) := by
    ext q
    constructor
    · intro hq
      obtain ⟨hl,hm⟩ := Finset.mem_filter.mp hq
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hl).1,hm⟩
    · intro hq
      obtain ⟨hl,hm⟩ := Finset.mem_filter.mp hq
      exact Finset.mem_filter.mpr ⟨mersenne_leaf h hT3 hl hm,hm⟩
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := ((S.filter (T < ·)).filter (fun q => ((S.filter (T < ·)).filter (· ∣ 1+q)).card = 0))) (p := fun q => ordCompl[2] (1+q) = 1)
  rw [hfilter] at hsplit
  exact hsplit.trans (leaf_count h hT hT3)


private theorem large_mono {T U : ℕ} {S : Finset ℕ} (hTU : T ≤ U) :
    (S.filter (U < ·)) ⊆ (S.filter (T < ·)) := by
  intro p hp
  obtain ⟨hm,hl⟩ := Finset.mem_filter.mp hp
  exact Finset.mem_filter.mpr ⟨hm,hTU.trans_lt hl⟩

theorem roots_mono {a T U : ℕ} {S : Finset ℕ} (hTU : T ≤ U) :
    (((S.filter (U < ·)).filter (· ∣ 1+2^a))).card ≤ (((S.filter (T < ·)).filter (· ∣ 1+2^a))).card :=
  Finset.card_le_card (Finset.filter_subset_filter _ (large_mono hTU))

theorem excess_mono {T U : ℕ} {S : Finset ℕ} (hTU : T ≤ U) :
    (∑ q ∈ (S.filter (U < ·)), ((((S.filter (U < ·)).filter (· ∣ 1+q))).card - 1)) ≤
      ∑ q ∈ (S.filter (T < ·)), ((((S.filter (T < ·)).filter (· ∣ 1+q))).card - 1) := by
  calc
    _ ≤ ∑ q ∈ (S.filter (U < ·)), ((((S.filter (T < ·)).filter (· ∣ 1+q))).card - 1) :=
      Finset.sum_le_sum (fun q _ => Nat.sub_le_sub_right
        (Finset.card_le_card (Finset.filter_subset_filter _ (large_mono hTU))) _)
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (large_mono hTU) (fun _ _ _ => Nat.zero_le _)

/-- The Mersenne exponent image and the prime filter have the same cardinality. -/
theorem mersenne_image_count (S : Finset ℕ)
    (hpow : ∀ q ∈ S, ordCompl[2] (1+q) = 1 → 1+q = 2^(1+q).factorization 2) :
    ((S.filter (fun q => ordCompl[2] (1+q) = 1)).image
      (fun q => (1+q).factorization 2)).card =
      (S.filter (fun q => ordCompl[2] (1+q) = 1)).card := by
  apply Finset.card_image_of_injOn
  intro p hp q hq he
  obtain ⟨hpS,hpM⟩ := Finset.mem_filter.mp hp
  obtain ⟨hqS,hqM⟩ := Finset.mem_filter.mp hq
  change (1+p).factorization 2 = (1+q).factorization 2 at he
  have hEq : 1+p = 1+q := by rw [hpow p hpS hpM, hpow q hqS hqM, he]
  omega

theorem full_mersenne_bound {a c T : ℕ} {S : Finset ℕ} (h : 0 < a ∧ Odd c ∧ (∀ q ∈ S, q.Prime ∧ 3 ≤ q) ∧
      (∏ p ∈ (2^a*c).primeFactors, (1 + p ^ (2^a*c).factorization p)) * (∏ q ∈ S, (1+q)) = (2*(2^a*c)) * (∏ q ∈ S, q))
    (hT : max c ((∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p))) ≤ T) (hT3 : 3 ≤ T) :
    (S.filter (fun q => ordCompl[2] (1+q) = 1)).card ≤
      (((S.filter (T < ·)).filter (· ∣ 1+2^a))).card + (∑ q ∈ (S.filter (T < ·)), ((((S.filter (T < ·)).filter (· ∣ 1+q))).card - 1)) + (T+1) := by
  let P := S.filter (fun q => ordCompl[2] (1+q) = 1)
  have hsplit := Finset.card_filter_add_card_filter_not (s := P) (p := fun q => T < q)
  have hlarge : P.filter (T < ·) = ((S.filter (T < ·)).filter (fun q => ordCompl[2] (1+q) = 1)) := by
    ext q
    simp only [P, Finset.mem_filter]
    tauto
  have hsmall : (P.filter (fun q => ¬T < q)).card ≤ T+1 := by
    simpa using (Finset.card_le_card (s := P.filter (fun q => ¬T < q))
      (t := Finset.range (T+1)) (fun q hq => Finset.mem_range.mpr
        (by have := (Finset.mem_filter.mp hq).2; omega)))
  rw [hlarge] at hsplit
  have hforest := mersenne_add_ordinary h hT hT3
  change P.card ≤ _
  omega


/-- Uniform bounds on the number of large seed roots in the branching case. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∀ A : Finset ℕ, A ⊆ Finset.Icc 3 (4096 * (Ω c + 1)) → 4 ≤ A.card →
    ∃ M K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2^a*c
      let u := ∏ p ∈ b.primeFactors, (1+p^b.factorization p)
      5 ≤ a → S.filter (· ≤ 4096 * (Ω c + 1)) = A → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬p ∣ b) →
      u * (∏ q ∈ S, (1+q)) = 2*b*(∏ q ∈ S,q) →
      (∑ t ∈ S, (1+t).factorization 2) ≤ a+1 →
      (∀ t ∈ S, ordCompl[2] (1+t) = 1 →
        ((1+t).factorization 2).Prime ∧ 1+t = 2^(1+t).factorization 2) →
      (∃ q ∈ S, ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p*r ∣ 1+q ∧ M < min p r) →
      (S.filter (fun p => M < p ∧ p ∣ 1+2^a)).card ≤ K

/-- Uniform bounds on the excess over one large child per vertex in the branching case. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∀ A : Finset ℕ, A ⊆ Finset.Icc 3 (4096 * (Ω c + 1)) → 4 ≤ A.card →
    ∃ M K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2^a*c
      let u := ∏ p ∈ b.primeFactors, (1+p^b.factorization p)
      let L := S.filter (M < ·)
      5 ≤ a → S.filter (· ≤ 4096 * (Ω c + 1)) = A → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬p ∣ b) →
      u * (∏ q ∈ S, (1+q)) = 2*b*(∏ q ∈ S,q) →
      (∑ t ∈ S, (1+t).factorization 2) ≤ a+1 →
      (∀ t ∈ S, ordCompl[2] (1+t) = 1 →
        ((1+t).factorization 2).Prime ∧ 1+t = 2^(1+t).factorization 2) →
      (∃ q ∈ S, ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p*r ∣ 1+q ∧ M < min p r) →
      (∑ q ∈ L, ((L.filter (· ∣ 1+q)).card-1)) ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R3_H1_R1_H3_R3.H4 := by
  intro h1 h2 _ _ _ c hc hcP A hA hcard
  obtain ⟨M₁,K₁,hroot⟩ := h1 c hc hcP A hA hcard
  obtain ⟨M₂,K₂,hexcess⟩ := h2 c hc hcP A hA hcard
  let T := max (max M₁ M₂) (max 3 (max c ((∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p)))))
  refine ⟨T,K₁+K₂+(T+1),?_⟩
  intro a S
  dsimp only
  intro ha hSA hcap hprime hb hsum hdyadic q hq p r hp hr hd hlarge
  have h₁T : M₁ ≤ T := (le_max_left _ _).trans (le_max_left _ _)
  have h₂T : M₂ ≤ T := (le_max_right _ _).trans (le_max_left _ _)
  have h₃T : 3 ≤ T := (le_max_left _ _).trans (le_max_right _ _)
  have hCT : max c ((∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p))) ≤ T := (le_max_right _ _).trans (le_max_right _ _)
  have hB : 0 < a ∧ Odd c ∧ (∀ q ∈ S, q.Prime ∧ 3 ≤ q) ∧
      (∏ p ∈ (2^a*c).primeFactors, (1 + p ^ (2^a*c).factorization p)) * (∏ q ∈ S, (1+q)) = (2*(2^a*c)) * (∏ q ∈ S, q) :=
    ⟨by omega,hc,fun v hv => ⟨(hprime v hv).1, (Finset.mem_Icc.mp (hcap hv)).1⟩,hb⟩
  have hR : (((S.filter (M₁ < ·)).filter (· ∣ 1+2^a))).card ≤ K₁ := by
    simpa [Finset.filter_filter, and_comm] using
      (hroot a S ha hSA hcap hprime hb hsum hdyadic ⟨q,hq,p,r,hp,hr,hd,h₁T.trans_lt hlarge⟩)
  have hE := hexcess a S ha hSA hcap hprime hb hsum hdyadic
    ⟨q,hq,p,r,hp,hr,hd,h₂T.trans_lt hlarge⟩
  have hR' := (roots_mono (S := S) (a := a) h₁T).trans hR
  have hE' := (excess_mono (S := S) h₂T).trans hE
  rw [mersenne_image_count S (fun v hv hM => (hdyadic v hv hM).2)]
  exact (full_mersenne_bound hB hCT h₃T).trans
    (Nat.add_le_add_right (Nat.add_le_add hR' hE') _)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R3_H1_R1_H3_R3_H4_R1
