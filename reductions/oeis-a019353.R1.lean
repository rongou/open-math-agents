import OMAStatements.S_oeis_a019353

namespace OMA.R_oeis_a019353_R1

open OMA.S_oeis_a019353 Finset Filter

/-- Density estimate for the sieve inspecting only prime divisors up to log₂ N. -/
def H1 : Prop := Tendsto (fun N : ℕ =>
  (((range (N+1)).filter (fun p => p.Prime ∧ p ≠ 3 ∧ ¬ 3 ∣ p-1 ∧
    ∀ q ∈ (p-1).primeFactors, q ≤ Nat.log 2 N →
      (3 : ZMod p)^((p-1)/q) ≠ 1)).card : ℝ) /
      ((3/5 : ℝ)*artinConst*(primePi N : ℝ))) atTop (nhds 1)

/-- The intermediate obstructions have relative density zero. Both the index
prime and its complementary exponent are bounded away from the small ranges. -/
def H2 : Prop := Tendsto (fun N : ℕ =>
  (((range (N+1)).filter (fun p => p.Prime ∧ p ≠ 3 ∧ ¬ 3 ∣ p-1 ∧
    ∃ q ∈ (p-1).primeFactors, Nat.log 2 N < q ∧
      (primePi N).sqrt.sqrt < (p-1)/q ∧ (3 : ZMod p)^((p-1)/q) = 1)).card : ℝ) /
      (primePi N : ℝ)) atTop (nhds 0)

lemma three_ne_zero {p : ℕ} (hp : p.Prime) (hne : p ≠ 3) : (3 : ZMod p) ≠ 0 := by
  intro h
  have d := (ZMod.natCast_eq_zero_iff 3 p).mp (by simpa using h)
  exact hne ((Nat.prime_three.eq_one_or_self_of_dvd p d).resolve_left hp.ne_one)

lemma cube_generator (p : ℕ) (hp : p.Prime) :
    orderOf (27 : ZMod p) = p-1 ↔ p ≠ 3 ∧ ¬ 3 ∣ p-1 ∧ orderOf (3 : ZMod p) = p-1 := by
  by_cases he : p = 3
  · subst p
    rw [show (27 : ZMod 3) = 0 by decide, orderOf_zero]
    decide
  let : Fact p.Prime := ⟨hp⟩
  have hn : 0 < p-1 := by have := hp.two_le; omega
  have hd := ZMod.orderOf_dvd_card_sub_one (three_ne_zero hp he)
  have cube : (27 : ZMod p) = (3 : ZMod p)^3 := by ring
  rw [cube]
  constructor
  · intro h
    have ord := (orderOf_pow_dvd (x := (3 : ZMod p)) 3)
    rw [h] at ord
    have eq := Nat.dvd_antisymm hd ord
    refine ⟨he, ?_, eq⟩
    intro d
    rw [orderOf_pow_of_dvd (by decide : 3 ≠ 0) (eq ▸ d), eq] at h
    omega
  · rintro ⟨_, nd, h⟩
    have c : (orderOf (3 : ZMod p)).Coprime 3 := by
      rw [h, Nat.coprime_comm, Nat.prime_three.coprime_iff_not_dvd]
      exact nd
    exact c.orderOf_pow.trans h

lemma generator_test (p : ℕ) (hp : p.Prime) (hne : p ≠ 3) :
    orderOf (3 : ZMod p) = p-1 ↔
    ∀ q ∈ (p-1).primeFactors, (3 : ZMod p)^((p-1)/q) ≠ 1 := by
  let : Fact p.Prime := ⟨hp⟩
  have hn : 0 < p-1 := by have := hp.two_le; omega
  constructor
  · intro h q hq hpow
    have hdiv := orderOf_dvd_of_pow_eq_one hpow
    rw [h] at hdiv
    have prime := Nat.prime_of_mem_primeFactors hq
    have d := Nat.dvd_of_mem_primeFactors hq
    have low := Nat.div_pos (Nat.le_of_dvd hn d) prime.pos
    exact (Nat.not_le_of_lt (Nat.div_lt_self hn prime.one_lt)) (Nat.le_of_dvd low hdiv)
  · intro h
    apply orderOf_eq_of_pow_and_pow_div_prime hn (ZMod.pow_card_sub_one_eq_one (three_ne_zero hp hne))
    intro q hq hd
    exact h q (Nat.mem_primeFactors.mpr ⟨hq, hd, hn.ne'⟩)

/-- All primes with a given positive complementary exponent j divide 3^j-1.
The product of their distinct prime factors already grows at least as 2^card. -/
lemma factors_bound (j : ℕ) : (3^j-1).primeFactors.card ≤ 2*j := by
  by_cases h : j=0
  · simp [h]
  have pos : 1 < 3^j := one_lt_pow₀ (by decide) h
  let f := (3^j-1).primeFactors
  have lower : 2^f.card ≤ ∏ p ∈ f, p := by
    simpa using (Finset.prod_le_prod' (s := f) (f := fun _ => 2) (g := id)
      (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le))
  have upper := Nat.le_of_dvd (by omega : 0 < 3^j-1) (Nat.prod_primeFactors_dvd (3^j-1))
  have bound : (2:ℕ)^f.card ≤ 2^(2*j) := calc
    _ ≤ ∏ p ∈ f, p := lower
    _ ≤ 3^j-1 := upper
    _ ≤ 3^j := Nat.sub_le _ _
    _ ≤ (2^2)^j := Nat.pow_le_pow_left (by decide) _
    _ = _ := (pow_mul _ _ _).symm
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp bound

lemma small_exponents (t : ℕ) :
    ((range t).biUnion (fun i => (3^(i+1)-1).primeFactors)).card ≤ 2*t^2 := by
  have h := card_biUnion_le_card_mul (range t) (fun i => (3^(i+1)-1).primeFactors)
    (2*t) (fun i hi => (factors_bound (i+1)).trans (by have := mem_range.mp hi; omega))
  simpa [pow_two, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using h

lemma mem_small_exponents {p j t : ℕ} (hp : p.Prime) (hj : 0 < j) (ht : j ≤ t)
    (h : (3 : ZMod p)^j = 1) :
    p ∈ (range t).biUnion (fun i => (3^(i+1)-1).primeFactors) := by
  have he : 1 < (3 : ℕ)^j := one_lt_pow₀ (by decide) hj.ne'
  have hm : 1 ≡ 3^j [MOD p] := (ZMod.natCast_eq_natCast_iff ..).mp (by simpa using h.symm)
  refine mem_biUnion.mpr ⟨j-1, mem_range.mpr (by omega), ?_⟩
  rw [show j-1+1 = j by omega]
  exact Nat.mem_primeFactors.mpr ⟨hp, (Nat.modEq_iff_dvd' (by omega)).mp hm, by omega⟩

/-- Relative to all primes, the exceptional set bounded by the short exponents
has vanishing density. This only uses infinitude of primes. -/
lemma negligible : Tendsto (fun N : ℕ =>
    (2 * ((primePi N).sqrt.sqrt : ℝ)^2) / primePi N) atTop (nhds 0) := by
  have eq (N : ℕ) : primePi N = N.primeCounting := Nat.primesLE_card_eq_primeCounting N
  have piTop : Tendsto primePi atTop atTop := by simpa only [funext eq] using Nat.tendsto_primeCounting
  have sqrtTop : Tendsto Nat.sqrt atTop atTop := tendsto_atTop.mpr fun b =>
    (eventually_ge_atTop (b*b)).mono fun _ h => Nat.le_sqrt.mpr h
  have top : Tendsto (fun N => ((primePi N).sqrt : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (sqrtTop.comp piTop)
  have upper : Tendsto (fun N => (2:ℝ)/((primePi N).sqrt : ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop top
  apply squeeze_zero' (Eventually.of_forall fun _ => by positivity) _ upper
  filter_upwards [piTop.eventually_ge_atTop 1] with N hN
  have hs : 0 < (primePi N).sqrt := Nat.le_sqrt.mpr (by simpa using hN : 1*1 ≤ primePi N)
  have hx : ((primePi N).sqrt.sqrt : ℝ)^2 ≤ (primePi N).sqrt := by exact_mod_cast Nat.sqrt_le' _
  have hy : ((primePi N).sqrt : ℝ)^2 ≤ primePi N := by exact_mod_cast Nat.sqrt_le' _
  rw [div_le_div_iff₀ (by exact_mod_cast hN : (0:ℝ) < primePi N) (by exact_mod_cast hs)]
  nlinarith [mul_le_mul_of_nonneg_right hx (Nat.cast_nonneg (α:=ℝ) (primePi N).sqrt)]

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a019353.main := by
  classical
  intro hSmall hMiddle
  let S (N : ℕ) := (range (N+1)).filter (fun p => p.Prime ∧ p ≠ 3 ∧ ¬ 3 ∣ p-1 ∧
    ∀ q ∈ (p-1).primeFactors, q ≤ Nat.log 2 N → (3 : ZMod p)^((p-1)/q) ≠ 1)
  let M (N : ℕ) := (range (N+1)).filter (fun p => p.Prime ∧ p ≠ 3 ∧ ¬ 3 ∣ p-1 ∧
    ∃ q ∈ (p-1).primeFactors, Nat.log 2 N < q ∧
      (primePi N).sqrt.sqrt < (p-1)/q ∧ (3 : ZMod p)^((p-1)/q) = 1)
  let G (N : ℕ) := (range (N+1)).filter (fun p => p.Prime ∧ orderOf (27 : ZMod p) = p-1)
  let C := (3/5 : ℝ)*artinConst
  change Tendsto (fun N => ((S N).card : ℝ)/(C*primePi N)) atTop (nhds 1) at hSmall
  change Tendsto (fun N => ((M N).card : ℝ)/primePi N) atTop (nhds 0) at hMiddle
  have bounds (N : ℕ) : (G N).card ≤ (S N).card ∧
      (S N).card ≤ (G N).card + (M N).card + 2*(primePi N).sqrt.sqrt^2 := by
    let t := (primePi N).sqrt.sqrt
    let E := (range t).biUnion (fun i => (3^(i+1)-1).primeFactors)
    constructor
    · apply card_le_card
      intro p hp
      obtain ⟨hr, hprime, ho⟩ := mem_filter.mp hp
      obtain ⟨hne, hres, ht⟩ := (cube_generator p hprime).mp ho
      exact mem_filter.mpr ⟨hr, hprime, hne, hres, fun q hq _ => (generator_test p hprime hne).mp ht q hq⟩
    · have cover : S N ⊆ (G N ∪ M N) ∪ E := by
        intro p hp
        obtain ⟨hr, prime, hne, hres, small⟩ := mem_filter.mp hp
        by_cases ho : orderOf (3 : ZMod p) = p-1
        · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr
            ⟨hr, prime, (cube_generator p prime).mpr ⟨hne, hres, ho⟩⟩))
        rw [generator_test p prime hne] at ho
        push Not at ho
        obtain ⟨q, hq, hpow⟩ := ho
        by_cases hj : (p-1)/q ≤ t
        · have hpos : 0 < p-1 := by have := prime.two_le; omega
          exact mem_union_right _ (mem_small_exponents prime
            (Nat.div_pos (Nat.le_of_dvd hpos (Nat.dvd_of_mem_primeFactors hq))
              (Nat.prime_of_mem_primeFactors hq).pos) hj hpow)
        · have hlarge : Nat.log 2 N < q := lt_of_not_ge (fun h => small q hq h hpow)
          exact mem_union_left _ (mem_union_right _ (mem_filter.mpr
            ⟨hr, prime, hne, hres, q, hq, hlarge, lt_of_not_ge hj, hpow⟩))
      have h₁ := card_le_card cover
      have h₂ := card_union_le (G N ∪ M N) E
      have h₃ := card_union_le (G N) (M N)
      have h₄ : E.card ≤ 2*t^2 := small_exponents t
      change _ ≤ _ + _ + 2*t^2
      omega
  have diff : Tendsto (fun N => (((S N).card : ℝ) - (G N).card) / primePi N) atTop (nhds 0) := by
    apply squeeze_zero (fun N => div_nonneg (sub_nonneg.mpr (by exact_mod_cast (bounds N).1)) (by positivity))
      _ (by simpa only [add_zero] using hMiddle.add negligible)
    intro N
    rw [← add_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have h : ((S N).card : ℝ) ≤ (G N).card + (M N).card + 2*((primePi N).sqrt.sqrt : ℝ)^2 := by
      exact_mod_cast (bounds N).2
    linarith
  have lim := hSmall.sub (diff.div_const C)
  rw [zero_div, sub_zero] at lim
  apply lim.congr
  intro N
  change ((S N).card : ℝ)/(C*primePi N) - (((S N).card : ℝ)-(G N).card)/primePi N/C =
    ((G N).card : ℝ)/(C*primePi N)
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

end OMA.R_oeis_a019353_R1
