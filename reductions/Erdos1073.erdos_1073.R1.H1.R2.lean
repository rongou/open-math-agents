import OMAReductions.R_Erdos1073_erdos_1073_R1

/-!
# First witnesses and individual factorials in the semiprime part of Erdős 1073

For each pair of distinct primes take its least common witness. Up to scale
t^k the hypotheses control the number of such indices and the number of
prime divisors at any one index outside short endpoint ranges. Wilson
reflection bounds the exceptional products uniformly in k. The resulting
count is at most 14 t^3 for all sufficiently large t, for each fixed k.
The lemma necessary proves the reverse implication as well.
-/
-- Credit: @Eloitor

namespace OMA.R_Erdos1073_erdos_1073_R1_H1_R2

open Nat Filter Asymptotics
open scoped Classical

/- Use the scale t^k, with k arbitrary. The first estimate counts indices, once
   each even when many pairs first appear there. The second concerns just one
   factorial at a time. Both omit the range of short factorials and the upper
   endpoint strip, which are handled below without either estimate. -/

-- The number of indices introducing a new pair with larger prime far from n.
def H1 : Prop :=
  ∀ k : ℕ, ∀ᶠ t : ℕ in atTop,
    ((Finset.range (t ^ k)).filter fun n => t < n ∧
      ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < t ^ k ∧ n + t < q ∧
        p * q ∣ n ! + 1 ∧ ∀ m < n, ¬ p * q ∣ m ! + 1).card ≤ t

-- A uniform bound on the number of medium-sized prime divisors at one index.
def H2 : Prop :=
  ∀ k : ℕ, ∀ᶠ t : ℕ in atTop, ∀ n : ℕ, t < n →
    ((n ! + 1).primeFactors.filter fun p => n + t < p ∧ p < t ^ k).card ≤ t

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/proofs/mse-1838931.R1.H1.lean#L20-L36 (via LTS Wiki)
lemma reflection (p n : ℕ) [Fact p.Prime] (hn : n < p) :
    (n.factorial : ZMod p) * (p - 1 - n).factorial = (-1) ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hn' : n < p := by omega
    have hsub : p - 1 - n = (p - 1 - (n + 1)) + 1 := by omega
    have hc : ((p - 1 - n : ℕ) : ZMod p) = -((n + 1 : ℕ) : ZMod p) := by
      rw [Nat.cast_sub (by omega : n ≤ p - 1), Nat.cast_sub (by omega : 1 ≤ p)]
      simp [sub_eq_add_neg]
    have he : ((n + 1).factorial : ZMod p) * (p - 1 - (n + 1)).factorial =
        -((n.factorial : ZMod p) * (p - 1 - n).factorial) := by
      rw [Nat.factorial_succ, Nat.cast_mul]
      conv_rhs => rw [hsub, Nat.factorial_succ, Nat.cast_mul, ← hsub, hc]
      ring
    rw [he, ih hn', pow_succ]
    ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/proofs/mse-1838931.R1.H1.lean#L38-L40 (via LTS Wiki)
lemma prime_above {p q : ℕ} (hp : p.Prime) (h : p ∣ q.factorial + 1) : q < p := by
  by_contra! hle
  exact hp.not_dvd_one ((Nat.dvd_add_right (hp.dvd_factorial.mpr hle)).mp h)

-- Every prime factor exceeds n, so the product of r distinct ones is
-- at least (n+1)^r. The minus case includes the zero value at n = 1.
lemma factor_bound {n a : ℕ} (ha : a = n ! + 1 ∨ a = n.factorial - 1) :
    a.primeFactors.card ≤ n + 1 := by
  by_cases hn : n = 0
  · subst n
    rcases ha with rfl | rfl
    · change (2 : ℕ).primeFactors.card ≤ 1
      simp [Nat.prime_two.primeFactors]
    · simp
  by_cases hz : a = 0
  · simp [hz]
  have hlarge (p : ℕ) (hp : p ∈ a.primeFactors) : n + 1 ≤ p := by
    obtain ⟨hp', hd, _⟩ := Nat.mem_primeFactors.mp hp
    rcases ha with h | h
    · exact prime_above hp' (h ▸ hd)
    · rw [h] at hd
      by_contra! hle
      have hsub := Nat.dvd_sub (hp'.dvd_factorial.mpr (by omega : p ≤ n)) hd
      rw [show n.factorial - (n.factorial - 1) = 1 by have := factorial_pos n; omega] at hsub
      exact hp'.not_dvd_one hsub
  apply (Nat.pow_le_pow_iff_right (by omega : 1 < n + 1)).mp
  calc
    (n + 1) ^ a.primeFactors.card ≤ ∏ p ∈ a.primeFactors, p :=
      Finset.pow_card_le_prod _ (fun p => p) _ hlarge
    _ ≤ a := Nat.le_of_dvd (Nat.pos_of_ne_zero hz) (Nat.prod_primeFactors_dvd a)
    _ ≤ (n + 1)! := by
      rw [factorial_succ, add_mul, one_mul]
      have hpos : 0 < n * n ! := Nat.mul_pos (by omega) (factorial_pos n)
      omega
    _ ≤ (n + 1) ^ (n + 1) := factorial_le_pow _

lemma reflected_factor {q n d : ℕ} (hq : q.Prime) (he : n + d + 1 = q)
    (hd : 0 < d) (h : q ∣ n ! + 1) :
    q ∈ (d ! + 1).primeFactors ∪ (d.factorial - 1).primeFactors := by
  let : Fact q.Prime := ⟨hq⟩
  have hn : (n ! : ZMod q) = -1 := by
    rw [eq_neg_iff_add_eq_zero, ← Nat.cast_one, ← Nat.cast_add]
    exact (ZMod.natCast_eq_zero_iff _ _).mpr h
  have hr := reflection q d (by omega)
  rw [show q - 1 - d = n by omega, hn, pow_succ, mul_neg_one, mul_neg_one] at hr
  have hr' := neg_injective hr
  rw [Finset.mem_union, Nat.mem_primeFactors, Nat.mem_primeFactors]
  rcases Nat.even_or_odd d with hpar | hpar
  · have hd2 : 2 ≤ d := by obtain ⟨a, ha⟩ := hpar; omega
    have hf : 2 ≤ d ! := factorial_two ▸ factorial_le hd2
    refine Or.inr ⟨hq, ?_, by omega⟩
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub (by omega : 1 ≤ d !),
      Nat.cast_one, hr', hpar.neg_one_pow, sub_self]
  · refine Or.inl ⟨hq, ?_, by omega⟩
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_one, hr',
      hpar.neg_one_pow, neg_add_cancel]

-- A quadratic bound for all incidences of indices with nearby primes,
-- independent of any cutoff on the primes themselves.
lemma endpoint_pairs (t : ℕ) :
    ∃ B : Finset (ℕ × ℕ), B.card ≤ t * (2 * t) ∧
      ∀ n q : ℕ, q.Prime → n + 1 < q → q ≤ n + t → q ∣ n ! + 1 → (n, q) ∈ B := by
  let F (d : ℕ) := ((d ! + 1).primeFactors ∪ (d.factorial - 1).primeFactors).image
    (fun q => (q - 1 - d, q))
  refine ⟨(Finset.range t).biUnion F, ?_, ?_⟩
  · have hF (d : ℕ) (hd : d ∈ Finset.range t) : (F d).card ≤ 2 * t := by
      have hdt := Finset.mem_range.mp hd
      apply Finset.card_image_le.trans
      apply (Finset.card_union_le _ _).trans
      have h₁ := factor_bound (n := d) (a := d ! + 1) (.inl rfl)
      have h₂ := factor_bound (n := d) (a := d.factorial - 1) (.inr rfl)
      omega
    simpa only [Finset.card_range] using
      Finset.card_biUnion_le_card_mul (Finset.range t) F (2 * t) hF
  · intro n q hq h₁ h₂ hdiv
    refine Finset.mem_biUnion.mpr ⟨q - 1 - n, Finset.mem_range.mpr (by omega), ?_⟩
    exact Finset.mem_image.mpr ⟨q, reflected_factor hq (by omega) (by omega) hdiv,
      Prod.ext (by dsimp; omega) rfl⟩

-- Unconditional. Each incidence (n,q) leaves at most t choices for p.
lemma endpoint_products (t : ℕ) :
    ∃ E : Finset ℕ, E.card ≤ 2 * t ^ 3 ∧
      ∀ p q n : ℕ, p.Prime → q.Prime → p < q → q ≤ n + t →
        p * q ∣ n ! + 1 → p * q ∈ E := by
  obtain ⟨B, hB, hnear⟩ := endpoint_pairs t
  let F (a : ℕ × ℕ) := (Finset.Ioc a.1 (a.1 + t)).image fun p => p * a.2
  refine ⟨B.biUnion F, ?_, ?_⟩
  · have hF (a : ℕ × ℕ) (_ : a ∈ B) : (F a).card ≤ t := by
      apply Finset.card_image_le.trans
      rw [Nat.card_Ioc]
      omega
    calc
      (B.biUnion F).card ≤ B.card * t := Finset.card_biUnion_le_card_mul B F t hF
      _ ≤ t * (2 * t) * t := Nat.mul_le_mul_right _ hB
      _ = 2 * t ^ 3 := by ring
  · intro p q n hp hq hpq hqnt hd
    have hnp := prime_above hp (dvd_trans (dvd_mul_right p q) hd)
    have hpair := hnear n q hq (by omega) hqnt (dvd_trans (dvd_mul_left q p) hd)
    exact Finset.mem_biUnion.mpr ⟨(n, q), hpair, Finset.mem_image.mpr
      ⟨p, Finset.mem_Ioc.mpr ⟨hnp, hpq.le.trans hqnt⟩, rfl⟩⟩

lemma local_count {n t X : ℕ} (ht : 1 ≤ t)
    (h : t < n → ((n ! + 1).primeFactors.filter fun p => n + t < p ∧ p < X).card ≤ t) :
    ((n ! + 1).primeFactors.filter fun p => p < X).card ≤ 2 * t := by
  by_cases hn : t < n
  · have hs : ((n ! + 1).primeFactors.filter fun p => p < X) ⊆
        Finset.Ioc n (n + t) ∪
          ((n ! + 1).primeFactors.filter fun p => n + t < p ∧ p < X) := by
      intro p hp
      obtain ⟨hmem, hlt⟩ := Finset.mem_filter.mp hp
      have hnp := prime_above (Nat.prime_of_mem_primeFactors hmem)
        (Nat.dvd_of_mem_primeFactors hmem)
      rcases le_or_gt p (n + t) with hle | hgt
      · exact Finset.mem_union_left _ (Finset.mem_Ioc.mpr ⟨hnp, hle⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hmem, hgt, hlt⟩)
    apply (Finset.card_le_card hs).trans
    apply (Finset.card_union_le _ _).trans
    rw [Nat.card_Ioc]
    have := h hn
    omega
  · apply (Finset.card_filter_le _ _).trans
    have := factor_bound (n := n) (a := n ! + 1) (.inl rfl)
    omega

-- Apart from the endpoint products, a linear number of indices suffices.
lemma witness_cover {t X : ℕ} (ht : 2 ≤ t)
    (hnew : ((Finset.range X).filter fun n => t < n ∧
      ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < X ∧ n + t < q ∧
        p * q ∣ n ! + 1 ∧ ∀ m < n, ¬ p * q ∣ m ! + 1).card ≤ t) :
    ∃ S E : Finset ℕ, S.card ≤ 3 * t ∧ E.card ≤ 2 * t ^ 3 ∧
      ∀ p q : ℕ, p.Prime → q.Prime → p < q → q < X → p * q ∉ E →
        (∃ n : ℕ, p * q ∣ n ! + 1) → ∃ n ∈ S, p * q ∣ n ! + 1 := by
  obtain ⟨E, hE, hnear⟩ := endpoint_products t
  let A := (Finset.range X).filter fun n => t < n ∧
      ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < X ∧ n + t < q ∧
        p * q ∣ n ! + 1 ∧ ∀ m < n, ¬ p * q ∣ m ! + 1
  change A.card ≤ t at hnew
  refine ⟨Finset.range (t + 1) ∪ A, E, ?_, hE, ?_⟩
  · apply (Finset.card_union_le _ _).trans
    rw [Finset.card_range]
    omega
  · intro p q hp hq hpq hqX hout hex
    let n := Nat.find hex
    have hn : p * q ∣ n ! + 1 := Nat.find_spec hex
    have hnp := prime_above hp (dvd_trans (dvd_mul_right p q) hn)
    refine ⟨n, ?_, hn⟩
    rw [Finset.mem_union, Finset.mem_range]
    by_cases hnt : n ≤ t
    · exact Or.inl (by omega)
    have hgt : n + t < q := lt_of_not_ge fun hle => hout (hnear p q n hp hq hpq hle hn)
    exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega,
        p, q, hp, hq, hpq, hqX, hgt, hn, fun _ hm => Nat.find_min hex hm⟩)

-- Bound the union of the images of the Cartesian squares of the factor sets.
lemma count_products {S E : Finset ℕ} {s : Set ℕ} {t X : ℕ}
    (hS : S.card ≤ 3 * t) (hE : E.card ≤ 2 * t ^ 3)
    (hcover : ∀ p q : ℕ, p.Prime → q.Prime → p < q → q < X → p * q ∉ E →
        (∃ n : ℕ, p * q ∣ n ! + 1) → ∃ n ∈ S, p * q ∣ n ! + 1)
    (hf : ∀ n : ℕ, ((n ! + 1).primeFactors.filter fun p => p < X).card ≤ 2 * t)
    (hs : ∀ u ∈ s, ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < X ∧
        u = p * q ∧ ∃ n : ℕ, p * q ∣ n ! + 1) :
    s.ncard ≤ 14 * t ^ 3 := by
  let P (n : ℕ) := (n ! + 1).primeFactors.filter fun p => p < X
  let U (n : ℕ) := (P n ×ˢ P n).image fun a => a.1 * a.2
  have hsub : s ⊆ (↑(E ∪ S.biUnion U) : Set ℕ) := by
    intro u hu
    obtain ⟨p, q, hp, hq, hpq, hqX, rfl, hex⟩ := hs u hu
    apply Finset.mem_union.mpr
    by_cases h : p * q ∈ E
    · exact Or.inl h
    right
    obtain ⟨n, hn, hd⟩ := hcover p q hp hq hpq hqX h hex
    have mem (r : ℕ) (hr : r.Prime) (hrX : r < X) (hdiv : r ∣ p * q) : r ∈ P n :=
      Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hr, dvd_trans hdiv hd,
        Nat.succ_ne_zero _⟩, hrX⟩
    exact Finset.mem_biUnion.mpr ⟨n, hn, Finset.mem_image.mpr ⟨(p,q),
      Finset.mem_product.mpr ⟨mem p hp (hpq.trans hqX) (dvd_mul_right p q),
        mem q hq hqX (dvd_mul_left q p)⟩, rfl⟩⟩
  have hU (n : ℕ) (_ : n ∈ S) : (U n).card ≤ (2 * t) * (2 * t) := by
    apply Finset.card_image_le.trans
    rw [Finset.card_product]
    exact Nat.mul_le_mul (hf n) (hf n)
  calc
    s.ncard ≤ (↑(E ∪ S.biUnion U) : Set ℕ).ncard :=
      Set.ncard_le_ncard hsub (Finset.finite_toSet _)
    _ = (E ∪ S.biUnion U).card := Set.ncard_coe_finset _
    _ ≤ E.card + (S.biUnion U).card := Finset.card_union_le _ _
    _ ≤ 2 * t ^ 3 + S.card * (2 * t * (2 * t)) :=
      Nat.add_le_add hE (Finset.card_biUnion_le_card_mul S U _ hU)
    _ ≤ 2 * t ^ 3 + 3 * t * (2 * t * (2 * t)) :=
      Nat.add_le_add (le_refl _) (Nat.mul_le_mul_right _ hS)
    _ = 14 * t ^ 3 := by ring

-- Pass from fixed powers of t to all cutoffs using the integer root of x.
lemma scale_bound {c : ℕ → ℕ}
    (hb : ∀ k : ℕ, ∀ᶠ t : ℕ in atTop, ∀ x ≤ t ^ k, c x ≤ 14 * t ^ 3)
    (j : ℕ) (hj : 1 ≤ j) : ∀ᶠ x : ℕ in atTop, c x ^ j ≤ x := by
  let a := 4 * j
  have ha : a ≠ 0 := by unfold a; omega
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hb (2 * a))
  filter_upwards [eventually_ge_atTop (max N 14 ^ a)] with x hx
  let t := Nat.nthRoot a x
  have ht : max N 14 ≤ t := (Nat.le_nthRoot_iff ha).mpr hx
  have ht14 : 14 ≤ t := (le_max_right _ _).trans ht
  have hx' : x ≤ t ^ (2 * a) := by
    rw [pow_mul]
    exact (Nat.lt_pow_nthRoot_add_one ha x).le.trans
      (Nat.pow_le_pow_left (show t + 1 ≤ t ^ 2 by nlinarith) _)
  have hc : c x ≤ t ^ 4 := by
    calc
      c x ≤ 14 * t ^ 3 := hN t ((le_max_left _ _).trans ht) x hx'
      _ ≤ t * t ^ 3 := Nat.mul_le_mul_right _ ht14
      _ = t ^ 4 := by ring
  calc
    c x ^ j ≤ (t ^ 4) ^ j := Nat.pow_le_pow_left hc j
    _ = t ^ a := (pow_mul t 4 j).symm
    _ ≤ x := Nat.pow_nthRoot_le (.inl ha)

-- Adapted to an arbitrary natural count with c x ≤ x.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/proofs/Erdos1073.erdos_1073.R2.H1.lean#L7-L71 (via LTS Wiki)
lemma to_littleO (c : ℕ → ℕ) (hc : ∀ x, c x ≤ x)
    (hcore : ∀ j : ℕ, 1 ≤ j → ∀ᶠ x : ℕ in atTop, c x ^ j ≤ x) :
    ∃ o : ℕ → ℝ, o =o[atTop] (1 : ℕ → ℝ) ∧ ∀ x, (c x : ℝ) ≤ (x : ℝ) ^ o x := by
  refine ⟨fun x => if 2 ≤ x ∧ 1 ≤ c x then Real.log (c x) / Real.log x else 0, ?_, ?_⟩
  · rw [show (1 : ℕ → ℝ) = fun _ => (1 : ℝ) from rfl, isLittleO_one_iff, Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨j, hj⟩ := exists_nat_gt (1 / ε)
    have hj0 : (0:ℝ) < j := lt_trans (by positivity) hj
    have hj1 : 1 ≤ j := by
      have : 0 < j := by exact_mod_cast hj0
      omega
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hcore j hj1)
    refine ⟨max N 2, fun x hx => ?_⟩
    have hxN : N ≤ x := le_trans (le_max_left _ _) hx
    rw [Real.dist_eq, sub_zero]
    try dsimp only
    split_ifs with h
    · obtain ⟨hx2, hc1⟩ := h
      have hlx : 0 < Real.log x := Real.log_pos (by exact_mod_cast hx2)
      have hlc : 0 ≤ Real.log (c x) := Real.log_nonneg (by exact_mod_cast hc1)
      have hpow := hN x hxN
      have h1 : (j : ℝ) * Real.log (c x) ≤ Real.log x := by
        rw [← Real.log_pow]
        apply Real.log_le_log (by positivity)
        exact_mod_cast hpow
      rw [abs_of_nonneg (div_nonneg hlc hlx.le), div_lt_iff₀ hlx]
      have hjε : 1 < ε * j := by
        rw [div_lt_iff₀ hε] at hj
        linarith
      nlinarith
    · simpa using hε
  · intro x
    try dsimp only
    split_ifs with h
    · obtain ⟨hx2, hc1⟩ := h
      have hx0 : (0:ℝ) < x := by exact_mod_cast (show 0 < x by omega)
      have hc0 : (0:ℝ) < c x := by exact_mod_cast hc1
      rw [Real.rpow_def_of_pos hx0]
      have hlx : Real.log x ≠ 0 := (Real.log_pos (by exact_mod_cast hx2)).ne'
      rw [mul_div_cancel₀ _ hlx, Real.exp_log hc0]
    · rw [Real.rpow_zero]
      push Not at h
      by_cases hx2 : 2 ≤ x
      · have := h hx2
        have h0 : c x = 0 := by omega
        rw [h0]; norm_num
      · have hcx : c x ≤ x := hc x
        have : (c x : ℝ) ≤ x := by exact_mod_cast hcx
        have : (x : ℝ) ≤ 1 := by exact_mod_cast (show x ≤ 1 by omega)
        linarith

-- Conversely the proposed estimates lose nothing. At the larger cutoff
-- t^(2k+1), the target forces strictly fewer than t products, even if the
-- original primes are bounded separately by t^k.
lemma small_product_set (h : OMA.R_Erdos1073_erdos_1073_R1.H1) (k : ℕ) :
    ∀ᶠ t : ℕ in atTop, ∃ A : Set ℕ, A.Finite ∧ A.ncard < t ∧
      ∀ p q n : ℕ, p.Prime → q.Prime → p ≠ q → p < t ^ k → q < t ^ k →
        p * q ∣ n ! + 1 → p * q ∈ A := by
  obtain ⟨o, ho, hb⟩ := h
  let a := 2 * k + 1
  have htend : Tendsto o atTop (nhds 0) := by
    rw [show (1 : ℕ → ℝ) = fun _ => (1 : ℝ) from rfl, isLittleO_one_iff] at ho
    exact ho
  have hlim : Tendsto (fun x => (a : ℝ) * o x) atTop (nhds 0) := by
    simpa using htend.const_mul (a : ℝ)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hlim.eventually (gt_mem_nhds zero_lt_one))
  filter_upwards [eventually_ge_atTop N, eventually_ge_atTop (2 : ℕ)] with t ht ht2
  let A : Set ℕ := {u | u < t ^ a ∧ u.Composite ∧
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ u = p * q ∧
      ∃ n, n ! + 1 ≡ 0 [MOD u]}
  refine ⟨A, (Set.finite_Iio _).subset (fun u hu => hu.1), ?_, ?_⟩
  · have he : (a : ℝ) * o (t ^ a) < 1 :=
      hN _ (ht.trans (le_self_pow (by unfold a; omega : a ≠ 0) t))
    have ht' : (1 : ℝ) < t := by exact_mod_cast ht2
    have hc : (A.ncard : ℝ) < t := by
      calc
        (A.ncard : ℝ) ≤ ((t ^ a : ℕ) : ℝ) ^ o (t ^ a) := hb _
        _ = (t : ℝ) ^ ((a : ℝ) * o (t ^ a)) := by
          rw [Nat.cast_pow, Real.rpow_natCast_mul (by positivity)]
        _ < (t : ℝ) ^ (1 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt ht' he
        _ = (t : ℝ) := Real.rpow_one _
    exact_mod_cast hc
  · intro p q n hp hq hpq hpX hqX hd
    have hlt : p * q < t ^ a := by
      calc
        p * q < t ^ k * t ^ k := Nat.mul_lt_mul_of_lt_of_lt hpX hqX
        _ = t ^ (k + k) := (pow_add _ _ _).symm
        _ ≤ t ^ a := Nat.pow_le_pow_right (by omega) (by unfold a; omega)
    exact ⟨hlt, ⟨hp.one_lt.trans_le (Nat.le_mul_of_pos_right _ hq.pos),
      Nat.not_prime_mul hp.ne_one hq.ne_one⟩, p, q, hp, hq, hpq, rfl,
        n, Nat.modEq_zero_iff_dvd.mpr hd⟩

lemma necessary (h : OMA.R_Erdos1073_erdos_1073_R1.H1) : H1 ∧ H2 := by
  constructor
  · intro k
    filter_upwards [small_product_set h k] with t ht
    obtain ⟨A, hfin, hlt, hmem⟩ := ht
    let B := (Finset.range (t ^ k)).filter fun n => t < n ∧
      ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < t ^ k ∧ n + t < q ∧
        p * q ∣ n ! + 1 ∧ ∀ m < n, ¬ p * q ∣ m ! + 1
    have hsel (n : ℕ) (hn : n ∈ B) :
        ∃ u ∈ A, u ∣ n ! + 1 ∧ ∀ m < n, ¬ u ∣ m ! + 1 := by
      obtain ⟨_, _, p, q, hp, hq, hpq, hqX, _, hd, hmin⟩ := Finset.mem_filter.mp hn
      exact ⟨p * q, hmem p q n hp hq hpq.ne (hpq.trans hqX) hqX hd, hd, hmin⟩
    choose! f hf hd hfirst using hsel
    have hinj : Set.InjOn f (B : Set ℕ) := by
      intro i hi j hj he
      rcases lt_trichotomy i j with hij | hij | hij
      · exact (hfirst j hj i hij (he ▸ hd i hi)).elim
      · exact hij
      · exact (hfirst i hi j hij (he.symm ▸ hd j hj)).elim
    have hcard := Set.ncard_le_ncard_of_injOn f hf hinj hfin
    rw [Set.ncard_coe_finset] at hcard
    exact hcard.trans hlt.le
  · intro k
    filter_upwards [small_product_set h k] with t ht
    obtain ⟨A, hfin, hlt, hmem⟩ := ht
    intro n _
    let P := (n ! + 1).primeFactors.filter fun p => n + t < p ∧ p < t ^ k
    change P.card ≤ t
    rcases P.eq_empty_or_nonempty with hP | ⟨p, hp⟩
    · simp [hP]
    obtain ⟨hpf, _, hpX⟩ := Finset.mem_filter.mp hp
    have hp' := Nat.prime_of_mem_primeFactors hpf
    have hmap (q : ℕ) (hq : q ∈ P.erase p) : p * q ∈ A := by
      obtain ⟨hqp, hqP⟩ := Finset.mem_erase.mp hq
      obtain ⟨hqf, _, hqX⟩ := Finset.mem_filter.mp hqP
      have hq' := Nat.prime_of_mem_primeFactors hqf
      apply hmem p q n hp' hq' hqp.symm hpX hqX
      exact ((Nat.coprime_primes hp' hq').mpr hqp.symm).mul_dvd_of_dvd_of_dvd
        (Nat.dvd_of_mem_primeFactors hpf) (Nat.dvd_of_mem_primeFactors hqf)
    have hcard := Set.ncard_le_ncard_of_injOn (s := (P.erase p : Set ℕ))
      (fun q => p * q) hmap (fun _ _ _ _ he => Nat.eq_of_mul_eq_mul_left hp'.pos he) hfin
    rw [Set.ncard_coe_finset, Finset.card_erase_of_mem hp] at hcard
    omega

theorem main : H1 → H2 → OMA.R_Erdos1073_erdos_1073_R1.H1 := by
  intro h₁ h₂
  let A (x : ℕ) : Set ℕ := {u | u < x ∧ u.Composite ∧
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ u = p * q ∧
      ∃ n, n ! + 1 ≡ 0 [MOD u]}
  refine to_littleO (fun x => (A x).ncard) ?_ (scale_bound ?_)
  · intro x
    have hs : A x ⊆ (Finset.range x : Set ℕ) := fun _ hu => Finset.mem_range.mpr hu.1
    simpa only [Set.ncard_coe_finset, Finset.card_range] using
      Set.ncard_le_ncard hs (Finset.range x).finite_toSet
  · intro k
    filter_upwards [h₁ k, h₂ k, eventually_ge_atTop (2 : ℕ)] with t hnew hfac ht
    intro x hx
    obtain ⟨S, E, hS, hE, hcover⟩ := witness_cover ht hnew
    refine count_products hS hE hcover (fun n => local_count (by omega) (hfac n)) ?_
    intro u hu
    obtain ⟨hux, _, p, q, hp, hq, hpq, rfl, n, hn⟩ := hu
    have huX := hux.trans_le hx
    have hd := Nat.modEq_zero_iff_dvd.mp hn
    rcases lt_or_gt_of_ne hpq with h | h
    · exact ⟨p, q, hp, hq, h, (Nat.le_mul_of_pos_left q hp.pos).trans_lt huX, rfl, n, hd⟩
    · exact ⟨q, p, hq, hp, h, (Nat.le_mul_of_pos_right p hq.pos).trans_lt huX,
        mul_comm _ _, n, by rwa [mul_comm]⟩

end OMA.R_Erdos1073_erdos_1073_R1_H1_R2
