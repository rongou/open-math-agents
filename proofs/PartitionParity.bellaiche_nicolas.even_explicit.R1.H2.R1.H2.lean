import OMAReductions.R_PartitionParity_bellaiche_nicolas_even_explicit_R1_H2_R1

-- Step PartitionParity.bellaiche_nicolas.even_explicit.R1.H2.R1.H2: hypothesis H2 of reduction PartitionParity.bellaiche_nicolas.even_explicit.R1.H2.R1
-- Credit: @zepedroc

/-!
# Integers whose squarefree part has few prime factors

For `16.4 ≤ log (log y)` and `h + 1 ≤ 0.335 * log (log y)`, the number of odd `n ≤ y` with at
most `h` primes of odd exponent is at most
`3.29 y / (0.665 (log y) ^ (0.665 + 0.335 log 0.335))`.

Write `z = 0.335`, `L = log y` and `n = s ^ 2 * t` with `t` squarefree: the primes of odd
exponent of `n` are the primes of `t`. Parity is not used.

* Rankin's trick: the indicator of `ω(t) ≤ h` is at most `z ^ (ω(t) - h)`, and
  `z ^ (-h) ≤ z * L ^ (z * log (1 / z))`.
* `S(u) = ∑ z ^ ω(t)` over the squarefree `t ≤ u` satisfies
  `S(u) * log u ≤ (z * log 4 + 1 / e) * u * ∑ z ^ ω(m) / m`, from `log t = ∑_{p ∣ t} log p`,
  the Chebyshev bound `θ(v) ≤ v * log 4` of Mathlib and `log v ≤ v / e`.
* `∑ z ^ ω(m) / m ≤ ∏_{p ≤ u} (1 + z / p) ≤ exp (z * ∑_{p ≤ u} 1 / p)` and
  `∑_{p ≤ N} 1 / p ≤ log (log N) + 3 - log (log 2)`, obtained by induction from
  `∑_{p ≤ N} log p / p ≤ log N + log 4` (Legendre's formula for `N !` and `N ! ≤ N ^ N`).
* For `s ≤ log y` one has `log (y / s ^ 2) ≥ log y / 2` and `∑ 1 / s ^ 2 ≤ 2`; the `s > log y`
  contribute at most `y / ⌊log y⌋`.

The bound is proved for every `0 ≤ y` (`count_bound`): for `y < 1` the set is empty and the
right side is nonnegative. For negative `y` the right side is negative, which is why the
statement carries the hypothesis `0 < y`.

The lemma `sum_div_log_le` is taken from the merged proof of
`Erdos1141.erdos_1141.variants.mertens_third`.
-/

namespace OMA.Step_BN_count

open Finset

/-- Legendre: the sum over primes of `⌊t / p⌋ log p` is at most `log t!`.
(From proofs/Erdos1141.erdos_1141.variants.mertens_third.lean.) -/
private lemma sum_div_log_le (t : ℕ) :
    ∑ p ∈ Nat.primesLE t, ((t / p : ℕ) : ℝ) * Real.log p ≤ Real.log (t.factorial) := by
  rw [Real.log_nat_eq_sum_factorization, Finsupp.sum]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (s := Nat.primesLE t) ?_ ?_)
  · apply sum_le_sum
    intro p hp
    have hpp := Nat.prime_of_mem_primesLE hp
    have hpt : p ≤ t := Nat.le_of_mem_primesLE hp
    apply mul_le_mul_of_nonneg_right _ (Real.log_natCast_nonneg p)
    rw [Nat.factorization_factorial hpp (Nat.lt_succ_of_le (Nat.log_le_self p t))]
    have h1 : 1 ∈ Ico 1 (t+1) := by
      simp only [mem_Ico]; have := hpp.two_le; omega
    have := Finset.single_le_sum (f := fun i => t / p ^ i) (fun _ _ => Nat.zero_le _) h1
    simp only [pow_one] at this
    exact_mod_cast this
  · intro p hp
    have hpp := Nat.prime_of_mem_primesLE hp
    have hpt : p ≤ t := Nat.le_of_mem_primesLE hp
    rw [Nat.support_factorization, Nat.mem_primeFactors]
    exact ⟨hpp, Nat.dvd_factorial hpp.pos hpt, Nat.factorial_ne_zero t⟩
  · intro p _ _
    exact mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg p)

/-- Mertens, first theorem, upper bound: `∑_{p ≤ N} log p / p ≤ log N + log 4`. -/
private lemma mertens_one (N : ℕ) (hN : 1 ≤ N) :
    ∑ p ∈ Nat.primesLE N, Real.log p / p ≤ Real.log N + Real.log 4 := by
  have hNpos : (0:ℝ) < N := by exact_mod_cast hN
  have h1 : (N:ℝ) * ∑ p ∈ Nat.primesLE N, Real.log p / p ≤
      ∑ p ∈ Nat.primesLE N, (((N / p : ℕ) : ℝ) * Real.log p + Real.log p) := by
    rw [mul_sum]
    apply sum_le_sum
    intro p hp
    have hpp := Nat.prime_of_mem_primesLE hp
    have hp2 : (0:ℝ) < p := by exact_mod_cast hpp.pos
    have hlt := Nat.lt_mul_div_succ N hpp.pos
    have hle : (N:ℝ) ≤ p * (((N / p : ℕ) : ℝ) + 1) := by exact_mod_cast hlt.le
    have : (N:ℝ) / p ≤ ((N / p : ℕ) : ℝ) + 1 := by
      rw [div_le_iff₀ hp2]; linarith
    have hl := Real.log_natCast_nonneg p
    calc (N:ℝ) * (Real.log p / p) = ((N:ℝ) / p) * Real.log p := by ring
      _ ≤ (((N / p : ℕ) : ℝ) + 1) * Real.log p := mul_le_mul_of_nonneg_right this hl
      _ = _ := by ring
  rw [sum_add_distrib] at h1
  have h2 := sum_div_log_le N
  have h3 : ∑ p ∈ Nat.primesLE N, Real.log p ≤ Real.log 4 * N := by
    have h := Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg N)
    rwa [Chebyshev.theta_eq_sum_primesLE_log] at h
  have h4 : Real.log (N.factorial) ≤ N * Real.log N := by
    have : ((N.factorial : ℕ) : ℝ) ≤ (N:ℝ) ^ N := by exact_mod_cast Nat.factorial_le_pow N
    calc Real.log (N.factorial) ≤ Real.log ((N:ℝ)^N) :=
          Real.log_le_log (by exact_mod_cast Nat.factorial_pos N) this
      _ = N * Real.log N := Real.log_pow _ _
  have key : (N:ℝ) * ∑ p ∈ Nat.primesLE N, Real.log p / p ≤ N * (Real.log N + Real.log 4) := by
    linarith
  exact le_of_mul_le_mul_left key hNpos

private lemma mertens_two_aux (N : ℕ) (hN : 2 ≤ N) :
    (∑ p ∈ Nat.primesLE N, 1 / (p : ℝ)) -
        (∑ p ∈ Nat.primesLE N, Real.log p / p) / Real.log N ≤
      Real.log (Real.log N) - Real.log (Real.log 2) + 2 - Real.log 4 / Real.log N := by
  induction N, hN using Nat.le_induction with
  | base =>
    have h2 : Nat.primesLE 2 = {2} := by decide
    have h4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4:ℝ) = 2^2 by norm_num, Real.log_pow]; norm_num
    have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
    rw [h2, h4]
    simp only [sum_singleton, Nat.cast_ofNat]
    have e1 : Real.log 2 / 2 / Real.log 2 = 1 / 2 := by field_simp
    have e2 : 2 * Real.log 2 / Real.log 2 = 2 := by field_simp
    rw [e1, e2]
    linarith
  | succ N hN ih =>
    have hNr : (2:ℝ) ≤ N := by exact_mod_cast hN
    have ha : 0 < Real.log N := Real.log_pos (by linarith)
    have hab : Real.log N < Real.log ((N:ℝ)+1) := Real.log_lt_log (by linarith) (by linarith)
    have hb : 0 < Real.log ((N:ℝ)+1) := by linarith
    have hA := mertens_one N (by omega)
    set A := ∑ p ∈ Nat.primesLE N, Real.log p / p with hAdef
    set B := ∑ p ∈ Nat.primesLE N, 1 / (p : ℝ) with hBdef
    have hstep : (∑ p ∈ Nat.primesLE (N+1), 1 / (p : ℝ)) -
        (∑ p ∈ Nat.primesLE (N+1), Real.log p / p) / Real.log ((N:ℝ)+1) =
        B - A / Real.log ((N:ℝ)+1) := by
      rw [Nat.primesLE_succ]
      split_ifs with hp
      · have hnm : N + 1 ∉ Nat.primesLE N := by simp [Nat.mem_primesLE]
        rw [sum_insert hnm, sum_insert hnm]
        push_cast
        have hN1 : (0:ℝ) < (N:ℝ) + 1 := by linarith
        field_simp
        ring
      · rfl
    push_cast
    rw [hstep]
    have h1 := Real.log_le_sub_one_of_pos (x := Real.log N / Real.log ((N:ℝ)+1)) (by positivity)
    rw [Real.log_div ha.ne' hb.ne'] at h1
    have h2 : A * (1 / Real.log N - 1 / Real.log ((N:ℝ)+1)) ≤
        (Real.log N + Real.log 4) * (1 / Real.log N - 1 / Real.log ((N:ℝ)+1)) := by
      apply mul_le_mul_of_nonneg_right hA
      have := one_div_le_one_div_of_le ha hab.le
      linarith
    have e1 : (Real.log N + Real.log 4) * (1 / Real.log N - 1 / Real.log ((N:ℝ)+1)) =
        1 - Real.log N / Real.log ((N:ℝ)+1) + Real.log 4 / Real.log N
          - Real.log 4 / Real.log ((N:ℝ)+1) := by
      field_simp; ring
    have e2 : B - A / Real.log ((N:ℝ)+1) =
        (B - A / Real.log N) + A * (1 / Real.log N - 1 / Real.log ((N:ℝ)+1)) := by ring
    linarith

/-- Mertens, second theorem, upper bound: `∑_{p ≤ N} 1 / p ≤ log log N + 3 - log log 2`. -/
private lemma mertens_two (N : ℕ) (hN : 2 ≤ N) :
    ∑ p ∈ Nat.primesLE N, 1 / (p : ℝ) ≤
      Real.log (Real.log N) + 3 - Real.log (Real.log 2) := by
  have h := mertens_two_aux N hN
  have hA := mertens_one N (by omega)
  have ha : 0 < Real.log N := Real.log_pos (by exact_mod_cast hN)
  have h5 : (∑ p ∈ Nat.primesLE N, Real.log p / p) / Real.log N ≤
      (Real.log N + Real.log 4) / Real.log N := by gcongr
  have e : (Real.log N + Real.log 4) / Real.log N = 1 + Real.log 4 / Real.log N := by
    field_simp
  linarith

private lemma log_le_exp_neg_one_mul (x : ℝ) (hx : 0 < x) : Real.log x ≤ Real.exp (-1) * x := by
  have h := Real.log_le_sub_one_of_pos (x := Real.exp (-1) * x) (by positivity)
  rw [Real.log_mul (Real.exp_pos _).ne' hx.ne', Real.log_exp] at h
  linarith

private lemma log_eq_sum_primeFactors {t : ℕ} (ht : Squarefree t) :
    Real.log t = ∑ p ∈ t.primeFactors, Real.log p := by
  conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree ht]
  rw [Nat.cast_prod, Real.log_prod]
  intro p hp
  exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero

private lemma card_primeFactors_of_mem {t p : ℕ} (ht : Squarefree t) (hp : p ∈ t.primeFactors) :
    t.primeFactors.card = (t / p).primeFactors.card + 1 := by
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hdvd := Nat.dvd_of_mem_primeFactors hp
  obtain ⟨m, rfl⟩ := hdvd
  have hm0 : m ≠ 0 := by
    rintro rfl
    simp at hp
  rw [Nat.mul_div_cancel_left m hpp.pos, Nat.primeFactors_mul hpp.ne_zero hm0, hpp.primeFactors]
  have hnot : p ∉ m.primeFactors := by
    intro h
    have hpm := Nat.dvd_of_mem_primeFactors h
    have h2 : p * p ∣ p * m := Nat.mul_dvd_mul_left p hpm
    exact hpp.one_lt.ne' (Nat.isUnit_iff.mp (ht p h2))
  rw [← Finset.insert_eq, Finset.card_insert_of_notMem hnot]

private lemma sum_sqf_le_prod (z : ℝ) (hz : 0 ≤ z) (N : ℕ) :
    ∑ m ∈ (Icc 1 N).filter Squarefree, z ^ m.primeFactors.card / (m:ℝ) ≤
      ∏ p ∈ Nat.primesLE N, (1 + z / (p:ℝ)) := by
  rw [Finset.prod_one_add]
  have hinj : Set.InjOn Nat.primeFactors ((Icc 1 N).filter Squarefree : Set ℕ) := by
    intro a ha b hb hab
    have ha2 := (mem_filter.mp (mem_coe.mp ha)).2
    have hb2 := (mem_filter.mp (mem_coe.mp hb)).2
    rw [← Nat.prod_primeFactors_of_squarefree ha2, ← Nat.prod_primeFactors_of_squarefree hb2, hab]
  have himg : ((Icc 1 N).filter Squarefree).image Nat.primeFactors ⊆
      (Nat.primesLE N).powerset := by
    intro A hA
    obtain ⟨m, hm, rfl⟩ := mem_image.mp hA
    have hmN := (mem_Icc.mp (mem_filter.mp hm).1).2
    rw [mem_powerset]
    intro p hp
    rw [Nat.mem_primesLE]
    exact ⟨(Nat.le_of_mem_primeFactors hp).trans hmN, Nat.prime_of_mem_primeFactors hp⟩
  calc ∑ m ∈ (Icc 1 N).filter Squarefree, z ^ m.primeFactors.card / (m:ℝ)
      = ∑ m ∈ (Icc 1 N).filter Squarefree, ∏ p ∈ m.primeFactors, z / (p:ℝ) := by
        apply sum_congr rfl
        intro m hm
        rw [Finset.prod_div_distrib, Finset.prod_const, ← Nat.cast_prod,
          Nat.prod_primeFactors_of_squarefree (mem_filter.mp hm).2]
    _ = ∑ A ∈ ((Icc 1 N).filter Squarefree).image Nat.primeFactors, ∏ p ∈ A, z / (p:ℝ) := by
        rw [sum_image hinj]
    _ ≤ ∑ A ∈ (Nat.primesLE N).powerset, ∏ p ∈ A, z / (p:ℝ) := by
        apply sum_le_sum_of_subset_of_nonneg himg
        intro A _ _
        apply prod_nonneg
        intro p _
        positivity

private lemma sum_log_le (z : ℝ) (hz : 0 ≤ z) (N : ℕ) :
    ∑ t ∈ (Icc 1 N).filter Squarefree, z ^ t.primeFactors.card * Real.log t ≤
      z * ∑ m ∈ (Icc 1 N).filter Squarefree,
        z ^ m.primeFactors.card * ∑ p ∈ Nat.primesLE (N / m), Real.log p := by
  have hL : ∑ t ∈ (Icc 1 N).filter Squarefree, z ^ t.primeFactors.card * Real.log t =
      ∑ x ∈ ((Icc 1 N).filter Squarefree).sigma (fun t => t.primeFactors),
        z * (z ^ (x.1 / x.2).primeFactors.card * Real.log x.2) := by
    rw [sum_sigma]
    apply sum_congr rfl
    intro t ht
    rw [log_eq_sum_primeFactors (mem_filter.mp ht).2, mul_sum]
    apply sum_congr rfl
    intro p hp
    rw [card_primeFactors_of_mem (mem_filter.mp ht).2 hp, pow_succ]
    ring
  have hR : z * ∑ m ∈ (Icc 1 N).filter Squarefree,
        z ^ m.primeFactors.card * ∑ p ∈ Nat.primesLE (N / m), Real.log p =
      ∑ x ∈ ((Icc 1 N).filter Squarefree).sigma (fun m => Nat.primesLE (N / m)),
        z * (z ^ x.1.primeFactors.card * Real.log x.2) := by
    rw [sum_sigma, mul_sum]
    apply sum_congr rfl
    intro m hm
    rw [mul_sum, mul_sum]
  rw [hL, hR]
  have hinj : Set.InjOn (fun x : (Σ _ : ℕ, ℕ) => (⟨x.1 / x.2, x.2⟩ : Σ _ : ℕ, ℕ))
      (((Icc 1 N).filter Squarefree).sigma (fun t => t.primeFactors) : Set (Σ _ : ℕ, ℕ)) := by
    rintro ⟨t, p⟩ hx ⟨t', p'⟩ hx' h
    have hx1 := mem_sigma.mp (mem_coe.mp hx)
    have hx2 := mem_sigma.mp (mem_coe.mp hx')
    simp only [Sigma.mk.injEq, heq_eq_eq] at h
    obtain ⟨h1, rfl⟩ := h
    have d1 : p ∣ t := Nat.dvd_of_mem_primeFactors hx1.2
    have d2 : p ∣ t' := Nat.dvd_of_mem_primeFactors hx2.2
    have : t = t' := by
      rw [← Nat.mul_div_cancel' d1, ← Nat.mul_div_cancel' d2, h1]
    subst this; rfl
  refine le_trans (le_of_eq (sum_image (f := fun y : (Σ _ : ℕ, ℕ) =>
    z * (z ^ y.1.primeFactors.card * Real.log (y.2 : ℝ))) hinj).symm) ?_
  apply sum_le_sum_of_subset_of_nonneg
  · intro y hy
    obtain ⟨⟨t, p⟩, hx, rfl⟩ := mem_image.mp hy
    have hx1 := mem_sigma.mp hx
    simp only [mem_filter, mem_Icc] at hx1
    obtain ⟨⟨⟨ht1, htN⟩, hsq⟩, hp⟩ := hx1
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hd := Nat.dvd_of_mem_primeFactors hp
    have hpos : 0 < t / p := Nat.div_pos (Nat.le_of_dvd (by omega) hd) hpp.pos
    rw [mem_sigma]
    simp only [mem_filter, mem_Icc, Nat.mem_primesLE]
    refine ⟨⟨⟨hpos, (Nat.div_le_self t p).trans htN⟩,
      hsq.squarefree_of_dvd (Nat.div_dvd_of_dvd hd)⟩, ?_, hpp⟩
    rw [Nat.le_div_iff_mul_le hpos, Nat.mul_div_cancel' hd]
    exact htN
  · intro y _ _
    have : 0 ≤ Real.log (y.2 : ℝ) := Real.log_natCast_nonneg _
    positivity

private lemma S_mul_log_le (z : ℝ) (hz : 0 ≤ z) (u : ℝ) (hu : 1 ≤ u) :
    (∑ t ∈ (Icc 1 ⌊u⌋₊).filter Squarefree, z ^ t.primeFactors.card) * Real.log u ≤
      (z * Real.log 4 + Real.exp (-1)) * u *
        ∑ m ∈ (Icc 1 ⌊u⌋₊).filter Squarefree, z ^ m.primeFactors.card / (m:ℝ) := by
  have hu0 : 0 < u := by linarith
  have hNu : (⌊u⌋₊ : ℝ) ≤ u := Nat.floor_le hu0.le
  set N := ⌊u⌋₊ with hN
  have h1 : (∑ t ∈ (Icc 1 N).filter Squarefree, z ^ t.primeFactors.card) * Real.log u =
      ∑ t ∈ (Icc 1 N).filter Squarefree, z ^ t.primeFactors.card * Real.log t +
      ∑ t ∈ (Icc 1 N).filter Squarefree, z ^ t.primeFactors.card * Real.log (u / t) := by
    rw [sum_mul, ← sum_add_distrib]
    apply sum_congr rfl
    intro t ht
    have ht1 : 1 ≤ t := (mem_Icc.mp (mem_filter.mp ht).1).1
    have : (0:ℝ) < t := by exact_mod_cast ht1
    rw [Real.log_div hu0.ne' this.ne']
    ring
  have h2 : ∑ t ∈ (Icc 1 N).filter Squarefree, z ^ t.primeFactors.card * Real.log (u / t) ≤
      Real.exp (-1) * u *
        ∑ m ∈ (Icc 1 N).filter Squarefree, z ^ m.primeFactors.card / (m:ℝ) := by
    rw [mul_sum]
    apply sum_le_sum
    intro t ht
    have ht1 : 1 ≤ t := (mem_Icc.mp (mem_filter.mp ht).1).1
    have htpos : (0:ℝ) < t := by exact_mod_cast ht1
    have hlog := log_le_exp_neg_one_mul (u / t) (by positivity)
    calc z ^ t.primeFactors.card * Real.log (u / t)
        ≤ z ^ t.primeFactors.card * (Real.exp (-1) * (u / t)) :=
          mul_le_mul_of_nonneg_left hlog (pow_nonneg hz _)
      _ = Real.exp (-1) * u * (z ^ t.primeFactors.card / (t:ℝ)) := by ring
  have h3 : ∑ t ∈ (Icc 1 N).filter Squarefree, z ^ t.primeFactors.card * Real.log t ≤
      z * Real.log 4 * u *
        ∑ m ∈ (Icc 1 N).filter Squarefree, z ^ m.primeFactors.card / (m:ℝ) := by
    refine (sum_log_le z hz N).trans ?_
    rw [mul_sum, mul_sum]
    apply sum_le_sum
    intro m hm
    have hm1 : 1 ≤ m := (mem_Icc.mp (mem_filter.mp hm).1).1
    have hmpos : (0:ℝ) < m := by exact_mod_cast hm1
    have hθ : ∑ p ∈ Nat.primesLE (N / m), Real.log p ≤ Real.log 4 * (u / m) := by
      have h := Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg (N / m))
      rw [Chebyshev.theta_eq_sum_primesLE_log] at h
      refine h.trans ?_
      have h4 : (0:ℝ) ≤ Real.log 4 := Real.log_nonneg (by norm_num)
      have h5 : ((N / m : ℕ) : ℝ) ≤ (N:ℝ) / m := Nat.cast_div_le
      have h6 : (N:ℝ) / m ≤ u / m := div_le_div_of_nonneg_right hNu hmpos.le
      exact mul_le_mul_of_nonneg_left (h5.trans h6) h4
    calc z * (z ^ m.primeFactors.card * ∑ p ∈ Nat.primesLE (N / m), Real.log p)
        ≤ z * (z ^ m.primeFactors.card * (Real.log 4 * (u / m))) := by
          apply mul_le_mul_of_nonneg_left _ hz
          exact mul_le_mul_of_nonneg_left hθ (pow_nonneg hz _)
      _ = z * Real.log 4 * u * (z ^ m.primeFactors.card / (m:ℝ)) := by ring
  rw [h1, add_mul, add_mul]
  linarith

private lemma R_le (z : ℝ) (hz : 0 ≤ z) (u : ℝ) (hu : 2 ≤ u) :
    ∑ m ∈ (Icc 1 ⌊u⌋₊).filter Squarefree, z ^ m.primeFactors.card / (m:ℝ) ≤
      Real.exp (z * (Real.log (Real.log u) + 3 - Real.log (Real.log 2))) := by
  have hN2 : 2 ≤ ⌊u⌋₊ := Nat.le_floor (by exact_mod_cast hu)
  have hNu : (⌊u⌋₊ : ℝ) ≤ u := Nat.floor_le (by linarith)
  set N := ⌊u⌋₊ with hN
  have hN2r : (2:ℝ) ≤ N := by exact_mod_cast hN2
  refine (sum_sqf_le_prod z hz N).trans ?_
  refine (Real.prod_one_add_le_exp_sum (f := fun p : ℕ => z / (p:ℝ)) _
    (fun p => by positivity)).trans ?_
  rw [Real.exp_le_exp]
  have hB := mertens_two N hN2
  have hlog : Real.log (Real.log N) ≤ Real.log (Real.log u) := by
    apply Real.log_le_log (Real.log_pos (by linarith))
    exact Real.log_le_log (by linarith) hNu
  calc ∑ p ∈ Nat.primesLE N, z / (p:ℝ) = z * ∑ p ∈ Nat.primesLE N, 1 / (p:ℝ) := by
        rw [mul_sum]; apply sum_congr rfl; intro p _; ring
    _ ≤ z * (Real.log (Real.log u) + 3 - Real.log (Real.log 2)) := by
        apply mul_le_mul_of_nonneg_left _ hz
        linarith

/-- The Rankin sum over squarefree numbers. -/
private lemma S_le (z : ℝ) (hz : 0 ≤ z) (u : ℝ) (hu : 2 ≤ u) :
    ∑ t ∈ (Icc 1 ⌊u⌋₊).filter Squarefree, z ^ t.primeFactors.card ≤
      (z * Real.log 4 + Real.exp (-1)) * Real.exp (z * (3 - Real.log (Real.log 2))) * u *
        (Real.log u) ^ (z - 1) := by
  have hlog : 0 < Real.log u := Real.log_pos (by linarith)
  have h1 := S_mul_log_le z hz u (by linarith)
  have h2 := R_le z hz u hu
  have hc : 0 ≤ (z * Real.log 4 + Real.exp (-1)) * u := by
    have h4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    have he := Real.exp_pos (-1)
    positivity
  have h3 := h1.trans (mul_le_mul_of_nonneg_left h2 hc)
  have e1 : Real.exp (z * (Real.log (Real.log u) + 3 - Real.log (Real.log 2))) =
      (Real.log u) ^ z * Real.exp (z * (3 - Real.log (Real.log 2))) := by
    rw [Real.rpow_def_of_pos hlog, ← Real.exp_add]
    congr 1; ring
  have e2 : (Real.log u) ^ (z - 1) = (Real.log u) ^ z / Real.log u :=
    Real.rpow_sub_one hlog.ne' z
  rw [e1] at h3
  rw [e2]
  refine ((le_div_iff₀ hlog).mpr h3).trans (le_of_eq ?_)
  ring

/-- If `a` is squarefree, the primes with odd exponent in `b ^ 2 * a` are the primes of `a`. -/
private lemma odd_filter_eq {a b : ℕ} (ha : Squarefree a) (hb : b ≠ 0) :
    ((b ^ 2 * a).primeFactors.filter fun p => Odd ((b ^ 2 * a).factorization p)) =
      a.primeFactors := by
  have ha0 : a ≠ 0 := ha.ne_zero
  have hb2 : b ^ 2 ≠ 0 := pow_ne_zero 2 hb
  ext p
  have hfac : (b ^ 2 * a).factorization p = 2 * b.factorization p + a.factorization p := by
    rw [Nat.factorization_mul hb2 ha0, Nat.factorization_pow]
    simp
  have hle := ha.natFactorization_le_one p
  rw [mem_filter, hfac]
  constructor
  · rintro ⟨_, hodd⟩
    have hne : a.factorization p ≠ 0 := by
      intro h0
      rw [h0, add_zero] at hodd
      exact (Nat.not_odd_iff_even.mpr (even_two_mul _)) hodd
    rw [← Nat.support_factorization]
    exact Finsupp.mem_support_iff.mpr hne
  · intro hp
    have hne : a.factorization p ≠ 0 := by
      rw [← Nat.support_factorization] at hp
      exact Finsupp.mem_support_iff.mp hp
    have h1 : a.factorization p = 1 := by omega
    refine ⟨?_, ?_⟩
    · have hpp := Nat.prime_of_mem_primeFactors hp
      have hd := Nat.dvd_of_mem_primeFactors hp
      exact Nat.mem_primeFactors.mpr ⟨hpp, hd.mul_left _, mul_ne_zero hb2 ha0⟩
    · rw [h1]
      exact ⟨b.factorization p, rfl⟩

/-- Rankin's trick: the indicator of `ω(t) ≤ h` is at most `z ^ (ω(t) - h)`. -/
private lemma card_T_le (z : ℝ) (hz0 : 0 < z) (hz1 : z ≤ 1) (h N : ℕ) :
    (((Icc 1 N).filter (fun t => Squarefree t ∧ t.primeFactors.card ≤ h)).card : ℝ) ≤
      (∑ t ∈ (Icc 1 N).filter Squarefree, z ^ t.primeFactors.card) / z ^ h := by
  rw [le_div_iff₀ (pow_pos hz0 h), ← Finset.filter_filter]
  calc ((((Icc 1 N).filter Squarefree).filter (fun t => t.primeFactors.card ≤ h)).card : ℝ) * z ^ h
      = ∑ t ∈ ((Icc 1 N).filter Squarefree).filter (fun t => t.primeFactors.card ≤ h), z ^ h := by
        rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ t ∈ ((Icc 1 N).filter Squarefree).filter (fun t => t.primeFactors.card ≤ h),
          z ^ t.primeFactors.card := by
        apply sum_le_sum
        intro t ht
        exact pow_le_pow_of_le_one hz0.le hz1 (mem_filter.mp ht).2
    _ ≤ ∑ t ∈ (Icc 1 N).filter Squarefree, z ^ t.primeFactors.card := by
        apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        intro t _ _
        positivity

/-- Writing `n = b ^ 2 * a` with `a` squarefree. -/
private lemma ncard_le_sum (y : ℝ) (h : ℕ) :
    ({n : ℕ | (n : ℝ) ≤ y ∧ Odd n ∧
      (n.primeFactors.filter fun p => Odd (n.factorization p)).card ≤ h}.ncard : ℝ) ≤
    ∑ s ∈ Icc 1 ⌊y⌋₊, (((Icc 1 ⌊y / (s:ℝ) ^ 2⌋₊).filter
      (fun t => Squarefree t ∧ t.primeFactors.card ≤ h)).card : ℝ) := by
  have hsub : {n : ℕ | (n : ℝ) ≤ y ∧ Odd n ∧
      (n.primeFactors.filter fun p => Odd (n.factorization p)).card ≤ h} ⊆
      ↑((Icc 1 ⌊y⌋₊).biUnion (fun s => ((Icc 1 ⌊y / (s:ℝ) ^ 2⌋₊).filter
        (fun t => Squarefree t ∧ t.primeFactors.card ≤ h)).image (fun t => s ^ 2 * t))) := by
    rintro n ⟨hny, hodd, hcard⟩
    have hn0 : n ≠ 0 := by
      rintro rfl
      simp at hodd
    obtain ⟨a, b, hab, hsq⟩ := Nat.sq_mul_squarefree n
    have ha0 : a ≠ 0 := hsq.ne_zero
    subst hab
    have hb0 : b ≠ 0 := by
      rintro rfl
      simp at hn0
    rw [odd_filter_eq hsq hb0] at hcard
    have hy0 : 0 ≤ y := le_trans (Nat.cast_nonneg _) hny
    have hbpos : (0:ℝ) < (b:ℝ) ^ 2 := by positivity
    rw [mem_coe, mem_biUnion]
    refine ⟨b, ?_, ?_⟩
    · rw [mem_Icc]
      refine ⟨Nat.pos_of_ne_zero hb0, ?_⟩
      apply Nat.le_floor
      have h1 : b ≤ b ^ 2 * a := by
        nlinarith [Nat.pos_of_ne_zero hb0, Nat.pos_of_ne_zero ha0]
      exact le_trans (by exact_mod_cast h1) hny
    · rw [mem_image]
      refine ⟨a, ?_, rfl⟩
      rw [mem_filter, mem_Icc]
      refine ⟨⟨Nat.pos_of_ne_zero ha0, ?_⟩, hsq, hcard⟩
      apply Nat.le_floor
      rw [le_div_iff₀ hbpos]
      have e : ((b ^ 2 * a : ℕ) : ℝ) = (a:ℝ) * (b:ℝ) ^ 2 := by push_cast; ring
      rw [← e]
      exact hny
  have h1 := Set.ncard_le_ncard hsub (Finset.finite_toSet _)
  rw [Set.ncard_coe_finset] at h1
  have h2 := (h1.trans card_biUnion_le).trans (sum_le_sum fun s _ => card_image_le)
  exact_mod_cast h2

private lemma sum_inv_sq_Icc_le (K : ℕ) : ∑ s ∈ Icc 1 K, ((s:ℝ) ^ 2)⁻¹ ≤ 2 := by
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · simp
  · rw [← Finset.add_sum_Ioc_eq_sum_Icc hK]
    have h := sum_Ioc_inv_sq_le_sub (α := ℝ) one_ne_zero hK
    have h0 : (0:ℝ) ≤ (K:ℝ)⁻¹ := by positivity
    norm_num at h ⊢
    linarith

private lemma sum_split_le (M K : ℕ) (hK : K ≠ 0) (c y : ℝ) (hc : 0 ≤ c) (hy : 0 ≤ y) (f : ℕ → ℝ)
    (h1 : ∀ s ∈ Icc 1 K, f s ≤ c * (y / (s:ℝ) ^ 2))
    (h2 : ∀ s : ℕ, 1 ≤ s → f s ≤ y / (s:ℝ) ^ 2) :
    ∑ s ∈ Icc 1 M, f s ≤ 2 * c * y + y / K := by
  rw [← Finset.sum_filter_add_sum_filter_not (Icc 1 M) (fun s => s ≤ K) f]
  have hA : ∑ s ∈ (Icc 1 M).filter (fun s => s ≤ K), f s ≤ 2 * c * y := by
    calc ∑ s ∈ (Icc 1 M).filter (fun s => s ≤ K), f s
        ≤ ∑ s ∈ (Icc 1 M).filter (fun s => s ≤ K), c * y * ((s:ℝ) ^ 2)⁻¹ := by
          apply sum_le_sum
          intro s hs
          have hs' := mem_filter.mp hs
          calc f s ≤ c * (y / (s:ℝ) ^ 2) :=
                h1 s (mem_Icc.mpr ⟨(mem_Icc.mp hs'.1).1, hs'.2⟩)
            _ = c * y * ((s:ℝ) ^ 2)⁻¹ := by ring
      _ ≤ ∑ s ∈ Icc 1 K, c * y * ((s:ℝ) ^ 2)⁻¹ := by
          apply sum_le_sum_of_subset_of_nonneg
          · intro s hs
            have hs' := mem_filter.mp hs
            exact mem_Icc.mpr ⟨(mem_Icc.mp hs'.1).1, hs'.2⟩
          · intro s _ _
            positivity
      _ = c * y * ∑ s ∈ Icc 1 K, ((s:ℝ) ^ 2)⁻¹ := by rw [mul_sum]
      _ ≤ c * y * 2 := mul_le_mul_of_nonneg_left (sum_inv_sq_Icc_le K) (mul_nonneg hc hy)
      _ = 2 * c * y := by ring
  have hB : ∑ s ∈ (Icc 1 M).filter (fun s => ¬ s ≤ K), f s ≤ y / K := by
    calc ∑ s ∈ (Icc 1 M).filter (fun s => ¬ s ≤ K), f s
        ≤ ∑ s ∈ (Icc 1 M).filter (fun s => ¬ s ≤ K), y * ((s:ℝ) ^ 2)⁻¹ := by
          apply sum_le_sum
          intro s hs
          have hs' := mem_filter.mp hs
          calc f s ≤ y / (s:ℝ) ^ 2 := h2 s (mem_Icc.mp hs'.1).1
            _ = y * ((s:ℝ) ^ 2)⁻¹ := by ring
      _ ≤ ∑ s ∈ Ioc K (max K M), y * ((s:ℝ) ^ 2)⁻¹ := by
          apply sum_le_sum_of_subset_of_nonneg
          · intro s hs
            have hs' := mem_filter.mp hs
            rw [mem_Ioc]
            exact ⟨by omega, le_max_of_le_right (mem_Icc.mp hs'.1).2⟩
          · intro s _ _
            positivity
      _ = y * ∑ s ∈ Ioc K (max K M), ((s:ℝ) ^ 2)⁻¹ := by rw [mul_sum]
      _ ≤ y * ((K:ℝ)⁻¹ - ((max K M : ℕ) : ℝ)⁻¹) :=
          mul_le_mul_of_nonneg_left (sum_Ioc_inv_sq_le_sub hK (le_max_left _ _)) hy
      _ ≤ y * (K:ℝ)⁻¹ := by
          apply mul_le_mul_of_nonneg_left _ hy
          have h0 : (0:ℝ) ≤ ((max K M : ℕ) : ℝ)⁻¹ := by positivity
          linarith
      _ = y / K := by ring
  linarith

/-- The numerical inequality between the constants. -/
private lemma const_bound :
    4 * ((0.335 * Real.log 4 + Real.exp (-1)) *
        Real.exp (0.335 * (3 - Real.log (Real.log 2)))) * 0.335 + 1.1 ≤
      3.29 / (1 - 0.335) := by
  have hl2a := Real.log_two_lt_d9
  have hl2b := Real.log_two_gt_d9
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4:ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have he := Real.exp_neg_one_lt_d9
  have hll : -0.443 ≤ Real.log (Real.log 2) := by
    have h := Real.one_sub_inv_le_log_of_pos (x := Real.log 2) (by linarith)
    have h5 : (Real.log 2)⁻¹ ≤ 1.443 := by
      rw [inv_le_comm₀ (by linarith) (by norm_num)]
      norm_num
      linarith
    linarith
  have hexp : Real.exp (0.335 * (3 - Real.log (Real.log 2))) ≤ 3.33 := by
    have h1 : Real.exp (0.335 * (3 - Real.log (Real.log 2))) ≤ Real.exp 1.2 := by
      apply Real.exp_le_exp.mpr
      linarith
    have h2 : Real.exp 1.2 ^ 5 = Real.exp 1 ^ 6 := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
      norm_num
    have h3 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
    have h6 : Real.exp 1.2 < 3.33 := by
      apply lt_of_pow_lt_pow_left₀ 5 (by norm_num)
      rw [h2]
      calc Real.exp 1 ^ 6 < 2.7182818286 ^ 6 :=
            pow_lt_pow_left₀ h3 (Real.exp_pos 1).le (by norm_num)
        _ < 3.33 ^ 5 := by norm_num
    linarith
  have hA : 0.335 * Real.log 4 + Real.exp (-1) ≤ 0.8323 := by rw [h4]; linarith
  have hE0 : 0 ≤ Real.exp (0.335 * (3 - Real.log (Real.log 2))) := (Real.exp_pos _).le
  have hprod : (0.335 * Real.log 4 + Real.exp (-1)) *
      Real.exp (0.335 * (3 - Real.log (Real.log 2))) ≤ 0.8323 * 3.33 :=
    mul_le_mul hA hexp hE0 (by norm_num)
  norm_num at hprod ⊢
  linarith

/-- The count, for `1 ≤ y`. -/
private lemma count_bound_main (y : ℝ) (h : ℕ) (hy1 : 1 ≤ y)
    (hLL : 16.4 ≤ Real.log (Real.log y))
    (hh : (h : ℝ) + 1 ≤ 0.335 * Real.log (Real.log y)) :
    ({n : ℕ | (n : ℝ) ≤ y ∧ Odd n ∧
      (n.primeFactors.filter fun p => Odd (n.factorization p)).card ≤ h}.ncard : ℝ) ≤
    3.29 * y / ((1 - 0.335) * (Real.log y) ^ (1 - 0.335 + 0.335 * Real.log 0.335 : ℝ)) := by
  have hy0 : 0 < y := by linarith
  have hL0 : 0 ≤ Real.log y := Real.log_nonneg hy1
  have hLpos : 0 < Real.log y := by
    rcases hL0.eq_or_lt with h0 | h0
    · rw [← h0, Real.log_zero] at hLL
      norm_num at hLL
    · exact h0
  have hLexp : Real.log y = Real.exp (Real.log (Real.log y)) := (Real.exp_log hLpos).symm
  have hquad := Real.quadratic_le_exp_of_nonneg (x := Real.log (Real.log y)) (by linarith)
  rw [← hLexp] at hquad
  set L := Real.log y with hLdef
  set LL := Real.log L with hLLdef
  have hL151 : 151 ≤ L := by nlinarith
  have hL4 : 4 * LL ≤ L := by nlinarith
  have hKL : (⌊L⌋₊ : ℝ) ≤ L := Nat.floor_le hL0
  have hKL1 : L - 1 < ⌊L⌋₊ := Nat.sub_one_lt_floor L
  set K := ⌊L⌋₊ with hKdef
  have hK0 : K ≠ 0 := by
    intro h0
    rw [h0] at hKL1
    norm_num at hKL1
    linarith
  -- constants
  have hlz : Real.log (0.335:ℝ) < 0 := Real.log_neg (by norm_num) (by norm_num)
  have hC1 : 0 ≤ (0.335 * Real.log 4 + Real.exp (-1)) *
      Real.exp (0.335 * (3 - Real.log (Real.log 2))) := by
    have h4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    have he := Real.exp_pos (-1)
    positivity
  set C1 := (0.335 * Real.log 4 + Real.exp (-1)) *
      Real.exp (0.335 * (3 - Real.log (Real.log 2))) with hC1def
  have hP : 0 < L ^ ((0.335:ℝ) - 1) := Real.rpow_pos_of_pos hLpos _
  set P := L ^ ((0.335:ℝ) - 1) with hPdef
  have hzh : 0 < (0.335:ℝ) ^ h := by positivity
  -- the sum over s
  have hsum := ncard_le_sum y h
  have hhead : ∀ s ∈ Icc 1 K, (((Icc 1 ⌊y / (s:ℝ) ^ 2⌋₊).filter
      (fun t => Squarefree t ∧ t.primeFactors.card ≤ h)).card : ℝ) ≤
      (2 * C1 * P / (0.335:ℝ) ^ h) * (y / (s:ℝ) ^ 2) := by
    intro s hs
    have hs1 : 1 ≤ s := (mem_Icc.mp hs).1
    have hsK : s ≤ K := (mem_Icc.mp hs).2
    have hspos : (0:ℝ) < s := by exact_mod_cast hs1
    have hsL : (s:ℝ) ≤ L := le_trans (by exact_mod_cast hsK) hKL
    have hlogs : Real.log s ≤ LL := Real.log_le_log hspos hsL
    have hupos : 0 < y / (s:ℝ) ^ 2 := by positivity
    have hlogu : Real.log (y / (s:ℝ) ^ 2) = L - 2 * Real.log s := by
      rw [Real.log_div hy0.ne' (by positivity), Real.log_pow]
      push_cast
      ring
    set u := y / (s:ℝ) ^ 2 with hu
    have hlogu2 : L / 2 ≤ Real.log u := by rw [hlogu]; linarith
    have hu2 : 2 ≤ u := by
      have h5 := Real.add_one_le_exp (Real.log u)
      rw [Real.exp_log hupos] at h5
      linarith
    have h1 := card_T_le 0.335 (by norm_num) (by norm_num) h ⌊u⌋₊
    have h2 := S_le 0.335 (by norm_num) u hu2
    have h3 : (Real.log u) ^ ((0.335:ℝ) - 1) ≤ 2 * P := by
      calc (Real.log u) ^ ((0.335:ℝ) - 1) ≤ (L / 2) ^ ((0.335:ℝ) - 1) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) hlogu2 (by norm_num)
        _ = L ^ ((0.335:ℝ) - 1) / 2 ^ ((0.335:ℝ) - 1) := Real.div_rpow hL0 (by norm_num) _
        _ ≤ L ^ ((0.335:ℝ) - 1) / 2 ^ (-1 : ℝ) := by
            apply div_le_div_of_nonneg_left hP.le (by positivity)
            exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 2 * P := by rw [Real.rpow_neg_one]; ring
    have h4 : C1 * u * (Real.log u) ^ ((0.335:ℝ) - 1) ≤ C1 * u * (2 * P) :=
      mul_le_mul_of_nonneg_left h3 (mul_nonneg hC1 hupos.le)
    calc (((Icc 1 ⌊u⌋₊).filter
          (fun t => Squarefree t ∧ t.primeFactors.card ≤ h)).card : ℝ)
        ≤ (∑ t ∈ (Icc 1 ⌊u⌋₊).filter Squarefree, (0.335:ℝ) ^ t.primeFactors.card) /
            (0.335:ℝ) ^ h := h1
      _ ≤ (C1 * u * (2 * P)) / (0.335:ℝ) ^ h :=
          div_le_div_of_nonneg_right (h2.trans h4) hzh.le
      _ = (2 * C1 * P / (0.335:ℝ) ^ h) * u := by ring
  have htail : ∀ s : ℕ, 1 ≤ s → (((Icc 1 ⌊y / (s:ℝ) ^ 2⌋₊).filter
      (fun t => Squarefree t ∧ t.primeFactors.card ≤ h)).card : ℝ) ≤ y / (s:ℝ) ^ 2 := by
    intro s hs
    have h0 : 0 ≤ y / (s:ℝ) ^ 2 := by positivity
    calc (((Icc 1 ⌊y / (s:ℝ) ^ 2⌋₊).filter
          (fun t => Squarefree t ∧ t.primeFactors.card ≤ h)).card : ℝ)
        ≤ ((Icc 1 ⌊y / (s:ℝ) ^ 2⌋₊).card : ℝ) := by exact_mod_cast card_filter_le _ _
      _ = (⌊y / (s:ℝ) ^ 2⌋₊ : ℝ) := by simp
      _ ≤ y / (s:ℝ) ^ 2 := Nat.floor_le h0
  have hc0 : 0 ≤ 2 * C1 * P / (0.335:ℝ) ^ h := by positivity
  have htotal := hsum.trans (sum_split_le ⌊y⌋₊ K hK0 _ y hc0 hy0.le _ hhead htail)
  -- Rankin: z ^ (-h) ≤ z * L ^ (z log (1 / z))
  have hQ : 0 < L ^ (-(0.335 * Real.log 0.335) : ℝ) := Real.rpow_pos_of_pos hLpos _
  have hzh2 : 1 / (0.335:ℝ) ^ h ≤ 0.335 * L ^ (-(0.335 * Real.log 0.335) : ℝ) := by
    have e1 : (0.335:ℝ) ^ h = Real.exp (h * Real.log 0.335) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num), mul_comm]
    have e2 : 0.335 * L ^ (-(0.335 * Real.log 0.335) : ℝ) =
        Real.exp (Real.log 0.335 + LL * (-(0.335 * Real.log 0.335))) := by
      rw [Real.exp_add, Real.exp_log (by norm_num), Real.rpow_def_of_pos hLpos]
    rw [e1, e2, one_div, ← Real.exp_neg, Real.exp_le_exp]
    nlinarith [mul_nonneg_of_nonpos_of_nonpos hlz.le (sub_nonpos.mpr hh)]
  set Q := L ^ (-(0.335 * Real.log 0.335) : ℝ) with hQdef
  -- the denominator
  have hD : 0 < L ^ (1 - 0.335 + 0.335 * Real.log 0.335 : ℝ) := Real.rpow_pos_of_pos hLpos _
  have hPQ : P * Q = (L ^ (1 - 0.335 + 0.335 * Real.log 0.335 : ℝ))⁻¹ := by
    rw [hPdef, hQdef, ← Real.rpow_add hLpos, ← Real.rpow_neg hL0]
    congr 1
    ring
  have hDL : L ^ (1 - 0.335 + 0.335 * Real.log 0.335 : ℝ) ≤ L := by
    calc L ^ (1 - 0.335 + 0.335 * Real.log 0.335 : ℝ) ≤ L ^ (1:ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by nlinarith)
      _ = L := Real.rpow_one L
  set D := L ^ (1 - 0.335 + 0.335 * Real.log 0.335 : ℝ) with hDdef
  have hKinv : y / (K:ℝ) ≤ 1.1 * y * D⁻¹ := by
    have hKpos : (0:ℝ) < K := by linarith
    have h5 : D * 1 ≤ 1.1 * (K:ℝ) := by linarith
    rw [div_le_iff₀ hKpos]
    have h6 : y * (D * 1) ≤ y * (1.1 * (K:ℝ)) := mul_le_mul_of_nonneg_left h5 hy0.le
    have h7 : 1.1 * y * D⁻¹ * (K:ℝ) = y * (1.1 * (K:ℝ)) * D⁻¹ := by ring
    rw [h7, ← div_eq_mul_inv, le_div_iff₀ hD]
    linarith
  have hhead2 : 2 * (2 * C1 * P / (0.335:ℝ) ^ h) * y ≤ 4 * C1 * 0.335 * y * D⁻¹ := by
    have h8 : P * (1 / (0.335:ℝ) ^ h) ≤ P * (0.335 * Q) := mul_le_mul_of_nonneg_left hzh2 hP.le
    have h9 : 2 * (2 * C1 * P / (0.335:ℝ) ^ h) * y = 4 * C1 * y * (P * (1 / (0.335:ℝ) ^ h)) := by
      ring
    have h10 : 4 * C1 * 0.335 * y * D⁻¹ = 4 * C1 * y * (P * (0.335 * Q)) := by
      rw [← hPQ]; ring
    rw [h9, h10]
    exact mul_le_mul_of_nonneg_left h8 (by positivity)
  have hconst := const_bound
  rw [← hC1def] at hconst
  have hyD : 0 ≤ y * D⁻¹ := by positivity
  have hfinal : (4 * C1 * 0.335 + 1.1) * (y * D⁻¹) ≤ 3.29 / (1 - 0.335) * (y * D⁻¹) :=
    mul_le_mul_of_nonneg_right hconst hyD
  have hgoal : 3.29 * y / ((1 - 0.335) * D) = 3.29 / (1 - 0.335) * (y * D⁻¹) := by
    field_simp
  rw [hgoal]
  linarith

/-- The count, for `0 ≤ y`: for `y < 1` the set is empty and the right side is nonnegative. -/
private theorem count_bound (y : ℝ) (h : ℕ) (hy : 0 ≤ y)
    (hLL : 16.4 ≤ Real.log (Real.log y))
    (hh : (h : ℝ) + 1 ≤ 0.335 * Real.log (Real.log y)) :
    ({n : ℕ | (n : ℝ) ≤ y ∧ Odd n ∧
      (n.primeFactors.filter fun p => Odd (n.factorization p)).card ≤ h}.ncard : ℝ) ≤
    3.29 * y / ((1 - 0.335) * (Real.log y) ^ (1 - 0.335 + 0.335 * Real.log 0.335 : ℝ)) := by
  rcases le_or_gt 1 y with hy1 | hy1
  · exact count_bound_main y h hy1 hLL hh
  · have hempty : {n : ℕ | (n : ℝ) ≤ y ∧ Odd n ∧
        (n.primeFactors.filter fun p => Odd (n.factorization p)).card ≤ h} = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      rintro n ⟨hny, hodd, _⟩
      have hn1 : (n:ℝ) < 1 := lt_of_le_of_lt hny hy1
      have hn0 : n = 0 := by
        have hn2 : n < 1 := by exact_mod_cast hn1
        omega
      subst hn0
      simp at hodd
    rw [hempty, Set.ncard_empty, Nat.cast_zero]
    apply div_nonneg (by positivity)
    apply mul_nonneg (by norm_num)
    have hlog : Real.log y ≤ 0 := Real.log_nonpos hy hy1.le
    rcases hlog.eq_or_lt with h0 | h0
    · rw [h0]
      exact Real.rpow_nonneg le_rfl _
    · rw [Real.rpow_def_of_neg h0]
      apply mul_nonneg (Real.exp_pos _).le
      apply Real.cos_nonneg_of_mem_Icc
      have hl1 := Real.one_sub_inv_le_log_of_pos (x := (0.335:ℝ)) (by norm_num)
      have hl2 := Real.log_le_sub_one_of_pos (x := (0.335:ℝ)) (by norm_num)
      have hinv : (0.335:ℝ) * (0.335:ℝ)⁻¹ = 1 := mul_inv_cancel₀ (by norm_num)
      have hl3 := mul_le_mul_of_nonneg_left hl1 (by norm_num : (0:ℝ) ≤ 0.335)
      rw [mul_sub, mul_one, hinv] at hl3
      have hpi := Real.pi_pos
      have hc1 : 0 ≤ 1 - 0.335 + 0.335 * Real.log 0.335 := by linarith
      have hc2 : 1 - 0.335 + 0.335 * Real.log 0.335 ≤ 1 / 2 := by linarith
      constructor
      · have h5 : 0 ≤ (1 - 0.335 + 0.335 * Real.log 0.335) * Real.pi := mul_nonneg hc1 hpi.le
        linarith
      · have h5 : (1 - 0.335 + 0.335 * Real.log 0.335) * Real.pi ≤ 1 / 2 * Real.pi :=
          mul_le_mul_of_nonneg_right hc2 hpi.le
        linarith

end OMA.Step_BN_count

theorem OMA.solution : OMA.R_PartitionParity_bellaiche_nicolas_even_explicit_R1_H2_R1.H2 := by
  intro y h hy hLL hh
  exact OMA.Step_BN_count.count_bound y h hy.le hLL hh
