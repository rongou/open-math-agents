import OMAReductions.R_Erdos5_erdos_5_variants_merikoski_R1
import Mathlib

open Filter Real Topology Finset

-- Reduction Erdos5.erdos_5.variants.merikoski.R1.H1.R1 of step Erdos5.erdos_5.variants.merikoski.R1.H1
-- Credit: @jelegend
-- H1 is definitionally the Goldston-Pintz-Yildirim theorem.  Its checked proof tree has exactly
-- four leaves: the three Bombieri-Vinogradov pieces of GPY R2.H1.R1 and the Maynard piece GPY R2.H2.
-- The four hypotheses below are those leaves verbatim; `main` replays the checked GPY composition.

-- ===== Goldston-Pintz-Yildirim reduction R2 (Bombieri-Vinogradov + Maynard) =====

-- Reduction Erdos5.erdos_5.variants.goldston_pintz_yildirim.R2 of Erdős Problem 5 — goldston pintz yildirim
-- Credit: @mucoucah
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

open Filter Real Topology Finset

namespace OMA.R_Erdos5_erdos_5_variants_goldston_pintz_yildirim_R2

/-- Bombieri-Vinogradov at some positive level theta, centred at Chebyshev theta(x) / phi(q):
the sum over moduli q up to x^theta of the error for primes in a residue class a(q)
coprime to q, for any choice of classes, is at most x / (log x)^C for every C. -/
def H1 : Prop :=
  ∃ θ : ℝ, 0 < θ ∧ ∀ C : ℝ, ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → ∀ a : ℕ → ℕ, (∀ q, Nat.Coprime (a q) q) →
    ∑ q ∈ Finset.Icc 1 ⌊x ^ θ⌋₊,
      |(∑ p ∈ (Finset.Iic ⌊x⌋₊).filter (fun p => p.Prime ∧ p % q = a q % q), Real.log p)
        - Chebyshev.theta x / (q.totient : ℝ)| ≤ x / (Real.log x) ^ C

/-- Maynard (m = 1) conditional on Bombieri-Vinogradov at any positive level theta:
there is k such that every admissible set H of at least k shifts has, for infinitely many x,
at least two primes among x + h, h in H. -/
def H2 : Prop :=
  ∀ θ : ℝ, 0 < θ → (∀ C : ℝ, ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → ∀ a : ℕ → ℕ, (∀ q, Nat.Coprime (a q) q) →
    ∑ q ∈ Finset.Icc 1 ⌊x ^ θ⌋₊,
      |(∑ p ∈ (Finset.Iic ⌊x⌋₊).filter (fun p => p.Prime ∧ p % q = a q % q), Real.log p)
        - Chebyshev.theta x / (q.totient : ℝ)| ≤ x / (Real.log x) ^ C) →
    ∃ k : ℕ, ∀ H : Finset ℕ, k ≤ H.card →
      (∀ p : ℕ, p.Prime → ∃ x : ℕ, ∀ a ∈ H, ¬ p ∣ x + a) →
      ∀ N : ℕ, ∃ x : ℕ, N < x ∧ 2 ≤ (H.filter (fun a => (x + a).Prime)).card

/-- For every k, there exists an admissible k-tuple of natural numbers.
Specifically, H = {k! * i | i < k} has cardinality k and avoids at least one
residue class modulo every prime p (take x = 1 for p <= k, and by pigeonhole
there exists x < p avoiding the <= k residues -k! * i mod p for p > k). -/
theorem exists_admissible_tuple (k : ℕ) :
    ∃ H : Finset ℕ, k ≤ H.card ∧ ∀ p : ℕ, p.Prime → ∃ x : ℕ, ∀ a ∈ H, ¬ p ∣ x + a := by
  classical
  let f : ℕ → ℕ := fun i => k.factorial * i
  have hf : Function.Injective f := by
    intro i j hij
    exact Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos k) hij
  refine ⟨(Finset.range k).image f, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hf, Finset.card_range]
  · intro p hp
    by_cases hpk : p ≤ k
    · refine ⟨1, ?_⟩
      intro a ha
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp ha
      intro hdvd
      have hp_fac : p ∣ k.factorial := Nat.dvd_factorial hp.pos hpk
      have hp_mul : p ∣ k.factorial * i := dvd_mul_of_dvd_left hp_fac i
      have hp_one : p ∣ 1 := (Nat.dvd_add_left hp_mul).mp hdvd
      exact hp.not_dvd_one hp_one
    · have hkp : k < p := Nat.lt_of_not_ge hpk
      have : NeZero p := ⟨hp.ne_zero⟩
      let bad : Finset (ZMod p) := (Finset.range k).image (fun i => -((f i : ℕ) : ZMod p))
      have hcard : bad.card < Fintype.card (ZMod p) := by
        rw [ZMod.card p]
        calc bad.card ≤ (Finset.range k).card := Finset.card_image_le
          _ = k := Finset.card_range k
          _ < p := hkp
      have hne : (Finset.univ \ bad).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hemp
        have hsub : (Finset.univ : Finset (ZMod p)) ⊆ bad := Finset.sdiff_eq_empty_iff_subset.mp hemp
        have hle := Finset.card_le_card hsub
        rw [Finset.card_univ] at hle
        omega
      obtain ⟨r, hr⟩ := hne
      have hr_not : r ∉ bad := (Finset.mem_sdiff.mp hr).2
      refine ⟨r.val, ?_⟩
      intro a ha hdvd
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
      have hzero : ((r.val + f i : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ p).mpr hdvd
      rw [Nat.cast_add, ZMod.natCast_zmod_val] at hzero
      have hreq : r = -((f i : ℕ) : ZMod p) := eq_neg_of_add_eq_zero_left hzero
      exact hr_not (Finset.mem_image.mpr ⟨i, hi, hreq.symm⟩)

/-- Bounded gaps between primes from the Maynard-Tao r = 2 prime-tuple statement. -/
theorem maynard_two_to_bounded_gaps
    (hMT : ∃ k : ℕ, ∀ H : Finset ℕ, k ≤ H.card →
      (∀ p : ℕ, p.Prime → ∃ x : ℕ, ∀ a ∈ H, ¬ p ∣ x + a) →
      ∀ N : ℕ, ∃ x : ℕ, N < x ∧ 2 ≤ (H.filter (fun a => (x + a).Prime)).card) :
    ∃ B : ℕ, ∀ N : ℕ, ∃ n ≥ N, primeGap n ≤ B := by
  classical
  obtain ⟨k, hk⟩ := hMT
  obtain ⟨H, hHcard, hHadm⟩ := exists_admissible_tuple k
  let B : ℕ := H.sup id
  refine ⟨B, fun N => ?_⟩
  let M : ℕ := Nat.nth Nat.Prime N
  obtain ⟨x, hxM, hcard⟩ := hk H hHcard hHadm M
  have h1lt : 1 < (H.filter (fun a => (x + a).Prime)).card := by omega
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp h1lt
  wlog hab' : a < b generalizing a b
  · exact this b hb a ha hab.symm (by omega)
  have haH : a ∈ H := (Finset.mem_filter.mp ha).1
  have hbH : b ∈ H := (Finset.mem_filter.mp hb).1
  have hpa : (x + a).Prime := (Finset.mem_filter.mp ha).2
  have hpb : (x + b).Prime := (Finset.mem_filter.mp hb).2
  obtain ⟨i, hi⟩ : ∃ i : ℕ, Nat.nth Nat.Prime i = x + a := Nat.subset_range_nth hpa
  obtain ⟨j, hj⟩ : ∃ j : ℕ, Nat.nth Nat.Prime j = x + b := Nat.subset_range_nth hpb
  have hmono := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have hNi : N ≤ i := by
    have hlt : Nat.nth Nat.Prime N < Nat.nth Nat.Prime i := by
      change M < Nat.nth Nat.Prime i
      rw [hi]
      omega
    exact (hmono.lt_iff_lt.mp hlt).le
  have hij : i < j := hmono.lt_iff_lt.mp (by rw [hi, hj]; omega)
  have hnext : Nat.nth Nat.Prime (i + 1) ≤ x + b := hj ▸ hmono.monotone (by omega)
  have hbB : b ≤ B := Finset.le_sup (f := id) hbH
  refine ⟨i, hNi, ?_⟩
  unfold primeGap
  omega

/-- Bounded prime gaps immediately imply gaps below eps * log n for arbitrarily large n. -/
theorem bounded_gaps_to_core
    (hB : ∃ B : ℕ, ∀ N : ℕ, ∃ n ≥ N, primeGap n ≤ B) :
    ∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ n ≥ N, (primeGap n : ℝ) < ε * log n := by
  obtain ⟨B, hB⟩ := hB
  intro ε hε N
  let M : ℕ := max N (max 2 (⌈Real.exp (((B : ℝ) + 1) / ε)⌉₊ + 1))
  obtain ⟨n, hnM, hgap⟩ := hB M
  have hnN : N ≤ n := (le_max_left _ _).trans hnM
  have hn2 : 2 ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans hnM)
  have hnExp : Real.exp (((B : ℝ) + 1) / ε) < (n : ℝ) := by
    have h1 : ⌈Real.exp (((B : ℝ) + 1) / ε)⌉₊ + 1 ≤ n :=
      (le_max_right _ _).trans ((le_max_right _ _).trans hnM)
    have h2 : Real.exp (((B : ℝ) + 1) / ε) ≤ (⌈Real.exp (((B : ℝ) + 1) / ε)⌉₊ : ℝ) :=
      Nat.le_ceil _
    have h3 : (⌈Real.exp (((B : ℝ) + 1) / ε)⌉₊ : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast h1
    linarith
  have hlog : ((B : ℝ) + 1) / ε < Real.log (n : ℝ) := by
    rw [← Real.log_exp (((B : ℝ) + 1) / ε)]
    exact Real.log_lt_log (Real.exp_pos _) hnExp
  have hmul : (B : ℝ) + 1 < ε * Real.log (n : ℝ) := by
    have h := (div_lt_iff₀ hε).mp hlog
    linarith
  have hgapR : (primeGap n : ℝ) ≤ (B : ℝ) := by exact_mod_cast hgap
  exact ⟨n, hnN, by linarith⟩

/-- Glue: the small-gap statement gives that 0 is a cluster point. -/
theorem glue
    (h : ∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ n ≥ N, (primeGap n : ℝ) < ε * log n) :
    MapClusterPt (0 : ℝ) atTop Erdos5.normalizedGap := by
  rw [Metric.nhds_basis_ball.mapClusterPt_iff_frequently]
  intro ε hε
  rw [frequently_atTop]
  intro N
  obtain ⟨n, hn, hgap⟩ := h ε hε (max N 2)
  refine ⟨n, le_trans (le_max_left _ _) hn, ?_⟩
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast le_trans (le_max_right _ _) hn
  have hlog : 0 < log (n : ℝ) := log_pos (by linarith)
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg (Erdos5.normalizedGap_nonneg n)]
  unfold Erdos5.normalizedGap
  rw [div_lt_iff₀ hlog]
  exact hgap


theorem main : H1 → H2 → type_of% @Erdos5.erdos_5.variants.goldston_pintz_yildirim := by
  intro h1 h2
  obtain ⟨θ, hθ, hBV⟩ := h1
  exact glue (bounded_gaps_to_core (maynard_two_to_bounded_gaps (h2 θ hθ hBV)))

end OMA.R_Erdos5_erdos_5_variants_goldston_pintz_yildirim_R2

-- ===== Goldston-Pintz-Yildirim reduction R2.H1.R1 (Bombieri-Vinogradov split) =====

-- Reduction Erdos5.erdos_5.variants.goldston_pintz_yildirim.R2.H1.R1 of step
-- Erdos5.erdos_5.variants.goldston_pintz_yildirim.R2.H1
-- Credit: @bluesky314
-- Real-analysis / Abel-summation glue adapted from Jonas Whidden (@kimihiro64),
-- Bombieri-Vinogradov in Lean (commit 7a1748306e026825ed6a5555516cc2f28989b2ac, Apache-2.0).

/-!
# Bombieri–Vinogradov centered at Chebyshev `ϑ(x) / φ(q)`

Reduces `Erdos5.erdos_5.variants.goldston_pintz_yildirim.R2.H1` to:
* `H1`: Orthogonality, character induction, and Euler-factor lifting to primitive conductors.
* `H2`: Maximal Siegel–Walfisz bound for individual nonprincipal primitive characters.
* `H3`: Vaughan's cumulative mean-value / Large Sieve bound over primitive conductors.
-/

/- Scalar cutoff, reciprocal Abel summation and logarithmic estimates adapted from
Jonas Whidden (@kimihiro64), Bombieri–Vinogradov in Lean, commit
7a1748306e026825ed6a5555516cc2f28989b2ac, used under Apache-2.0. -/
section
namespace BombieriVinogradov.RealAnalysis


theorem floor_half_bounds {T : Real} (hT : 2 <= T) :
    And (1 <= Nat.floor T)
      (And ((Nat.floor T : Real) <= T) (T / 2 <= (Nat.floor T : Real))) := by
  have hOne : (1 : Real) <= T := by linarith
  have hRaw : (((1 : Nat) : Real) <= T) := by simpa only [Nat.cast_one] using hOne
  have hUpper : (Nat.floor T : Real) <= T := Nat.floor_le (show 0 <= T by linarith)
  refine And.intro (Nat.le_floor hRaw) (And.intro hUpper ?_)
  have hFloor := Nat.lt_floor_add_one T
  linarith

end BombieriVinogradov.RealAnalysis
end

section
namespace BombieriVinogradov.RealAnalysis


theorem polylog_floor_cutoff_bounds {X B : Real}
    (hX : Real.exp (4 : Real) <= X) (hB : 1 <= B) :
    And (1 <= Nat.floor ((Real.log X) ^ B))
      (And ((Nat.floor ((Real.log X) ^ B) : Real) <= (Real.log X) ^ B)
        ((Real.log X) ^ B / 2 <= (Nat.floor ((Real.log X) ^ B) : Real))) := by
  have hXPos : 0 < X := (Real.exp_pos (4 : Real)).trans_le hX
  have hLogFour : 4 <= Real.log X := (Real.le_log_iff_exp_le hXPos).mpr hX
  have hLogOne : 1 <= Real.log X := by linarith
  have hPower : Real.log X <= (Real.log X) ^ B := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hLogOne hB
  have hTwo : 2 <= (Real.log X) ^ B := by linarith
  exact floor_half_bounds hTwo

end BombieriVinogradov.RealAnalysis
end

section
namespace BombieriVinogradov.RealAnalysis


theorem exists_bounded_half_power_gap {theta : Real} (hTheta : theta < 1 / 2) :
    exists delta : Real, And (0 < delta) (And (delta <= 1 / 6) (theta + delta <= 1 / 2)) := by
  have hPos : 0 < min (1 / 6 : Real) (1 / 2 - theta) :=
    lt_min (by linarith) (by linarith)
  have hCap := min_le_left (1 / 6 : Real) (1 / 2 - theta)
  have hGap := min_le_right (1 / 6 : Real) (1 / 2 - theta)
  exact Exists.intro (min (1 / 6 : Real) (1 / 2 - theta))
    (And.intro hPos (And.intro hCap (by linarith)))

end BombieriVinogradov.RealAnalysis
end

section
namespace BombieriVinogradov.RealAnalysis


theorem eventually_log_rpow_le_rpow (b : Real) {delta : Real} (hDelta : 0 < delta) :
    Filter.Eventually (fun X : Real => (Real.log X) ^ b <= X ^ delta) Filter.atTop := by
  have hBound := (_root_.isLittleO_log_rpow_rpow_atTop b hDelta).def
    (show (0 : Real) < 1 from zero_lt_one)
  refine (hBound.and (Filter.eventually_ge_atTop (1 : Real))).mono ?_
  intro X h
  have hX : 0 <= X := zero_le_one.trans h.2
  have hLog : 0 <= (Real.log X) ^ b := Real.rpow_nonneg (Real.log_nonneg h.2) b
  have hPower : 0 <= X ^ delta := Real.rpow_nonneg hX delta
  simpa only [Real.norm_of_nonneg hLog, Real.norm_of_nonneg hPower, one_mul] using h.1

end BombieriVinogradov.RealAnalysis
end

section
namespace BombieriVinogradov.RealAnalysis


theorem sum_Icc_le_sum_Icc_add_sum_Ioc (F : Nat -> Real) (hF : forall n, 0 <= F n)
    (R Q : Nat) :
    Finset.sum (Finset.Icc 1 Q) F <=
      Finset.sum (Finset.Icc 1 R) F + Finset.sum (Finset.Ioc R Q) F := by
  have hCover : forall n, (Finset.Icc 1 Q : Set Nat) n ->
      ((Union.union (Finset.Icc 1 R) (Finset.Ioc R Q) : Finset Nat) : Set Nat) n := by
    intro n hn
    have hAlternatives : Or ((Finset.Icc 1 R : Set Nat) n)
        ((Finset.Ioc R Q : Set Nat) n) := by
      by_cases hnR : n <= R
      case pos =>
        exact Or.inl (Finset.mem_Icc.mpr (And.intro (Finset.mem_Icc.mp hn).1 hnR))
      case neg =>
        exact Or.inr (Finset.mem_Ioc.mpr (And.intro (Nat.lt_of_not_ge hnR)
          (Finset.mem_Icc.mp hn).2))
    exact (Finset.mem_union (a := n) (s := Finset.Icc 1 R)
      (t := Finset.Ioc R Q)).mpr hAlternatives
  have hDisjoint : Disjoint (Finset.Icc 1 R) (Finset.Ioc R Q) :=
    Finset.disjoint_left.mpr (fun _ hn hnTail =>
      (Nat.not_lt_of_ge (Finset.mem_Icc.mp hn).2) (Finset.mem_Ioc.mp hnTail).1)
  calc
    Finset.sum (Finset.Icc 1 Q) F <=
        Finset.sum (Union.union (Finset.Icc 1 R) (Finset.Ioc R Q)) F :=
      Finset.sum_le_sum_of_subset_of_nonneg hCover (fun n _ _ => hF n)
    _ = Finset.sum (Finset.Icc 1 R) F + Finset.sum (Finset.Ioc R Q) F :=
      Finset.sum_union hDisjoint

end BombieriVinogradov.RealAnalysis
end

section
namespace BombieriVinogradov.RealAnalysis


theorem quadratic_div_boundary_le (a b c q r : Real)
    (ha : 0 <= a) (hr : 0 < r) (hrq : r <= q) :
    (a + b * q + c * q ^ 2) / q <= a / r + b + c * q := by
  have hq : 0 < q := hr.trans_le hrq
  have hqZero : Ne q 0 := by positivity
  have hIdentity : (a + b * q + c * q ^ 2) / q = a / q + b + c * q := by
    field_simp
  have hConstant : a / q <= a / r := div_le_div_of_nonneg_left ha hr hrq
  rw [hIdentity]
  linarith

end BombieriVinogradov.RealAnalysis
end

section
namespace BombieriVinogradov.RealAnalysis


theorem quadratic_div_reciprocal_kernel_le (a b c k : Real) (hc : 0 <= c) (hk : 0 < k) :
    (a + b * k + c * k ^ 2) / (k * (k + 1)) <=
      a / (k * (k + 1)) + b / (k + 1) + c := by
  have hkZero : Ne k 0 := by positivity
  have hkOne : Ne (k + 1) 0 := by positivity
  have hIdentity : (a + b * k + c * k ^ 2) / (k * (k + 1)) =
      a / (k * (k + 1)) + b / (k + 1) + c - c / (k + 1) := by
    field_simp
    ring
  have hRemainder : 0 <= c / (k + 1) := by positivity
  rw [hIdentity]
  linarith

end BombieriVinogradov.RealAnalysis
end

section
namespace BombieriVinogradov.RealAnalysis


theorem mul_sub_reciprocal_eq_div_mul (a x : Real)
    (hx : Ne x 0) (hxOne : Ne (x + 1) 0) :
    a * (1 / x - 1 / (x + 1)) = a / (x * (x + 1)) := by
  field_simp
  ring

end BombieriVinogradov.RealAnalysis
end

section
namespace BombieriVinogradov.RealAnalysis


theorem sum_reciprocal_product_Ico {R Q : Nat} (hR : 1 <= R) (hRQ : R <= Q) :
    Finset.sum (Finset.Ico R Q) (fun k => 1 / ((k : Real) * ((k : Real) + 1))) =
      1 / (R : Real) - 1 / (Q : Real) := by
  induction Q, hRQ using Nat.le_induction with
  | base => simp
  | succ Q hRQ ih =>
    have hQ : 0 < Q := Nat.lt_of_lt_of_le Nat.zero_lt_one (hR.trans hRQ)
    have hQReal : (0 : Real) < (Q : Real) := Nat.cast_pos.mpr hQ
    have hDiff : 1 / (Q : Real) - 1 / ((Q : Real) + 1) =
        1 / ((Q : Real) * ((Q : Real) + 1)) := by
      simpa only [one_mul] using mul_sub_reciprocal_eq_div_mul 1 (Q : Real)
        (by positivity) (by positivity)
    rw [Finset.sum_Ico_succ_top hRQ, ih, <- hDiff]
    simp only [Nat.cast_add, Nat.cast_one]
    ring


theorem sum_reciprocal_product_Ico_le {R Q : Nat} (hR : 1 <= R) (hRQ : R <= Q) :
    Finset.sum (Finset.Ico R Q) (fun k => 1 / ((k : Real) * ((k : Real) + 1))) <=
      1 / (R : Real) := by
  rw [sum_reciprocal_product_Ico hR hRQ]
  have hInv : (0 : Real) <= 1 / (Q : Real) := by positivity
  linarith

end BombieriVinogradov.RealAnalysis
end

section
namespace BombieriVinogradov.RealAnalysis

theorem sum_one_div_Icc_le_one_add_log (Q : Nat) :
    Finset.sum (Finset.Icc 1 Q) (fun n : Nat => 1 / (n : Real)) <=
      1 + Real.log (Q : Real) := by
  calc
    Finset.sum (Finset.Icc 1 Q) (fun n : Nat => 1 / (n : Real)) = (harmonic Q : Real) := by
      rw [harmonic_eq_sum_Icc, Rat.cast_sum]
      simp only [Rat.cast_inv, Rat.cast_natCast, one_div]
    _ <= 1 + Real.log (Q : Real) := harmonic_le_one_add_log Q

end BombieriVinogradov.RealAnalysis
end

section
namespace BombieriVinogradov.RealAnalysis


theorem sum_one_div_add_one_Ico_le {R Q : Nat} (hR : 1 <= R) :
    Finset.sum (Finset.Ico R Q) (fun k => 1 / ((k : Real) + 1)) <=
      1 + Real.log (Q : Real) := by
  have hSubset : forall k, (Finset.Ico R Q : Set Nat) k ->
      (Finset.Icc 1 Q : Set Nat) k := by
    intro k hk
    exact Finset.mem_Icc.mpr (And.intro (hR.trans (Finset.mem_Ico.mp hk).1)
      (Finset.mem_Ico.mp hk).2.le)
  calc
    Finset.sum (Finset.Ico R Q) (fun k => 1 / ((k : Real) + 1)) <=
        Finset.sum (Finset.Ico R Q) (fun k => 1 / (k : Real)) := by
      apply Finset.sum_le_sum
      intro k hk
      have hkPos : 0 < k := Nat.lt_of_lt_of_le Nat.zero_lt_one
        (hR.trans (Finset.mem_Ico.mp hk).1)
      have hkReal : (0 : Real) < (k : Real) := Nat.cast_pos.mpr hkPos
      exact one_div_le_one_div_of_le hkReal (by linarith)
    _ <= Finset.sum (Finset.Icc 1 Q) (fun k => 1 / (k : Real)) :=
      Finset.sum_le_sum_of_subset_of_nonneg hSubset (fun k _ _ => by positivity)
    _ <= 1 + Real.log (Q : Real) := sum_one_div_Icc_le_one_add_log Q

end BombieriVinogradov.RealAnalysis
end

section
namespace BombieriVinogradov.RealAnalysis


theorem sum_quadratic_div_reciprocal_kernel_le (a b c : Real)
    (ha : 0 <= a) (hb : 0 <= b) (hc : 0 <= c) {R Q : Nat}
    (hR : 1 <= R) (hRQ : R <= Q) :
    Finset.sum (Finset.Ico R Q)
        (fun k => (a + b * (k : Real) + c * (k : Real) ^ 2) /
          ((k : Real) * ((k : Real) + 1))) <=
      a / (R : Real) + b * (1 + Real.log (Q : Real)) + c * (Q : Real) := by
  have hCard : ((Finset.Ico R Q).card : Real) <= (Q : Real) := by
    rw [Nat.card_Ico]
    exact Nat.cast_le.mpr (Nat.sub_le Q R)
  have hConstant := mul_le_mul_of_nonneg_left
    (sum_reciprocal_product_Ico_le hR hRQ) ha
  have hLinear := mul_le_mul_of_nonneg_left
    (sum_one_div_add_one_Ico_le (Q := Q) hR) hb
  have hQuadratic := mul_le_mul_of_nonneg_right hCard hc
  calc
    Finset.sum (Finset.Ico R Q)
        (fun k => (a + b * (k : Real) + c * (k : Real) ^ 2) /
          ((k : Real) * ((k : Real) + 1))) <=
        Finset.sum (Finset.Ico R Q)
          (fun k => a / ((k : Real) * ((k : Real) + 1)) +
            b / ((k : Real) + 1) + c) := by
      apply Finset.sum_le_sum
      intro k hk
      have hkPos : 0 < k := Nat.lt_of_lt_of_le Nat.zero_lt_one
        (hR.trans (Finset.mem_Ico.mp hk).1)
      exact quadratic_div_reciprocal_kernel_le a b c (k : Real) hc
        (Nat.cast_pos.mpr hkPos)
    _ = a * Finset.sum (Finset.Ico R Q)
          (fun k => 1 / ((k : Real) * ((k : Real) + 1))) +
        b * Finset.sum (Finset.Ico R Q) (fun k => 1 / ((k : Real) + 1)) +
        ((Finset.Ico R Q).card : Real) * c := by
      simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
        Finset.mul_sum, mul_one_div]
    _ <= a * (1 / (R : Real)) + b * (1 + Real.log (Q : Real)) + (Q : Real) * c :=
      add_le_add (add_le_add hConstant hLinear) hQuadratic
    _ = a / (R : Real) + b * (1 + Real.log (Q : Real)) + c * (Q : Real) := by
      rw [mul_one_div]
      ring

end BombieriVinogradov.RealAnalysis
end

section
namespace BombieriVinogradov.RealAnalysis


theorem sum_Ioc_mul_eq_abel (F g : Nat -> Real) {R Q : Nat} (hRQ : R <= Q) :
    Finset.sum (Finset.Ioc R Q) (fun n => F n * g n) =
      Finset.sum (Finset.Icc 1 Q) F * g Q -
        Finset.sum (Finset.Icc 1 R) F * g R +
          Finset.sum (Finset.Ico R Q)
            (fun k => Finset.sum (Finset.Icc 1 k) F * (g k - g (k + 1))) := by
  induction Q, hRQ using Nat.le_induction with
  | base => simp
  | succ Q hRQ ih =>
    rw [Finset.sum_Ioc_succ_top hRQ, Finset.sum_Ico_succ_top hRQ,
      Finset.sum_Icc_succ_top (Nat.succ_pos Q), ih]
    ring

end BombieriVinogradov.RealAnalysis
end

section
namespace BombieriVinogradov.RealAnalysis


theorem sum_Ioc_div_eq_abel (F : Nat -> Real) {R Q : Nat}
    (hR : 1 <= R) (hRQ : R <= Q) :
    Finset.sum (Finset.Ioc R Q) (fun n => F n / (n : Real)) =
      Finset.sum (Finset.Icc 1 Q) F / (Q : Real) -
        Finset.sum (Finset.Icc 1 R) F / (R : Real) +
          Finset.sum (Finset.Ico R Q)
            (fun k => Finset.sum (Finset.Icc 1 k) F / ((k : Real) * ((k : Real) + 1))) := by
  have hAbel := sum_Ioc_mul_eq_abel F (fun n => 1 / (n : Real)) hRQ
  simp only [mul_one_div] at hAbel
  rw [hAbel]
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  have hkPos : 0 < k := Nat.lt_of_lt_of_le Nat.zero_lt_one
    (hR.trans (Finset.mem_Ico.mp hk).1)
  have hkReal : (0 : Real) < (k : Real) := Nat.cast_pos.mpr hkPos
  simp only [Nat.cast_add, Nat.cast_one]
  exact mul_sub_reciprocal_eq_div_mul (Finset.sum (Finset.Icc 1 k) F) (k : Real)
    (by positivity) (by positivity)

end BombieriVinogradov.RealAnalysis
end

section
namespace BombieriVinogradov.RealAnalysis


theorem sum_Ioc_div_le_of_quadratic_partial_sums (F : Nat -> Real) (a b c : Real)
    (ha : 0 <= a) (hb : 0 <= b) (hc : 0 <= c) (hF : forall n, 0 <= F n)
    {R Q : Nat} (hR : 1 <= R) (hRQ : R <= Q)
    (hBound : forall k : Nat, 1 <= k -> k <= Q ->
      Finset.sum (Finset.Icc 1 k) F <= a + b * (k : Real) + c * (k : Real) ^ 2) :
    Finset.sum (Finset.Ioc R Q) (fun n => F n / (n : Real)) <=
      2 * a / (R : Real) + b * (2 + Real.log (Q : Real)) + 2 * c * (Q : Real) := by
  have hRReal : (0 : Real) < (R : Real) :=
    Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hR)
  have hRQReal : (R : Real) <= (Q : Real) := Nat.cast_le.mpr hRQ
  have hBoundary : Finset.sum (Finset.Icc 1 Q) F / (Q : Real) <=
      a / (R : Real) + b + c * (Q : Real) :=
    (div_le_div_of_nonneg_right (hBound Q (hR.trans hRQ) (Nat.le_refl Q))
      (Nat.cast_nonneg Q)).trans
      (quadratic_div_boundary_le a b c (Q : Real) (R : Real) ha hRReal hRQReal)
  have hKernel :
      Finset.sum (Finset.Ico R Q)
        (fun k => Finset.sum (Finset.Icc 1 k) F / ((k : Real) * ((k : Real) + 1))) <=
      Finset.sum (Finset.Ico R Q)
        (fun k => (a + b * (k : Real) + c * (k : Real) ^ 2) /
          ((k : Real) * ((k : Real) + 1))) := by
    apply Finset.sum_le_sum
    intro k hk
    exact div_le_div_of_nonneg_right
      (hBound k (hR.trans (Finset.mem_Ico.mp hk).1) (Finset.mem_Ico.mp hk).2.le)
      (by positivity)
  have hKernelBound := hKernel.trans
    (sum_quadratic_div_reciprocal_kernel_le a b c ha hb hc hR hRQ)
  have hDiscard : 0 <= Finset.sum (Finset.Icc 1 R) F / (R : Real) :=
    div_nonneg (Finset.sum_nonneg (fun n _ => hF n)) (Nat.cast_nonneg R)
  rw [sum_Ioc_div_eq_abel F hR hRQ]
  calc
    Finset.sum (Finset.Icc 1 Q) F / (Q : Real) -
        Finset.sum (Finset.Icc 1 R) F / (R : Real) +
          Finset.sum (Finset.Ico R Q)
            (fun k => Finset.sum (Finset.Icc 1 k) F / ((k : Real) * ((k : Real) + 1))) <=
        (a / (R : Real) + b + c * (Q : Real)) +
          (a / (R : Real) + b * (1 + Real.log (Q : Real)) + c * (Q : Real)) := by
      linarith
    _ = 2 * a / (R : Real) + b * (2 + Real.log (Q : Real)) +
        2 * c * (Q : Real) := by ring


theorem sum_Ioc_div_le_of_scaled_quadratic_partial_sums
    (F : Nat -> Real) (L a b c : Real) (hL : 0 <= L)
    (ha : 0 <= a) (hb : 0 <= b) (hc : 0 <= c) (hF : forall n, 0 <= F n)
    {R Q : Nat} (hR : 1 <= R) (hRQ : R <= Q)
    (hBound : forall k : Nat, 1 <= k -> k <= Q ->
      Finset.sum (Finset.Icc 1 k) F <= L * (a + b * (k : Real) + c * (k : Real) ^ 2)) :
    Finset.sum (Finset.Ioc R Q) (fun n => F n / (n : Real)) <=
      L * (2 * a / (R : Real) + b * (2 + Real.log (Q : Real)) +
        2 * c * (Q : Real)) := by
  have hScaled : forall k : Nat, 1 <= k -> k <= Q ->
      Finset.sum (Finset.Icc 1 k) F <=
        L * a + (L * b) * (k : Real) + (L * c) * (k : Real) ^ 2 := by
    intro k hk hkQ
    calc
      Finset.sum (Finset.Icc 1 k) F <=
          L * (a + b * (k : Real) + c * (k : Real) ^ 2) := hBound k hk hkQ
      _ = L * a + (L * b) * (k : Real) + (L * c) * (k : Real) ^ 2 := by ring
  calc
    Finset.sum (Finset.Ioc R Q) (fun n => F n / (n : Real)) <=
        2 * (L * a) / (R : Real) + (L * b) * (2 + Real.log (Q : Real)) +
          2 * (L * c) * (Q : Real) :=
      sum_Ioc_div_le_of_quadratic_partial_sums F (L * a) (L * b) (L * c)
        (by positivity) (by positivity) (by positivity) hF hR hRQ hScaled
    _ = L * (2 * a / (R : Real) + b * (2 + Real.log (Q : Real)) +
        2 * c * (Q : Real)) := by ring

end BombieriVinogradov.RealAnalysis
end

section
namespace BombieriVinogradov.RealAnalysis


theorem log_mul_nat_nonneg {X : Real} {m : Nat} (hX : 1 <= X) (hm : 1 <= m) :
    0 <= Real.log (X * (m : Real)) := by
  apply Real.log_nonneg
  have hRaw : (((1 : Nat) : Real) <= (m : Real)) := Nat.cast_le.mpr hm
  have hM : (1 : Real) <= (m : Real) := by simpa only [Nat.cast_one] using hRaw
  calc
    (1 : Real) = 1 * 1 := by ring
    _ <= X * (m : Real) := by gcongr


theorem log_mul_nat_pow_le {X : Real} {m n : Nat}
    (hX : 1 <= X) (hm : 1 <= m) (hmn : m <= n) (p : Nat) :
    Real.log (X * (m : Real)) ^ p <= Real.log (X * (n : Real)) ^ p := by
  have hXPos : 0 < X := by linarith
  have hMPos : (0 : Real) < (m : Real) :=
    Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hm)
  have hProductPos : 0 < X * (m : Real) := by positivity
  have hProduct : X * (m : Real) <= X * (n : Real) :=
    mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hmn) hXPos.le
  have hLog := Real.log_le_log hProductPos hProduct
  have hNonneg := log_mul_nat_nonneg hX hm
  gcongr

end BombieriVinogradov.RealAnalysis
end

section
namespace BombieriVinogradov.RealAnalysis


theorem conductor_log_range {X : Real} {Q : Nat}
    (hX : Real.exp (4 : Real) <= X) (hQ : 1 <= Q) (hQX : (Q : Real) <= X) :
    And (4 <= Real.log X)
      (And (0 <= Real.log (Q : Real))
        (And (Real.log (Q : Real) <= Real.log X)
          (And (0 <= Real.log (X * (Q : Real)))
            (Real.log (X * (Q : Real)) <= 2 * Real.log X)))) := by
  have hXPos : 0 < X := (Real.exp_pos (4 : Real)).trans_le hX
  have hLogFour : 4 <= Real.log X := (Real.le_log_iff_exp_le hXPos).mpr hX
  have hQPos : (0 : Real) < (Q : Real) :=
    Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hQ)
  have hQNonneg : 0 <= Real.log (Q : Real) := Real.log_natCast_nonneg Q
  have hQLe : Real.log (Q : Real) <= Real.log X := Real.log_le_log hQPos hQX
  have hProduct : Real.log (X * (Q : Real)) = Real.log X + Real.log (Q : Real) :=
    Real.log_mul (ne_of_gt hXPos) (ne_of_gt hQPos)
  have hProductNonneg : 0 <= Real.log (X * (Q : Real)) := by rw [hProduct]; linarith
  have hProductLe : Real.log (X * (Q : Real)) <= 2 * Real.log X := by rw [hProduct]; linarith
  exact And.intro hLogFour (And.intro hQNonneg
    (And.intro hQLe (And.intro hProductNonneg hProductLe)))

end BombieriVinogradov.RealAnalysis
end

section
namespace BombieriVinogradov.RealAnalysis


theorem conductor_log_envelopes {X : Real} {Q : Nat}
    (hX : Real.exp (4 : Real) <= X) (hQ : 1 <= Q) (hQX : (Q : Real) <= X) :
    And (Real.log (X * (Q : Real)) ^ 3 <= 8 * (Real.log X) ^ 3)
      (And ((1 + Real.log (Q : Real)) ^ 2 <= 4 * (Real.log X) ^ 2)
        (2 + Real.log (Q : Real) <= 3 * Real.log X)) := by
  have hRange := conductor_log_range hX hQ hQX
  have hLogFour := hRange.1
  have hQNonneg := hRange.2.1
  have hQLe := hRange.2.2.1
  have hProductNonneg := hRange.2.2.2.1
  have hProductLe := hRange.2.2.2.2
  have hCube : Real.log (X * (Q : Real)) ^ 3 <= 8 * (Real.log X) ^ 3 := by
    calc
      Real.log (X * (Q : Real)) ^ 3 <= (2 * Real.log X) ^ 3 := by gcongr
      _ = 8 * (Real.log X) ^ 3 := by ring
  have hSquareRange : 1 + Real.log (Q : Real) <= 2 * Real.log X := by linarith
  have hSquareNonneg : 0 <= 1 + Real.log (Q : Real) := by linarith
  have hSquare : (1 + Real.log (Q : Real)) ^ 2 <= 4 * (Real.log X) ^ 2 := by
    calc
      (1 + Real.log (Q : Real)) ^ 2 <= (2 * Real.log X) ^ 2 := by gcongr
      _ = 4 * (Real.log X) ^ 2 := by ring
  exact And.intro hCube (And.intro hSquare (by linarith))

end BombieriVinogradov.RealAnalysis
end

section
namespace BombieriVinogradov.RealAnalysis


theorem two_mul_div_le_of_half_le {T r X : Real}
    (hT : 0 < T) (hCut : T / 2 <= r) (hX : 0 <= X) :
    2 * X / r <= 4 * X / T := by
  calc
    2 * X / r <= 2 * X / (T / 2) :=
      div_le_div_of_nonneg_left (a := 2 * X) (b := r) (c := T / 2)
        (by positivity) (by positivity) hCut
    _ = 4 * X / T := by ring

end BombieriVinogradov.RealAnalysis
end

section
namespace BombieriVinogradov.RealAnalysis


theorem rpow_mul_div_le_div {L X u v w : Real}
    (hL : 1 <= L) (hX : 0 <= X) (hDegree : u + w <= v) :
    L ^ u * (X / L ^ v) <= X / L ^ w := by
  have hLPos : 0 < L := zero_lt_one.trans_le hL
  have hVPos : 0 < L ^ v := Real.rpow_pos_of_pos hLPos v
  have hWPos : 0 < L ^ w := Real.rpow_pos_of_pos hLPos w
  have hVNe : Ne (L ^ v) 0 := ne_of_gt hVPos
  have hWNe : Ne (L ^ w) 0 := ne_of_gt hWPos
  have hProduct : (L ^ u * (X / L ^ v)) * L ^ w <= X := by
    calc
      (L ^ u * (X / L ^ v)) * L ^ w = X * L ^ (u + w) / L ^ v := by
        rw [Real.rpow_add hLPos u w]
        ring
      _ <= X * L ^ v / L ^ v :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hL hDegree) hX)
          hVPos.le
      _ = X := by field_simp
  calc
    L ^ u * (X / L ^ v) = (L ^ u * (X / L ^ v)) * L ^ w / L ^ w := by field_simp
    _ <= X / L ^ w := div_le_div_of_nonneg_right hProduct hWPos.le


theorem pow_mul_div_le_div {L X v w : Real} (n : Nat)
    (hL : 1 <= L) (hX : 0 <= X) (hDegree : (n : Real) + w <= v) :
    L ^ n * (X / L ^ v) <= X / L ^ w := by
  simpa only [Real.rpow_natCast] using
    (rpow_mul_div_le_div (L := L) (X := X) (u := (n : Real)) (v := v) (w := w)
      hL hX hDegree)

end BombieriVinogradov.RealAnalysis
end

section
namespace BombieriVinogradov.WeightedBombieriVinogradov


theorem normalized_inverse_term {X A C : Real} {R Q : Nat}
    (hX : Real.exp (4 : Real) <= X) (hC : 0 <= C)
    (hQ : 1 <= Q) (hQX : (Q : Real) <= X)
    (hR : (Real.log X) ^ (A + 8) / 2 <= (R : Real)) :
    (C * Real.log (X * (Q : Real)) ^ 3) * (2 * X / (R : Real)) <=
      32 * C * (X / (Real.log X) ^ (A + 2)) := by
  have hRange := RealAnalysis.conductor_log_range hX hQ hQX
  have hLogOne : 1 <= Real.log X := by linarith [hRange.1]
  have hLogPos : 0 < Real.log X := by linarith
  have hXPos : 0 < X := (Real.exp_pos (4 : Real)).trans_le hX
  have hEnvelope := RealAnalysis.conductor_log_envelopes hX hQ hQX
  have hInverse := RealAnalysis.two_mul_div_le_of_half_le
    (T := (Real.log X) ^ (A + 8)) (r := (R : Real)) (X := X)
    (Real.rpow_pos_of_pos hLogPos (A + 8)) hR hXPos.le
  have hDenominator := RealAnalysis.pow_mul_div_le_div
    (L := Real.log X) (X := X) (v := A + 8) (w := A + 2) 3
    hLogOne hXPos.le (show (3 : Real) + (A + 2) <= A + 8 by linarith)
  calc
    (C * Real.log (X * (Q : Real)) ^ 3) * (2 * X / (R : Real)) <=
        (C * (8 * (Real.log X) ^ 3)) * (4 * X / (Real.log X) ^ (A + 8)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hEnvelope.1 hC) hInverse
        (by positivity) (by positivity)
    _ = 32 * C * ((Real.log X) ^ 3 * (X / (Real.log X) ^ (A + 8))) := by ring
    _ <= 32 * C * (X / (Real.log X) ^ (A + 2)) :=
      mul_le_mul_of_nonneg_left hDenominator (by positivity)

end BombieriVinogradov.WeightedBombieriVinogradov
end

section
namespace BombieriVinogradov.RealAnalysis


theorem rpow_mul_rpow_le_div_of_saving {X L b t delta w p : Real}
    (hX : 1 <= X) (hL : 1 <= L) (hLog : L ^ b <= X ^ delta)
    (hDegree : w + p <= b) (hGap : t + delta <= 1) :
    X ^ t * L ^ p <= X / L ^ w := by
  have hXPos : 0 < X := zero_lt_one.trans_le hX
  have hLPos : 0 < L := zero_lt_one.trans_le hL
  have hWPos : 0 < L ^ w := Real.rpow_pos_of_pos hLPos w
  have hWNe : Ne (L ^ w) 0 := ne_of_gt hWPos
  have hLogDegree : L ^ (w + p) <= X ^ delta :=
    (Real.rpow_le_rpow_of_exponent_le hL hDegree).trans hLog
  have hProduct : (X ^ t * L ^ p) * L ^ w <= X := by
    calc
      (X ^ t * L ^ p) * L ^ w = X ^ t * L ^ (w + p) := by
        rw [Real.rpow_add hLPos w p]
        ring
      _ <= X ^ t * X ^ delta :=
        mul_le_mul_of_nonneg_left hLogDegree (Real.rpow_nonneg hXPos.le t)
      _ = X ^ (t + delta) := (Real.rpow_add hXPos t delta).symm
      _ <= X ^ (1 : Real) := Real.rpow_le_rpow_of_exponent_le hX hGap
      _ = X := Real.rpow_one X
  calc
    X ^ t * L ^ p = (X ^ t * L ^ p) * L ^ w / L ^ w := by field_simp
    _ <= X / L ^ w := div_le_div_of_nonneg_right hProduct hWPos.le


theorem rpow_mul_pow_le_div_of_saving {X L b t delta w : Real} (p : Nat)
    (hX : 1 <= X) (hL : 1 <= L) (hLog : L ^ b <= X ^ delta)
    (hDegree : w + (p : Real) <= b) (hGap : t + delta <= 1) :
    X ^ t * L ^ p <= X / L ^ w := by
  simpa only [Real.rpow_natCast] using
    (rpow_mul_rpow_le_div_of_saving (X := X) (L := L) (b := b) (t := t)
      (delta := delta) (w := w) (p := (p : Real)) hX hL hLog hDegree hGap)

end BombieriVinogradov.RealAnalysis
end

section
namespace BombieriVinogradov.WeightedBombieriVinogradov


theorem normalized_mixed_term {X A C delta : Real} {Q : Nat}
    (hX : Real.exp (4 : Real) <= X) (hC : 0 <= C)
    (hQ : 1 <= Q) (hQX : (Q : Real) <= X)
    (hSaving : (Real.log X) ^ (A + 8) <= X ^ delta) (hDelta : delta <= 1 / 6) :
    (C * Real.log (X * (Q : Real)) ^ 3) *
        (X ^ (5 / 6 : Real) * (2 + Real.log (Q : Real))) <=
      24 * C * (X / (Real.log X) ^ (A + 2)) := by
  have hRange := RealAnalysis.conductor_log_range hX hQ hQX
  have hLogOne : 1 <= Real.log X := by linarith [hRange.1]
  have hXPos : 0 < X := (Real.exp_pos (4 : Real)).trans_le hX
  have hQLogNonneg : 0 <= Real.log (Q : Real) := hRange.2.1
  have hEnvelope := RealAnalysis.conductor_log_envelopes hX hQ hQX
  have hXOne : 1 <= X := (Real.one_le_exp (show (0 : Real) <= 4 by linarith)).trans hX
  have hPower := RealAnalysis.rpow_mul_pow_le_div_of_saving
    (X := X) (L := Real.log X) (b := A + 8) (t := (5 / 6 : Real))
    (delta := delta) (w := A + 2) 4 hXOne hLogOne hSaving
    (show (A + 2) + (4 : Real) <= A + 8 by linarith) (by linarith)
  have hLinear : X ^ (5 / 6 : Real) * (2 + Real.log (Q : Real)) <=
      X ^ (5 / 6 : Real) * (3 * Real.log X) :=
    mul_le_mul_of_nonneg_left hEnvelope.2.2 (Real.rpow_nonneg hXPos.le (5 / 6))
  calc
    (C * Real.log (X * (Q : Real)) ^ 3) *
        (X ^ (5 / 6 : Real) * (2 + Real.log (Q : Real))) <=
      (C * (8 * (Real.log X) ^ 3)) * (X ^ (5 / 6 : Real) * (3 * Real.log X)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hEnvelope.1 hC) hLinear
        (by positivity) (by positivity)
    _ = 24 * C * (X ^ (5 / 6 : Real) * (Real.log X) ^ 4) := by ring
    _ <= 24 * C * (X / (Real.log X) ^ (A + 2)) :=
      mul_le_mul_of_nonneg_left hPower (by positivity)

end BombieriVinogradov.WeightedBombieriVinogradov
end

section
namespace BombieriVinogradov.WeightedBombieriVinogradov


theorem normalized_root_term {X A C theta delta : Real} {Q : Nat}
    (hX : Real.exp (4 : Real) <= X) (hC : 0 <= C)
    (hQ : 1 <= Q) (hQX : (Q : Real) <= X) (hPowerQ : (Q : Real) <= X ^ theta)
    (hSaving : (Real.log X) ^ (A + 8) <= X ^ delta)
    (hGap : theta + delta <= 1 / 2) :
    (C * Real.log (X * (Q : Real)) ^ 3) * (2 * X ^ (1 / 2 : Real) * (Q : Real)) <=
      16 * C * (X / (Real.log X) ^ (A + 2)) := by
  have hRange := RealAnalysis.conductor_log_range hX hQ hQX
  have hLogOne : 1 <= Real.log X := by linarith [hRange.1]
  have hXPos : 0 < X := (Real.exp_pos (4 : Real)).trans_le hX
  have hEnvelope := RealAnalysis.conductor_log_envelopes hX hQ hQX
  have hXOne : 1 <= X := (Real.one_le_exp (show (0 : Real) <= 4 by linarith)).trans hX
  have hPower := RealAnalysis.rpow_mul_pow_le_div_of_saving
    (X := X) (L := Real.log X) (b := A + 8) (t := (1 / 2 : Real) + theta)
    (delta := delta) (w := A + 2) 3 hXOne hLogOne hSaving
    (show (A + 2) + (3 : Real) <= A + 8 by linarith) (by linarith)
  have hRoot : 2 * X ^ (1 / 2 : Real) * (Q : Real) <=
      2 * X ^ (1 / 2 : Real) * X ^ theta :=
    mul_le_mul_of_nonneg_left hPowerQ (by positivity)
  calc
    (C * Real.log (X * (Q : Real)) ^ 3) * (2 * X ^ (1 / 2 : Real) * (Q : Real)) <=
        (C * (8 * (Real.log X) ^ 3)) * (2 * X ^ (1 / 2 : Real) * X ^ theta) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hEnvelope.1 hC) hRoot
        (by positivity) (by positivity)
    _ = 16 * C * (X ^ ((1 / 2 : Real) + theta) * (Real.log X) ^ 3) := by
      rw [Real.rpow_add hXPos (1 / 2) theta]
      ring
    _ <= 16 * C * (X / (Real.log X) ^ (A + 2)) :=
      mul_le_mul_of_nonneg_left hPower (by positivity)

end BombieriVinogradov.WeightedBombieriVinogradov
end

namespace OMA.R_Erdos5_erdos_5_variants_goldston_pintz_yildirim_R2_H1_R1

open Finset Real Filter ArithmeticFunction
open scoped Classical

/-- Orthogonality, induction of characters, and summed Euler correction to primitive conductors. -/
def H1 : Prop :=
  let P (x d : ℕ) := (∑ χ ∈ ((Finset.univ.filter
    (fun χ : DirichletCharacter ℂ d => χ.IsPrimitive)).erase 1),
      (Finset.range (x + 1)).sup' (by simp) (fun y => ‖∑ n ∈ Icc 1 y,
        (Λ n : ℂ) * χ (n : ZMod d)‖)) / (d.totient : ℝ)
  ∀ x Q : ℕ, 2 < x → ∃ M : ℕ → ℝ,
    (∀ q ∈ Icc 1 Q, ∀ a : (ZMod q)ˣ, ∀ t ≤ x,
      |∑ n ∈ Icc 1 t, ((if (n : ZMod q) = (a : ZMod q) then (1 : ℝ) else 0)
        - 1 / q.totient) * (Λ n : ℝ)| ≤ M q) ∧
    ∑ q ∈ Icc 1 Q, M q ≤ (1 + Real.log Q) ^ 2 * (∑ d ∈ Icc 1 Q, P x d) +
      Q * Real.log Q * Real.log x / Real.log 2

/-- Maximal Siegel-Walfisz estimate for individual nonprincipal primitive characters. -/
def H2 : Prop :=
  ∀ A B : ℝ, 0 < A → 0 < B → ∃ C > (0 : ℝ), ∀ᶠ x : ℕ in atTop,
    ∀ d : ℕ, 1 ≤ d → (d : ℝ) ≤ (Real.log x) ^ B →
    ∀ χ : DirichletCharacter ℂ d, χ.IsPrimitive → χ ≠ 1 → ∀ y ≤ x,
      ‖∑ n ∈ Icc 1 y, (Λ n : ℂ) * χ (n : ZMod d)‖ ≤ C * x / (Real.log x) ^ A

/-- Vaughan's cumulative mean-value estimate over primitive conductors. -/
def H3 : Prop :=
  let P (x d : ℕ) := (∑ χ ∈ ((Finset.univ.filter
    (fun χ : DirichletCharacter ℂ d => χ.IsPrimitive)).erase 1),
      (Finset.range (x + 1)).sup' (by simp) (fun y => ‖∑ n ∈ Icc 1 y,
        (Λ n : ℂ) * χ (n : ZMod d)‖)) / (d.totient : ℝ)
  ∃ C > (0 : ℝ), ∀ x k : ℕ, 2 ≤ x → 1 ≤ k →
    ∑ d ∈ Icc 1 k, (d : ℝ) * P x d ≤ (C * Real.log ((x : ℝ) * k) ^ 3) *
      (x + (x : ℝ) ^ (5 / 6 : ℝ) * k + (x : ℝ) ^ (1 / 2 : ℝ) * (k : ℝ) ^ 2)

lemma finite_initial_bound (F : ℕ → ℝ) (B C : ℝ) (hC : 0 < C)
    (h : ∀ᶠ x : ℕ in atTop, F x ≤ C * x / (Real.log x) ^ B) :
    ∃ D > (0 : ℝ), ∀ x : ℕ, 2 < x → F x ≤ D * x / (Real.log x) ^ B := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 h
  let T := ∑ i ∈ range N, |F i * (Real.log i) ^ B / i|
  have t0 : 0 ≤ T := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨C + T, by linarith, ?_⟩
  intro x hx
  have xp : 0 < (x : ℝ) := by exact_mod_cast (by omega : 0 < x)
  have L : 0 < Real.log x := Real.log_pos (by exact_mod_cast (by omega : 1 < x))
  have lb := Real.rpow_pos_of_pos L B
  by_cases hnx : N ≤ x
  · exact (hN x hnx).trans (by gcongr; linarith)
  have hk : F x * (Real.log x) ^ B / x ≤ T := (le_abs_self _).trans
    (single_le_sum (fun (i : ℕ) _ => abs_nonneg (F i * (Real.log i) ^ B / i))
      (mem_range.mpr (by omega : x < N)))
  apply (le_div_iff₀ lb).mpr
  exact (div_le_iff₀ xp).mp (by linarith : F x * (Real.log x) ^ B / x ≤ C + T)

lemma primitive_conductor_mean (small : H2) (large : H3) :
    let P (x d : ℕ) := (∑ χ ∈ ((Finset.univ.filter
      (fun χ : DirichletCharacter ℂ d => χ.IsPrimitive)).erase 1),
        (Finset.range (x + 1)).sup' (by simp) (fun y => ‖∑ n ∈ Icc 1 y,
          (Λ n : ℂ) * χ (n : ZMod d)‖)) / (d.totient : ℝ)
    ∀ θ : ℝ, θ < 1 / 2 → ∀ B : ℝ, 0 < B → ∃ C > (0 : ℝ), ∀ x : ℕ, 2 < x →
      ∑ d ∈ Icc 1 ⌊(x : ℝ) ^ θ⌋₊, P x d ≤ C * x / (Real.log x) ^ B := by
  intro P θ ht B hB
  obtain ⟨V, hV, vaughan⟩ := large
  obtain ⟨δ, hδ, hcap, hgap⟩ := BombieriVinogradov.RealAnalysis.exists_bounded_half_power_gap ht
  let A := B - 2
  let E := A + 8
  have epos : 0 < E := by dsimp [E, A]; linarith
  have aB : A + 2 = B := by dsimp [A]; ring
  obtain ⟨S, hS, hs⟩ := small (B + E) E (by linarith) epos
  apply finite_initial_bound (fun x => ∑ d ∈ Icc 1 ⌊(x : ℝ) ^ θ⌋₊, P x d) B (S + 72 * V) (by positivity)
  have natlim := (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hs, natlim.eventually (eventually_ge_atTop (Real.exp 4)),
    natlim.eventually (BombieriVinogradov.RealAnalysis.eventually_log_rpow_le_rpow E hδ)] with x hs hx hsav
  let X := (x : ℝ)
  have hx4 : Real.exp 4 ≤ X := hx
  have xp : 0 < X := (Real.exp_pos _).trans_le hx4
  have L4 : 4 ≤ Real.log X := (Real.le_log_iff_exp_le xp).2 hx4
  have lp : 0 < Real.log X := by linarith
  have x2 : 2 ≤ x := by
    have hh := Real.add_one_le_exp (4 : ℝ)
    have : (2 : ℝ) ≤ X := by linarith
    change (2 : ℝ) ≤ (x : ℝ) at this
    exact_mod_cast this
  have x1 : 1 ≤ X := by change (1 : ℝ) ≤ (x : ℝ); exact_mod_cast (by omega : 1 ≤ x)
  let R := ⌊(Real.log X) ^ E⌋₊
  let Q := ⌊X ^ θ⌋₊
  have cut := BombieriVinogradov.RealAnalysis.polylog_floor_cutoff_bounds (B := E) hx4
    (by dsimp [E, A]; linarith)
  have hR : 1 ≤ R := cut.1
  have hP (d : ℕ) : 0 ≤ P x d := by
    dsimp [P]
    apply div_nonneg _ (Nat.cast_nonneg _)
    apply sum_nonneg
    intro χ _
    exact (norm_nonneg _).trans (Finset.le_sup' (fun y => ‖∑ n ∈ Icc 1 y, (Λ n : ℂ) * χ (n : ZMod d)‖) (by simp : 0 ∈ range (x + 1)))
  have sBound : ∑ d ∈ Icc 1 R, P x d ≤ S * X / (Real.log X) ^ B := by
    let K := S * X / (Real.log X) ^ (B + E)
    have kn : 0 ≤ K := by dsimp [K]; positivity
    have each (d : ℕ) (hd : d ∈ Icc 1 R) : P x d ≤ K := by
      have h1 := (mem_Icc.mp hd).1
      have dr : (d : ℝ) ≤ (Real.log X) ^ E := (Nat.cast_le.mpr (mem_Icc.mp hd).2).trans cut.2.1
      have tot : 0 < (d.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (by omega : 0 < d)
      dsimp only [P]
      apply (div_le_iff₀ tot).2
      let T := (Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ.IsPrimitive)).erase 1
      have cc : T.card ≤ d.totient := by
        have bound := card_le_univ T
        have : NeZero d := ⟨by omega⟩
        simpa only [← Nat.card_eq_fintype_card, DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity] using bound
      calc
        _ ≤ ∑ _χ ∈ T, K := by
          dsimp only [T]
          apply sum_le_sum
          intro χ hc
          apply Finset.sup'_le
          intro y hy
          exact hs d h1 dr χ (mem_filter.mp (mem_erase.mp hc).2).2 (mem_erase.mp hc).1 y
            (by have := mem_range.mp hy; omega)
        _ = (T.card : ℝ) * K := by simp
        _ ≤ _ := by rw [mul_comm K]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast cc) kn
    have hLB_ne : (Real.log X) ^ B ≠ 0 := (Real.rpow_pos_of_pos lp B).ne'
    have hLE_ne : (Real.log X) ^ E ≠ 0 := (Real.rpow_pos_of_pos lp E).ne'
    calc
      _ ≤ ∑ _d ∈ Icc 1 R, K := sum_le_sum each
      _ = (R : ℝ) * K := by simp
      _ ≤ (Real.log X) ^ E * K := mul_le_mul_of_nonneg_right cut.2.1 kn
      _ = _ := by dsimp [K]; rw [Real.rpow_add lp B E]; field_simp
  by_cases hrq : R ≤ Q
  · have hQ : 1 ≤ Q := hR.trans hrq
    have powQ : (Q : ℝ) ≤ X ^ θ := Nat.floor_le (Real.rpow_nonneg xp.le _)
    have qx : (Q : ℝ) ≤ X := powQ.trans (by
      simpa using Real.rpow_le_rpow_of_exponent_le x1 (by linarith : θ ≤ 1))
    have scale := BombieriVinogradov.RealAnalysis.log_mul_nat_nonneg x1 hQ
    have tail := BombieriVinogradov.RealAnalysis.sum_Ioc_div_le_of_scaled_quadratic_partial_sums
      (fun d => (d : ℝ) * P x d) (V * Real.log (X * Q) ^ 3) X (X ^ (5 / 6 : ℝ)) (X ^ (1 / 2 : ℝ))
      (by positivity) xp.le (by positivity) (by positivity) (fun d => mul_nonneg (Nat.cast_nonneg _) (hP d)) hR hrq
      (fun k hk hq => (vaughan x k x2 hk).trans (by
        have logle := BombieriVinogradov.RealAnalysis.log_mul_nat_pow_le x1 hk hq 3
        change (V * Real.log (X * k) ^ 3) * _ ≤ (V * Real.log (X * Q) ^ 3) * _
        gcongr))
    have cutid : ∑ d ∈ Ioc R Q, P x d = ∑ d ∈ Ioc R Q, (d : ℝ) * P x d / d := by
      apply sum_congr rfl
      intro d hd
      have pos : (0 : ℝ) < d := by exact_mod_cast (by have := (mem_Ioc.mp hd).1; omega : 0 < d)
      field_simp
    have iB := BombieriVinogradov.WeightedBombieriVinogradov.normalized_inverse_term (A := A) hx4 hV.le hQ qx cut.2.2
    have mB := BombieriVinogradov.WeightedBombieriVinogradov.normalized_mixed_term (A := A) hx4 hV.le hQ qx hsav hcap
    have rB := BombieriVinogradov.WeightedBombieriVinogradov.normalized_root_term (A := A) hx4 hV.le hQ qx powQ hsav hgap
    rw [aB] at iB mB rB
    have split := BombieriVinogradov.RealAnalysis.sum_Icc_le_sum_Icc_add_sum_Ioc (P x) hP R Q
    rw [cutid] at split
    change ∑ d ∈ Icc 1 Q, P x d ≤ (S + 72 * V) * X / (Real.log X) ^ B
    refine (split.trans (add_le_add sBound tail)).trans ?_
    change V * Real.log (X * Q) ^ 3 * (2 * X / (R : ℝ)) ≤ _ at iB
    ring_nf at iB mB rB ⊢
    linarith only [iB, mB, rB]
  · have sub : Icc 1 Q ⊆ Icc 1 R := Icc_subset_Icc_right (by omega)
    refine (sum_le_sum_of_subset_of_nonneg sub (fun d _ _ => hP d)).trans (sBound.trans ?_)
    gcongr; linarith

lemma cutoff_log_cost {θ B : ℝ} (ht : θ < 1) (hb : 0 < B) :
    ∃ D > (0 : ℝ), ∀ x : ℕ, 2 < x → (⌊(x : ℝ) ^ θ⌋₊ : ℝ) * (Real.log x) ^ B ≤ D * x := by
  let e := (1 - θ) / B
  have he : 0 < e := div_pos (sub_pos.mpr ht) hb
  refine ⟨1 / e ^ B, by positivity, ?_⟩
  intro x hx
  have xp : (0 : ℝ) < x := by exact_mod_cast (by omega : 0 < x)
  have x1 : (1 : ℝ) ≤ x := by exact_mod_cast (by omega : 1 ≤ x)
  have lw := rpow_le_rpow (log_nonneg x1) (log_natCast_le_rpow_div x he) hb.le
  rw [div_rpow (by positivity) he.le, ← rpow_mul xp.le] at lw
  have powId : θ + e * B = 1 := by dsimp [e]; field_simp; ring
  calc
    _ ≤ (x : ℝ) ^ θ * (x ^ (e * B) / e ^ B) :=
      mul_le_mul (Nat.floor_le (rpow_nonneg xp.le θ)) lw (rpow_nonneg (log_nonneg x1) _) (rpow_nonneg xp.le _)
    _ = (x : ℝ) ^ (θ + e * B) / e ^ B := by rw [rpow_add xp]; ring
    _ = _ := by rw [powId, rpow_one]; ring

lemma weighted_bv (lift : H1) (small : H2) (large : H3) :
    ∀ θ : ℝ, θ < 1 / 2 → ∀ A : ℝ, 0 < A → ∃ C > (0 : ℝ),
      ∀ x : ℕ, 2 < x → ∃ M : ℕ → ℝ,
        (∀ q ∈ Icc 1 ⌊(x : ℝ) ^ θ⌋₊, ∀ a : (ZMod q)ˣ, ∀ t ≤ x,
          |∑ n ∈ Icc 1 t, ((if (n : ZMod q) = (a : ZMod q) then (1 : ℝ) else 0)
            - 1 / q.totient) * (Λ n : ℝ)| ≤ M q) ∧
        ∑ q ∈ Icc 1 ⌊(x : ℝ) ^ θ⌋₊, M q ≤ C * x / (Real.log x) ^ A := by
  intro θ ht A ha
  obtain ⟨C, hC, hm⟩ := primitive_conductor_mean small large θ ht (A + 2) (by linarith)
  obtain ⟨D, hD, hd⟩ := cutoff_log_cost (B := A + 2) (by linarith : θ < 1) (by linarith)
  have l2 : 0 < Real.log 2 := log_pos (by norm_num)
  refine ⟨4 * C + D / Real.log 2, by positivity, ?_⟩
  intro x hx
  let Q := ⌊(x : ℝ) ^ θ⌋₊
  obtain ⟨M, major, total⟩ := lift x Q hx
  refine ⟨M, major, total.trans ?_⟩
  have x3 : (3 : ℝ) ≤ x := by exact_mod_cast (by omega : 3 ≤ x)
  have xp : (0 : ℝ) < x := by linarith
  have x1 : (1 : ℝ) ≤ x := by linarith
  have L : 1 ≤ Real.log x := (le_log_iff_exp_le xp).mpr (Real.exp_one_lt_d9.le.trans (by linarith))
  have lpos : 0 < Real.log x := by linarith
  have qx : (Q : ℝ) ≤ x := (Nat.floor_le (rpow_nonneg xp.le θ)).trans (by
    simpa using (rpow_le_rpow_of_exponent_le x1 (by linarith : θ ≤ 1)))
  have lq : 0 ≤ Real.log Q ∧ Real.log Q ≤ Real.log x := by
    by_cases z : Q = 0
    · simp [z, lpos.le]
    have q1 : (1 : ℝ) ≤ Q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr z
    exact ⟨log_nonneg q1, log_le_log (by linarith) qx⟩
  have logs : (1 + Real.log Q) ^ 2 ≤ 4 * (Real.log x) ^ 2 := by
    have lo : 0 ≤ 2 * Real.log x - (1 + Real.log Q) := by linarith [lq.2]
    have hi : 0 ≤ 2 * Real.log x + (1 + Real.log Q) := by linarith [lq.1]
    nlinarith [mul_nonneg lo hi]
  have prod : (Real.log x) ^ (A + 2) = (Real.log x) ^ A * (Real.log x) ^ 2 := by rw [rpow_add lpos, rpow_two]
  have liftBound := mul_le_mul_of_nonneg_left (hm x hx) (sq_nonneg (1 + Real.log Q))
  refine (add_le_add liftBound (le_refl _)).trans ?_
  have lA := rpow_pos_of_pos lpos A
  have first : (1 + Real.log Q) ^ 2 * (C * x / (Real.log x) ^ (A + 2)) ≤ 4 * C * x / (Real.log x) ^ A := by
    calc
      _ ≤ 4 * (Real.log x) ^ 2 * (C * x / (Real.log x) ^ (A + 2)) := by gcongr
      _ = _ := by rw [prod]; field_simp
  have second : (Q : ℝ) * Real.log Q * Real.log x / Real.log 2 ≤ (D / Real.log 2) * x / (Real.log x) ^ A := by
    apply (le_div_iff₀ lA).mpr
    have est : (Q : ℝ) * (Real.log x) ^ A * (Real.log x) ^ 2 ≤ D * x := by
      simpa only [prod, mul_assoc] using hd x hx
    have hqmul := mul_le_mul_of_nonneg_left lq.2 (show 0 ≤ (Q : ℝ) * Real.log x * (Real.log x) ^ A by positivity)
    calc
      _ = ((Q : ℝ) * Real.log Q * Real.log x * (Real.log x) ^ A) / Real.log 2 := by ring
      _ ≤ (D * x) / Real.log 2 := div_le_div_of_nonneg_right (by nlinarith) l2.le
      _ = _ := by ring
  calc
    _ ≤ 4 * C * x / (Real.log x) ^ A + (D / Real.log 2) * x / (Real.log x) ^ A := add_le_add first second
    _ = _ := by ring

lemma power_saving {θ A : ℝ} (ht : θ < 1 / 2) (ha : 0 < A) :
    ∃ D > (0 : ℝ), ∀ x : ℕ, 2 < x →
      (⌊(x : ℝ) ^ θ⌋₊ : ℝ) * (Chebyshev.psi x - Chebyshev.theta x) ≤ D * x / (Real.log x) ^ A := by
  obtain ⟨c, hc⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  let K := max c 1
  have hk : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let e := (1 / 2 - θ) / A
  have he : 0 < e := div_pos (sub_pos.mpr ht) ha
  refine ⟨K / e ^ A, by positivity, ?_⟩
  intro x hx
  have xp : (0 : ℝ) < x := by exact_mod_cast (by omega : 0 < x)
  have xl : (1 : ℝ) < x := by exact_mod_cast (by omega : 1 < x)
  have lg := log_pos xl
  have lw := rpow_le_rpow lg.le (log_natCast_le_rpow_div x he) ha.le
  rw [div_rpow (by positivity) he.le, ← rpow_mul xp.le] at lw
  have expid : θ + 1 / 2 + e * A = 1 := by dsimp [e]; field_simp; ring
  apply (le_div_iff₀ (rpow_pos_of_pos lg A)).2
  calc
    _ ≤ ((x : ℝ) ^ θ * (K * sqrt x)) * (Real.log x) ^ A := by
      apply mul_le_mul_of_nonneg_right _ (rpow_nonneg lg.le A)
      refine (mul_le_mul_of_nonneg_left ((hc x).trans (mul_le_mul_of_nonneg_right
        (le_max_left c 1) (sqrt_nonneg _))) (Nat.cast_nonneg _)).trans ?_
      exact mul_le_mul_of_nonneg_right (Nat.floor_le (rpow_nonneg xp.le θ)) (mul_nonneg hk.le (sqrt_nonneg _))
    _ ≤ ((x : ℝ) ^ θ * (K * sqrt x)) * (x ^ (e * A) / e ^ A) := by gcongr
    _ = K / e ^ A * ((x : ℝ) ^ θ * x ^ (1 / 2 : ℝ) * x ^ (e * A)) := by rw [sqrt_eq_rpow]; ring
    _ = _ := by rw [← rpow_add xp, ← rpow_add xp, expid, rpow_one]

lemma prime_mod_discrepancy_le (n q : ℕ) (hq : 1 ≤ q) (a : ℕ) (ha : Nat.Coprime a q) :
    let u : (ZMod q)ˣ := ZMod.unitOfCoprime a ha
    |(∑ p ∈ (Iic n).filter (fun p => p.Prime ∧ p % q = a % q), Real.log p)
        - Chebyshev.theta (n : ℝ) / (q.totient : ℝ)| ≤
      |∑ m ∈ Icc 1 n, ((if (m : ZMod q) = (u : ZMod q) then (1 : ℝ) else 0)
          - 1 / (q.totient : ℝ)) * (Λ m : ℝ)| +
        2 * (Chebyshev.psi (n : ℝ) - Chebyshev.theta (n : ℝ)) := by
  intro u
  have hIoc : Ioc 0 n = Icc 1 n := by ext m; simp [Nat.lt_iff_add_one_le]
  have hpsi_eq : Chebyshev.psi (n : ℝ) = ∑ m ∈ Icc 1 n, (Λ m : ℝ) := by
    rw [Chebyshev.psi, Nat.floor_natCast, hIoc]
  have htheta_eq : Chebyshev.theta (n : ℝ) = ∑ p ∈ (Icc 1 n).filter Nat.Prime, Real.log p := by
    rw [Chebyshev.theta, Nat.floor_natCast, hIoc]
  have hdiff_eq : Chebyshev.psi (n : ℝ) - Chebyshev.theta (n : ℝ) =
      ∑ m ∈ (Icc 1 n).filter (fun m => ¬ m.Prime), (Λ m : ℝ) := by
    rw [hpsi_eq, htheta_eq]
    have hsplit := (sum_filter_add_sum_filter_not (Icc 1 n) Nat.Prime (fun m => (Λ m : ℝ))).symm
    have hp_eq : ∑ m ∈ (Icc 1 n).filter Nat.Prime, (Λ m : ℝ) =
        ∑ p ∈ (Icc 1 n).filter Nat.Prime, Real.log p := by
      refine sum_congr rfl fun p hp => ?_
      exact ArithmeticFunction.vonMangoldt_apply_prime (mem_filter.mp hp).2
    linarith
  have hdiff_nn : 0 ≤ Chebyshev.psi (n : ℝ) - Chebyshev.theta (n : ℝ) := by
    rw [hdiff_eq]
    exact sum_nonneg fun m _ => ArithmeticFunction.vonMangoldt_nonneg
  have hmod_iff : ∀ m : ℕ, ((m : ZMod q) = (u : ZMod q)) ↔ m % q = a % q := by
    intro m
    rw [ZMod.coe_unitOfCoprime a ha, ZMod.natCast_eq_natCast_iff']
  have hprime_set : (Iic n).filter (fun p => p.Prime ∧ p % q = a % q) =
      (Icc 1 n).filter (fun p => p.Prime ∧ p % q = a % q) := by
    ext p
    simp only [mem_filter, mem_Iic, mem_Icc]
    constructor
    · rintro ⟨hpn, hp, hmod⟩
      exact ⟨⟨hp.one_lt.le, hpn⟩, hp, hmod⟩
    · rintro ⟨⟨_, hpn⟩, hp, hmod⟩
      exact ⟨hpn, hp, hmod⟩
  have hres_split : ∑ m ∈ Icc 1 n, (if (m : ZMod q) = (u : ZMod q) then (1 : ℝ) else 0) * (Λ m : ℝ) =
      (∑ p ∈ (Iic n).filter (fun p => p.Prime ∧ p % q = a % q), Real.log p) +
        ∑ m ∈ (Icc 1 n).filter (fun m => ¬ m.Prime ∧ m % q = a % q), (Λ m : ℝ) := by
    have h1 : ∑ m ∈ Icc 1 n, (if (m : ZMod q) = (u : ZMod q) then (1 : ℝ) else 0) * (Λ m : ℝ) =
        ∑ m ∈ (Icc 1 n).filter (fun m => m % q = a % q), (Λ m : ℝ) := by
      rw [sum_filter]
      refine sum_congr rfl fun m _ => ?_
      by_cases hm : m % q = a % q
      · rw [if_pos ((hmod_iff m).mpr hm), if_pos hm, one_mul]
      · rw [if_neg (mt (hmod_iff m).mp hm), if_neg hm, zero_mul]
    rw [h1, hprime_set]
    have h2 := (sum_filter_add_sum_filter_not ((Icc 1 n).filter (fun m => m % q = a % q))
      Nat.Prime (fun m => (Λ m : ℝ))).symm
    rw [filter_filter, filter_filter] at h2
    have hcomm1 : (Icc 1 n).filter (fun m => m % q = a % q ∧ m.Prime) =
        (Icc 1 n).filter (fun m => m.Prime ∧ m % q = a % q) := by
      ext m; simp [and_comm]
    have hcomm2 : (Icc 1 n).filter (fun m => m % q = a % q ∧ ¬ m.Prime) =
        (Icc 1 n).filter (fun m => ¬ m.Prime ∧ m % q = a % q) := by
      ext m; simp [and_comm]
    rw [hcomm1, hcomm2] at h2
    rw [h2]
    congr 1
    refine sum_congr rfl fun p hp => ?_
    exact ArithmeticFunction.vonMangoldt_apply_prime (mem_filter.mp hp).2.1
  let R_comp := ∑ m ∈ (Icc 1 n).filter (fun m => ¬ m.Prime ∧ m % q = a % q), (Λ m : ℝ)
  have hR_nn : 0 ≤ R_comp := sum_nonneg fun m _ => ArithmeticFunction.vonMangoldt_nonneg
  have hR_le : R_comp ≤ Chebyshev.psi (n : ℝ) - Chebyshev.theta (n : ℝ) := by
    rw [hdiff_eq]
    apply sum_le_sum_of_subset_of_nonneg
    · intro m hm
      simp only [mem_filter] at hm ⊢
      exact ⟨hm.1, hm.2.1⟩
    · intro m _ _
      exact ArithmeticFunction.vonMangoldt_nonneg
  have htot_ge : (1 : ℝ) ≤ q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  have hdiv_le : (Chebyshev.psi (n : ℝ) - Chebyshev.theta (n : ℝ)) / (q.totient : ℝ) ≤
      Chebyshev.psi (n : ℝ) - Chebyshev.theta (n : ℝ) :=
    div_le_self hdiff_nn htot_ge
  have hdiv_nn : 0 ≤ (Chebyshev.psi (n : ℝ) - Chebyshev.theta (n : ℝ)) / (q.totient : ℝ) :=
    div_nonneg hdiff_nn (by positivity)
  let S_Λ := ∑ m ∈ Icc 1 n, ((if (m : ZMod q) = (u : ZMod q) then (1 : ℝ) else 0)
        - 1 / (q.totient : ℝ)) * (Λ m : ℝ)
  let Δ_p := (∑ p ∈ (Iic n).filter (fun p => p.Prime ∧ p % q = a % q), Real.log p)
        - Chebyshev.theta (n : ℝ) / (q.totient : ℝ)
  let E_rem := R_comp - (Chebyshev.psi (n : ℝ) - Chebyshev.theta (n : ℝ)) / (q.totient : ℝ)
  have hΔ_eq : Δ_p = S_Λ - E_rem := by
    dsimp [S_Λ, Δ_p, E_rem]
    have hsub : ∑ m ∈ Icc 1 n, ((if (m : ZMod q) = (u : ZMod q) then (1 : ℝ) else 0)
          - 1 / (q.totient : ℝ)) * (Λ m : ℝ) =
        (∑ m ∈ Icc 1 n, (if (m : ZMod q) = (u : ZMod q) then (1 : ℝ) else 0) * (Λ m : ℝ)) -
          (1 / (q.totient : ℝ)) * ∑ m ∈ Icc 1 n, (Λ m : ℝ) := by
      simp_rw [sub_mul, sum_sub_distrib, ← mul_sum]
    rw [hsub, hres_split, ← hpsi_eq]
    ring
  have habs_err : |E_rem| ≤ 2 * (Chebyshev.psi (n : ℝ) - Chebyshev.theta (n : ℝ)) := by
    dsimp [E_rem]
    rw [abs_le]
    constructor <;> linarith
  change |Δ_p| ≤ |S_Λ| + 2 * (Chebyshev.psi (n : ℝ) - Chebyshev.theta (n : ℝ))
  rw [hΔ_eq]
  exact (abs_sub S_Λ E_rem).trans (add_le_add le_rfl habs_err)

theorem main : H1 → H2 → H3 → OMA.R_Erdos5_erdos_5_variants_goldston_pintz_yildirim_R2.H1 := by
  intro lift small large
  refine ⟨1 / 4, by norm_num, ?_⟩
  intro C
  let A : ℝ := |C| + 2
  have hA : 0 < A := by dsimp [A]; positivity
  obtain ⟨C₁, hC₁, hBV⟩ := weighted_bv lift small large (1 / 3) (by norm_num) A hA
  obtain ⟨D₁, hD₁, hpsi⟩ := power_saving (θ := 1 / 3) (by norm_num) hA
  let K : ℝ := (C₁ + 2 * D₁) * (2 : ℝ) ^ |C|
  have hK : 0 < K := by dsimp [K]; positivity
  let x₀ : ℝ := max 64 (Real.exp (K + 2) + 1)
  refine ⟨x₀, ?_⟩
  intro x hx a ha
  have hx64 : (64 : ℝ) ≤ x := (le_max_left _ _).trans hx
  have hx_exp : Real.exp (K + 2) + 1 ≤ x := (le_max_right _ _).trans hx
  let n : ℕ := ⌊x⌋₊
  have hn_le_x : (n : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hx_lt_n1 : x < (n : ℝ) + 1 := Nat.lt_floor_add_one x
  have hn64 : 64 ≤ n := Nat.le_floor (by exact_mod_cast hx64)
  have hn_gt2 : 2 < n := by omega
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hx_pos : 0 < x := by linarith
  have hx_le_2n : x ≤ 2 * (n : ℝ) := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    linarith
  have hfloor_sub : ⌊x ^ (1 / 4 : ℝ)⌋₊ ≤ ⌊(n : ℝ) ^ (1 / 3 : ℝ)⌋₊ := by
    apply Nat.floor_mono
    have hpow12 : (2 * (n : ℝ)) ^ 3 ≤ (n : ℝ) ^ 4 := by
      have hnR : (64 : ℝ) ≤ n := by exact_mod_cast hn64
      have hsub : 0 ≤ (n : ℝ) ^ 3 * ((n : ℝ) - 8) := mul_nonneg (by positivity) (by linarith)
      have hid : (n : ℝ) ^ 4 - (2 * (n : ℝ)) ^ 3 = (n : ℝ) ^ 3 * ((n : ℝ) - 8) := by ring
      linarith
    have hr12 := Real.rpow_le_rpow (by positivity) hpow12 (by norm_num : (0 : ℝ) ≤ 1 / 12)
    rw [← Real.rpow_natCast (2 * (n : ℝ)) 3, ← Real.rpow_natCast (n : ℝ) 4,
      ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity)] at hr12
    norm_num at hr12
    exact (Real.rpow_le_rpow hx_pos.le hx_le_2n (by norm_num)).trans hr12
  obtain ⟨M, hM_maj, hM_sum⟩ := hBV n hn_gt2
  have hM_nn : ∀ q ∈ Icc 1 ⌊(n : ℝ) ^ (1 / 3 : ℝ)⌋₊, 0 ≤ M q := by
    intro q hq
    have hq1 : 1 ≤ q := (mem_Icc.mp hq).1
    let u0 : (ZMod q)ˣ := 1
    have h0 := hM_maj q hq u0 0 (Nat.zero_le n)
    exact (abs_nonneg _).trans h0
  have htheta_floor : Chebyshev.theta x = Chebyshev.theta (n : ℝ) := by
    rw [Chebyshev.theta, Chebyshev.theta, Nat.floor_natCast]
  have hsum_le_n : ∑ q ∈ Icc 1 ⌊x ^ (1 / 4 : ℝ)⌋₊,
      |(∑ p ∈ (Iic n).filter (fun p => p.Prime ∧ p % q = a q % q), Real.log p)
        - Chebyshev.theta x / (q.totient : ℝ)| ≤
      (C₁ + 2 * D₁) * (n : ℝ) / (Real.log (n : ℝ)) ^ A := by
    rw [htheta_floor]
    have hterm : ∀ q ∈ Icc 1 ⌊x ^ (1 / 4 : ℝ)⌋₊,
        |(∑ p ∈ (Iic n).filter (fun p => p.Prime ∧ p % q = a q % q), Real.log p)
          - Chebyshev.theta (n : ℝ) / (q.totient : ℝ)| ≤
        M q + 2 * (Chebyshev.psi (n : ℝ) - Chebyshev.theta (n : ℝ)) := by
      intro q hq
      have hq1 : 1 ≤ q := (mem_Icc.mp hq).1
      have hq_big : q ∈ Icc 1 ⌊(n : ℝ) ^ (1 / 3 : ℝ)⌋₊ :=
        mem_Icc.mpr ⟨hq1, (mem_Icc.mp hq).2.trans hfloor_sub⟩
      have hdisc := prime_mod_discrepancy_le n q hq1 (a q) (ha q)
      have hmaj := hM_maj q hq_big (ZMod.unitOfCoprime (a q) (ha q)) n (le_refl n)
      linarith
    have hpsi_nn : 0 ≤ Chebyshev.psi (n : ℝ) - Chebyshev.theta (n : ℝ) :=
      sub_nonneg.mpr (Chebyshev.theta_le_psi (n : ℝ))
    calc ∑ q ∈ Icc 1 ⌊x ^ (1 / 4 : ℝ)⌋₊,
          |(∑ p ∈ (Iic n).filter (fun p => p.Prime ∧ p % q = a q % q), Real.log p)
            - Chebyshev.theta (n : ℝ) / (q.totient : ℝ)|
        ≤ ∑ q ∈ Icc 1 ⌊x ^ (1 / 4 : ℝ)⌋₊,
            (M q + 2 * (Chebyshev.psi (n : ℝ) - Chebyshev.theta (n : ℝ))) := sum_le_sum hterm
      _ ≤ ∑ q ∈ Icc 1 ⌊(n : ℝ) ^ (1 / 3 : ℝ)⌋₊,
            (M q + 2 * (Chebyshev.psi (n : ℝ) - Chebyshev.theta (n : ℝ))) := by
          apply sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right hfloor_sub)
          intro q hq _
          exact add_nonneg (hM_nn q hq) (by positivity)
      _ = (∑ q ∈ Icc 1 ⌊(n : ℝ) ^ (1 / 3 : ℝ)⌋₊, M q) +
            2 * ((⌊(n : ℝ) ^ (1 / 3 : ℝ)⌋₊ : ℝ) * (Chebyshev.psi (n : ℝ) - Chebyshev.theta (n : ℝ))) := by
          rw [sum_add_distrib, sum_const, nsmul_eq_mul, Nat.card_Icc]
          simp [mul_left_comm]
      _ ≤ C₁ * (n : ℝ) / (Real.log (n : ℝ)) ^ A +
            2 * (D₁ * (n : ℝ) / (Real.log (n : ℝ)) ^ A) := add_le_add hM_sum (by linarith [hpsi n hn_gt2])
      _ = (C₁ + 2 * D₁) * (n : ℝ) / (Real.log (n : ℝ)) ^ A := by ring
  have hn_ge_exp : Real.exp (K + 2) ≤ (n : ℝ) := by linarith
  have hlogn_ge : K + 2 ≤ Real.log (n : ℝ) := (Real.le_log_iff_exp_le hn_pos).mpr hn_ge_exp
  have hlogn_ge1 : 1 ≤ Real.log (n : ℝ) := by linarith
  have hlogn_pos : 0 < Real.log (n : ℝ) := by linarith
  have hlogx_ge_logn : Real.log (n : ℝ) ≤ Real.log x := Real.log_le_log hn_pos hn_le_x
  have hlogx_pos : 0 < Real.log x := lt_of_lt_of_le hlogn_pos hlogx_ge_logn
  have hlogx_le_2logn : Real.log x ≤ 2 * Real.log (n : ℝ) := by
    have h1 : Real.log x ≤ Real.log (2 * (n : ℝ)) := Real.log_le_log hx_pos hx_le_2n
    rw [Real.log_mul (by norm_num) hn_pos.ne'] at h1
    linarith [Real.log_two_lt_d9]
  have hlogC_bound : (Real.log x) ^ C ≤ (2 : ℝ) ^ |C| * (Real.log (n : ℝ)) ^ C := by
    by_cases hC0 : 0 ≤ C
    · rw [abs_of_nonneg hC0, ← Real.mul_rpow (by norm_num) hlogn_pos.le]
      exact Real.rpow_le_rpow hlogx_pos.le hlogx_le_2logn hC0
    · have hC0' : C < 0 := lt_of_not_ge hC0
      have h1 : (Real.log x) ^ C ≤ (Real.log (n : ℝ)) ^ C :=
        Real.rpow_le_rpow_of_nonpos hlogn_pos hlogx_ge_logn hC0'.le
      have h2pow : (1 : ℝ) ≤ (2 : ℝ) ^ |C| := Real.one_le_rpow (by norm_num) (abs_nonneg C)
      calc (Real.log x) ^ C ≤ 1 * (Real.log (n : ℝ)) ^ C := by linarith
        _ ≤ (2 : ℝ) ^ |C| * (Real.log (n : ℝ)) ^ C :=
            mul_le_mul_of_nonneg_right h2pow (Real.rpow_nonneg hlogn_pos.le C)
  have hlogxC_pos : 0 < (Real.log x) ^ C := Real.rpow_pos_of_pos hlogx_pos C
  have hlognA_pos : 0 < (Real.log (n : ℝ)) ^ A := Real.rpow_pos_of_pos hlogn_pos A
  refine hsum_le_n.trans ?_
  rw [le_div_iff₀ hlogxC_pos, div_mul_eq_mul_div, div_le_iff₀ hlognA_pos]
  have hexp_le : C + 1 ≤ A := by
    dsimp [A]
    linarith [le_abs_self C]
  have hpow_le : (Real.log (n : ℝ)) ^ C * Real.log (n : ℝ) ≤ (Real.log (n : ℝ)) ^ A := by
    calc (Real.log (n : ℝ)) ^ C * Real.log (n : ℝ)
        = (Real.log (n : ℝ)) ^ (C + 1) := by rw [Real.rpow_add_one hlogn_pos.ne']
      _ ≤ (Real.log (n : ℝ)) ^ A := Real.rpow_le_rpow_of_exponent_le hlogn_ge1 hexp_le
  calc (C₁ + 2 * D₁) * (n : ℝ) * (Real.log x) ^ C
      ≤ (C₁ + 2 * D₁) * (n : ℝ) * ((2 : ℝ) ^ |C| * (Real.log (n : ℝ)) ^ C) :=
        mul_le_mul_of_nonneg_left hlogC_bound (by positivity)
    _ = (n : ℝ) * K * (Real.log (n : ℝ)) ^ C := by dsimp [K]; ring
    _ ≤ (n : ℝ) * Real.log (n : ℝ) * (Real.log (n : ℝ)) ^ C := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hlogn_pos.le C)
        exact mul_le_mul_of_nonneg_left (by linarith) hn_pos.le
    _ = (n : ℝ) * ((Real.log (n : ℝ)) ^ C * Real.log (n : ℝ)) := by ring
    _ ≤ (n : ℝ) * (Real.log (n : ℝ)) ^ A := mul_le_mul_of_nonneg_left hpow_le hn_pos.le
    _ ≤ x * (Real.log (n : ℝ)) ^ A := mul_le_mul_of_nonneg_right hn_le_x hlognA_pos.le

end OMA.R_Erdos5_erdos_5_variants_goldston_pintz_yildirim_R2_H1_R1

namespace OMA.R_Erdos5_erdos_5_variants_merikoski_R1_H1_R1

open Finset Real Filter ArithmeticFunction
open scoped Classical

def H1 : Prop :=
let P (x d : ℕ) := (∑ χ ∈ ((Finset.univ.filter
    (fun χ : DirichletCharacter ℂ d => χ.IsPrimitive)).erase 1),
      (Finset.range (x + 1)).sup' (by simp) (fun y => ‖∑ n ∈ Icc 1 y,
        (Λ n : ℂ) * χ (n : ZMod d)‖)) / (d.totient : ℝ)
  ∀ x Q : ℕ, 2 < x → ∃ M : ℕ → ℝ,
    (∀ q ∈ Icc 1 Q, ∀ a : (ZMod q)ˣ, ∀ t ≤ x,
      |∑ n ∈ Icc 1 t, ((if (n : ZMod q) = (a : ZMod q) then (1 : ℝ) else 0)
        - 1 / q.totient) * (Λ n : ℝ)| ≤ M q) ∧
    ∑ q ∈ Icc 1 Q, M q ≤ (1 + Real.log Q) ^ 2 * (∑ d ∈ Icc 1 Q, P x d) +
      Q * Real.log Q * Real.log x / Real.log 2

/-- Maximal Siegel-Walfisz estimate for individual nonprincipal primitive characters. -/

def H2 : Prop :=
∀ A B : ℝ, 0 < A → 0 < B → ∃ C > (0 : ℝ), ∀ᶠ x : ℕ in atTop,
    ∀ d : ℕ, 1 ≤ d → (d : ℝ) ≤ (Real.log x) ^ B →
    ∀ χ : DirichletCharacter ℂ d, χ.IsPrimitive → χ ≠ 1 → ∀ y ≤ x,
      ‖∑ n ∈ Icc 1 y, (Λ n : ℂ) * χ (n : ZMod d)‖ ≤ C * x / (Real.log x) ^ A

/-- Vaughan's cumulative mean-value estimate over primitive conductors. -/

def H3 : Prop :=
let P (x d : ℕ) := (∑ χ ∈ ((Finset.univ.filter
    (fun χ : DirichletCharacter ℂ d => χ.IsPrimitive)).erase 1),
      (Finset.range (x + 1)).sup' (by simp) (fun y => ‖∑ n ∈ Icc 1 y,
        (Λ n : ℂ) * χ (n : ZMod d)‖)) / (d.totient : ℝ)
  ∃ C > (0 : ℝ), ∀ x k : ℕ, 2 ≤ x → 1 ≤ k →
    ∑ d ∈ Icc 1 k, (d : ℝ) * P x d ≤ (C * Real.log ((x : ℝ) * k) ^ 3) *
      (x + (x : ℝ) ^ (5 / 6 : ℝ) * k + (x : ℝ) ^ (1 / 2 : ℝ) * (k : ℝ) ^ 2)

def H4 : Prop :=
∀ θ : ℝ, 0 < θ → (∀ C : ℝ, ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → ∀ a : ℕ → ℕ, (∀ q, Nat.Coprime (a q) q) →
    ∑ q ∈ Finset.Icc 1 ⌊x ^ θ⌋₊,
      |(∑ p ∈ (Finset.Iic ⌊x⌋₊).filter (fun p => p.Prime ∧ p % q = a q % q), Real.log p)
        - Chebyshev.theta x / (q.totient : ℝ)| ≤ x / (Real.log x) ^ C) →
    ∃ k : ℕ, ∀ H : Finset ℕ, k ≤ H.card →
      (∀ p : ℕ, p.Prime → ∃ x : ℕ, ∀ a ∈ H, ¬ p ∣ x + a) →
      ∀ N : ℕ, ∃ x : ℕ, N < x ∧ 2 ≤ (H.filter (fun a => (x + a).Prime)).card

/-- For every k, there exists an admissible k-tuple of natural numbers.
Specifically, H = {k! * i | i < k} has cardinality k and avoids at least one
residue class modulo every prime p (take x = 1 for p <= k, and by pigeonhole
there exists x < p avoiding the <= k residues -k! * i mod p for p > k). -/

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos5_erdos_5_variants_merikoski_R1.H1 := by
  intro h1 h2 h3 h4
  have h1' : OMA.R_Erdos5_erdos_5_variants_goldston_pintz_yildirim_R2_H1_R1.H1 := by
    change H1
    exact h1
  have h2' : OMA.R_Erdos5_erdos_5_variants_goldston_pintz_yildirim_R2_H1_R1.H2 := by
    change H2
    exact h2
  have h3' : OMA.R_Erdos5_erdos_5_variants_goldston_pintz_yildirim_R2_H1_R1.H3 := by
    change H3
    exact h3
  have h4' : OMA.R_Erdos5_erdos_5_variants_goldston_pintz_yildirim_R2.H2 := by
    change H4
    exact h4
  have hBV : OMA.R_Erdos5_erdos_5_variants_goldston_pintz_yildirim_R2.H1 :=
    OMA.R_Erdos5_erdos_5_variants_goldston_pintz_yildirim_R2_H1_R1.main h1' h2' h3'
  exact OMA.R_Erdos5_erdos_5_variants_goldston_pintz_yildirim_R2.main hBV h4' 

end OMA.R_Erdos5_erdos_5_variants_merikoski_R1_H1_R1
