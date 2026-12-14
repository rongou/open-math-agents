import OMAStatements.S_oeis_a234520

-- This proof was authored by AI (GPT-6.2 Astra in Codex).

namespace BetaResearch
open Polynomial IntermediateField

noncomputable abbrev K := ↥(algebraicClosure ℚ ℝ)

instance : Algebra.IsIntegral ℚ K := Algebra.isAlgebraic_iff_isIntegral.mp
  ((le_algebraicClosure_iff ℚ ℝ _).mp le_rfl)

def Radical (x : K) : Prop := ∃ N : ℕ, 0 < N ∧ ∃ a : ℚ, x ^ N = (a : K)

noncomputable abbrev tr := Algebra.normalizedTrace ℚ K

lemma trace_rat (a : ℚ) : tr (a : K) = a := by
  change Algebra.normalizedTrace ℚ K (algebraMap ℚ K a) = a
  exact (Algebra.normalizedTrace_algebraMap_apply ℚ ℚ K a).trans (Algebra.normalizedTrace_self_apply a)

lemma trace_cases {x : K} (hx : 0 < x) (hr : Radical x) :
    tr x = 0 ∨ (tr x : K) = x := by
  classical
  obtain ⟨N, hN, a, ha⟩ := hr
  let E := ℚ⟮x⟯
  let y : E := AdjoinSimple.gen ℚ x
  let d := (minpoly ℚ x).natDegree
  have hi : IsIntegral ℚ x := Algebra.IsIntegral.isIntegral x
  have hd : 0 < d := minpoly.natDegree_pos hi
  have hy : y ^ N = algebraMap ℚ E a := Subtype.ext ha
  have he := congrArg (Algebra.norm ℚ) hy
  rw [map_pow, Algebra.norm_algebraMap, adjoin.finrank hi] at he
  let b := |Algebra.norm ℚ y|
  have habs : b ^ N = |a| ^ d := by
    simpa [b, abs_pow] using congrArg abs he
  have ha0 : 0 ≤ a := by exact_mod_cast (ha ▸ (pow_nonneg hx.le N))
  rw [abs_of_nonneg ha0] at habs
  have hpow : x ^ d = (b : K) := by
    apply pow_left_inj₀ (pow_nonneg hx.le d) (by exact_mod_cast abs_nonneg (Algebra.norm ℚ y)) hN.ne' |>.mp
    rw [← pow_mul, Nat.mul_comm, pow_mul, ha]
    exact_mod_cast habs.symm
  have hpoly : minpoly ℚ x = X ^ d - C b :=
    (eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hi) (monic_X_pow_sub_C _ hd.ne')
      (minpoly.dvd ℚ x (by simp [hpow])) (by simp [d])).symm
  by_cases h1 : d = 1
  · right
    have heq : x = (b : K) := by simpa [h1] using hpow
    rw [heq, trace_rat]
  · left
    rw [Algebra.normalizedTrace_minpoly, hpoly]
    have hz : (X ^ d - C b : ℚ[X]).nextCoeff = 0 := by
      rw [Polynomial.nextCoeff_of_natDegree_pos (by simpa using hd)]
      simp [coeff_X_pow, coeff_C, show d - 1 ≠ 0 by omega,
        show d - 1 ≠ d by omega]
    simp [hz]


lemma div_radical {x y : K} (hx : Radical x) (hy : Radical y) : Radical (x / y) := by
  obtain ⟨N, hN, a, ha⟩ := hx
  obtain ⟨M, hM, b, hb⟩ := hy
  refine ⟨N*M, Nat.mul_pos hN hM, a^M / b^N, ?_⟩
  rw [div_pow, pow_mul, ha, Nat.mul_comm, pow_mul, hb]
  norm_cast

lemma trace_bounds {x : K} (hx : 0 < x) (hr : Radical x) :
    0 ≤ (tr x : K) ∧ (tr x : K) ≤ x := by
  rcases trace_cases hx hr with h | h
  · simp [h, hx.le]
  · simp [h, hx.le]

lemma match_le {A B C D : K} (ha : 0 < A) (hb : 0 < B) (hc : 0 < C) (hd : 0 < D)
    (ra : Radical A) (rb : Radical B) (rc : Radical C) (rd : Radical D)
    (irr : ∀ q : ℚ, A / B ≠ (q : K)) (eqn : A - B = C - D) : B ≤ D := by
  have hzero := (trace_cases (div_pos ha hb) (div_radical ra rb)).resolve_right
    (fun h => irr _ h.symm)
  have h := congrArg tr (show A / B - 1 = C / B - D / B by
    rw [← sub_div, ← eqn, sub_div, div_self hb.ne'])
  have hone : tr 1 = 1 := by simpa only [Rat.cast_one] using trace_rat 1
  simp only [map_sub, hone, hzero] at h
  have heq : (0 : K) - 1 = (tr (C / B) : K) - (tr (D / B) : K) := by exact_mod_cast h
  have hlow := (trace_bounds (div_pos hc hb) (div_radical rc rb)).1
  have hhigh := (trace_bounds (div_pos hd hb) (div_radical rd rb)).2
  have hdiv : 1 ≤ D / B := by linarith
  simpa using (le_div_iff₀ hb).mp hdiv

noncomputable def root (s n : ℕ) (hn : n ≠ 0) : K :=
  ⟨(s : ℝ) ^ ((n : ℝ)⁻¹), mem_algebraicClosure_iff'.mpr
    ⟨X ^ n - C (s : ℚ), monic_X_pow_sub_C _ hn, by
      simp [Real.rpow_inv_natCast_pow (Nat.cast_nonneg s) hn]⟩⟩

lemma root_pow (s n : ℕ) (hn : n ≠ 0) : (root s n hn)^n = (s : K) :=
  Subtype.ext (Real.rpow_inv_natCast_pow (Nat.cast_nonneg s) hn)

lemma root_radical (s n : ℕ) (hn : n ≠ 0) : Radical (root s n hn) := by
  exact ⟨n, Nat.pos_of_ne_zero hn, s, by simpa using root_pow s n hn⟩

lemma root_pos {s n : ℕ} (hs : 0 < s) (hn : n ≠ 0) : 0 < root s n hn :=
  Real.rpow_pos_of_pos (Nat.cast_pos.mpr hs) _

lemma no_ratio {s t n : ℕ} (ht : 0 < t) (hst : t < s) (hn : n ≠ 0) (hs : s < 2^n) :
    ∀ q : ℚ, root s n hn / root t n hn ≠ (q : K) := by
  intro q h
  have hq : (q : K)^n = (s : K) / t := by rw [← h, div_pow, root_pow, root_pow]
  have hrat : q^n = (s : ℚ) / t := by
    apply (Rat.cast_injective (α := K))
    simpa using hq
  have hgt : 1 < q := by
    have hqpos : 0 < q := by exact_mod_cast (h ▸ div_pos (root_pos (lt_trans ht hst) hn) (root_pos ht hn))
    by_contra! hle
    have hle' := pow_le_one₀ hqpos.le hle (n := n)
    rw [hrat] at hle'
    have := (div_le_iff₀ (show 0 < (t : ℚ) by positivity)).mp hle'
    exact (not_le_of_gt (show (t : ℚ) < s by exact_mod_cast hst)) (by simpa using this)
  have hnumer := (Rat.lt_iff 1 q).mp hgt
  simp at hnumer
  have hden := q.den_pos
  have htwo : 2 ≤ q.num.natAbs := by omega
  have hdvd := Rat.num_dvd (s : ℤ) (b := t) (by exact_mod_cast ht.ne')
  rw [Rat.divInt_eq_div] at hdvd
  push_cast at hdvd
  rw [← hrat, Rat.num_pow] at hdvd
  have hdvd' := Int.natAbs_dvd_natAbs.mpr hdvd
  simp at hdvd'
  exact (not_le_of_gt hs) ((Nat.pow_le_pow_left htwo n).trans (Nat.le_of_dvd (ht.trans hst) hdvd'))

lemma sigma_bounds (n : ℕ) (hn : 1 < n) (hc : ¬ n.Prime) :
    n + 1 < ArithmeticFunction.sigma 1 n ∧ ArithmeticFunction.sigma 1 n < 2^n := by
  rw [ArithmeticFunction.sigma_one_apply]
  constructor
  · rw [Nat.sum_divisors_eq_sum_properDivisors_add_self]
    have h := Finset.single_le_sum (f := id) (fun i _ => Nat.zero_le i)
      (Nat.one_mem_properDivisors_iff_one_lt.mpr hn)
    have he := mt Nat.sum_properDivisors_eq_one_iff_prime.mp hc
    simp only [id_eq] at h
    omega
  · have h4 : 4 ≤ n := by
      by_contra! h
      interval_cases n <;> norm_num at *
    have bound (j : ℕ) (hj : 4 ≤ j) : ∑ i ∈ Finset.range (j+1), i < 2^j := by
      induction j, hj using Nat.le_induction with
      | base => decide
      | succ k hk ih =>
        rw [Finset.sum_range_succ, pow_succ]
        have := Nat.lt_two_pow_self (n := k)
        omega
    apply lt_of_le_of_lt _ (bound n h4)
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro d hd
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_divisors hd)))
    · intros; omega

lemma base_anti {n m : ℕ} (hn : 0 < n) (hlt : n < m) :
    root (m+1) m (by omega) < root (n+1) n (by omega) := by
  change (((m+1 : ℕ) : ℝ) ^ ((m : ℝ)⁻¹)) < (((n+1 : ℕ) : ℝ) ^ ((n : ℝ)⁻¹))
  push_cast
  apply (Real.log_lt_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_rpow (by positivity), Real.log_rpow (by positivity)]
  have hs := strictConcaveOn_log_Ioi.secant_strict_mono (a := (1 : ℝ)) (x := n+1) (y := m+1)
    (by norm_num) (Set.mem_Ioi.mpr (by positivity))
    (Set.mem_Ioi.mpr (by positivity)) (by have : 0 < (n : ℝ) := Nat.cast_pos.mpr hn; linarith)
    (by have : 0 < (m : ℝ) := Nat.cast_pos.mpr (by omega); linarith)
    (by exact_mod_cast Nat.succ_lt_succ hlt)
  simpa [div_eq_inv_mul] using hs

end BetaResearch

open BetaResearch

theorem OMA.solution : type_of% @OMA.S_oeis_a234520.main := by
  intro n hn m hm he
  obtain ⟨hn, hnc⟩ := hn
  obtain ⟨hm, hmc⟩ := hm
  have npos : 0 < n := by omega
  have mpos : 0 < m := by omega
  let S := ArithmeticFunction.sigma 1
  obtain ⟨ns, np⟩ := sigma_bounds n hn hnc
  obtain ⟨ms, mp⟩ := sigma_bounds m hm hmc
  let A := root (S n) n npos.ne'
  let B := root (n+1) n npos.ne'
  let C := root (S m) m mpos.ne'
  let D := root (m+1) m mpos.ne'
  have ha : 0 < A := root_pos (by dsimp [S]; omega) _
  have hb : 0 < B := root_pos (by omega) _
  have hc : 0 < C := root_pos (by dsimp [S]; omega) _
  have hd : 0 < D := root_pos (by omega) _
  have heq : A - B = C - D := by
    apply Subtype.ext
    simpa [A,B,C,D,root,S,OMA.S_oeis_a234520.beta,one_div] using he
  have h₁ := match_le ha hb hc hd (root_radical ..) (root_radical ..)
    (root_radical ..) (root_radical ..) (no_ratio (Nat.succ_pos n) ns npos.ne' np) heq
  have h₂ := match_le hc hd ha hb (root_radical ..) (root_radical ..)
    (root_radical ..) (root_radical ..) (no_ratio (Nat.succ_pos m) ms mpos.ne' mp) heq.symm
  rcases lt_trichotomy n m with h | h | h
  · exact False.elim ((not_lt_of_ge h₁) (base_anti npos h))
  · exact h
  · exact False.elim ((not_lt_of_ge h₂) (base_anti mpos h))
