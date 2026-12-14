import OMAStatements.S_mo_277455
import Mathlib
open Finset Real

namespace OMA.P_mo_277455
open OMA.S_mo_277455 ArithmeticFunction

theorem H_eq (f : ArithmeticFunction ℝ) (n : ℕ) (hf : ∀ d ∈ n.divisors, 0 < f d)
    (hF : 0 < F f n) :
    H f n = log (F f n) - (∑ d ∈ n.divisors, f d * log (f d)) / F f n := by
  unfold H
  have e : ∀ d ∈ n.divisors, (f d / F f n) * log (f d / F f n) =
      (f d * log (f d)) / F f n - log (F f n) * (f d / F f n) := by
    intro d hd
    rw [log_div (hf d hd).ne' hF.ne']
    field_simp
  rw [sum_congr rfl e, sum_sub_distrib, ← sum_div, ← mul_sum,
    ← sum_div]
  have : (∑ d ∈ n.divisors, f d) / F f n = 1 := by
    rw [div_eq_one_iff_eq hF.ne']; rfl
  rw [this]; ring

/-- sums over divisors of 2^a * m (m odd) of a function of the 2-adic valuation -/
theorem sum_v2 (κ : ℕ → ℝ) (a m : ℕ) (hm : Odd m) :
    ∑ d ∈ (2 ^ a * m).divisors, κ (d.factorization 2) =
      (m.divisors.card : ℝ) * ∑ i ∈ range (a + 1), κ i := by
  have hcop : (2 ^ a).Coprime m := Nat.Coprime.pow_left _ ((Nat.coprime_two_left).mpr hm)
  rw [Nat.Coprime.divisors_mul hcop, sum_map]
  refine (sum_attach ((2 ^ a).divisors ×ˢ m.divisors)
    (fun p : ℕ × ℕ => κ ((p.1 * p.2).factorization 2))).trans ?_
  rw [sum_product, Nat.divisors_prime_pow Nat.prime_two, sum_map, mul_sum]
  apply sum_congr rfl
  intro i _
  have h2 : ∀ y ∈ m.divisors, κ (((2 ^ i) * y).factorization 2) = κ i := by
    intro y hy
    have hy0 : y ≠ 0 := Nat.ne_of_gt (Nat.pos_of_mem_divisors hy)
    have hy2 : ¬ 2 ∣ y := by
      intro h
      have := (Nat.dvd_of_mem_divisors hy)
      exact (Nat.not_even_iff_odd.mpr hm) (even_iff_two_dvd.mpr (dvd_trans h this))
    rw [Nat.factorization_mul (by positivity) hy0, Finsupp.add_apply, Nat.factorization_pow,
      Finsupp.smul_apply, Nat.Prime.factorization_self Nat.prime_two,
      Nat.factorization_eq_zero_of_not_dvd hy2]
    simp
  simp only [Function.Embedding.coeFn_mk]
  rw [sum_congr rfl h2, sum_const, nsmul_eq_mul]

/-- arithmetic function from a function of the 2-adic valuation -/
noncomputable def mk (φ : ℕ → ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n => if n = 0 then 0 else φ (n.factorization 2), by simp⟩

theorem mk_apply (φ : ℕ → ℝ) {n : ℕ} (hn : n ≠ 0) : mk φ n = φ (n.factorization 2) := by
  simp [mk, hn]

theorem mk_mult (φ : ℕ → ℝ) (h0 : φ 0 = 1) : (mk φ).IsMultiplicative := by
  refine ⟨by rw [mk_apply φ one_ne_zero]; simpa using h0, ?_⟩
  intro m n hmn
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [mk]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [mk]
  rw [mk_apply φ (by positivity), mk_apply φ hm.ne', mk_apply φ hn.ne',
    Nat.factorization_mul hm.ne' hn.ne', Finsupp.add_apply]
  by_cases h2 : 2 ∣ m
  · have : ¬ 2 ∣ n := fun h => by
      have := Nat.dvd_gcd h2 h
      rw [Nat.Coprime.gcd_eq_one hmn] at this
      omega
    rw [Nat.factorization_eq_zero_of_not_dvd this, h0]; simp
  · rw [Nat.factorization_eq_zero_of_not_dvd h2, h0]; simp

noncomputable def φf (b : ℝ) (i : ℕ) : ℝ := if i = 1 then 2 else if i = 3 then b else 1
noncomputable def φg (b : ℝ) (i : ℕ) : ℝ := if i = 1 then 2 else if i = 2 then b else 1

theorem sum_swap (b : ℝ) (ψ : ℝ → ℝ) (a : ℕ) (ha : a ≠ 2) :
    ∑ i ∈ range (a + 1), ψ (φf b i) = ∑ i ∈ range (a + 1), ψ (φg b i) := by
  rcases Nat.lt_or_ge a 3 with h | h
  · interval_cases a
    · simp [φf, φg]
    · simp [sum_range_succ, φf, φg]
    · omega
  · induction a, h using Nat.le_induction with
    | base => simp [sum_range_succ, φf, φg]; ring
    | succ k hk ih =>
      have e1 : φf b (k + 1) = 1 := by unfold φf; rw [if_neg (by omega), if_neg (by omega)]
      have e2 : φg b (k + 1) = 1 := by unfold φg; rw [if_neg (by omega), if_neg (by omega)]
      rw [sum_range_succ, ih (by omega), sum_range_succ _ (k + 1), e1, e2]

/-- the shape function of the entropy on the 2-part -/
noncomputable def ent (S T : ℝ) : ℝ := log S - T / S

theorem log_ineq : 23 * Real.log 2 ≤ 10 * Real.log 5 := by
  have h1 : log ((2 : ℝ) ^ 23) ≤ log ((5 : ℝ) ^ 10) :=
    log_le_log (by norm_num) (by norm_num)
  rw [log_pow, log_pow] at h1
  push_cast at h1
  linarith

/-- the intermediate value step -/
theorem exists_b : ∃ b : ℝ, 2 ≤ b ∧
    Real.log (3 + b) - (2 * Real.log 2 + b * Real.log b) / (3 + b) =
      Real.log 4 - 2 * Real.log 2 / 4 := by
  set ψ : ℝ → ℝ := fun x => Real.log (3 + x) - (2 * Real.log 2 + x * Real.log x) / (3 + x)
  have hc : ContinuousOn ψ (Set.Icc 2 29) := by
    apply ContinuousOn.sub
    · apply ContinuousOn.log (by fun_prop)
      intro x hx; have := hx.1; linarith
    · apply ContinuousOn.div _ (by fun_prop)
      · intro x hx; have := hx.1; linarith
      apply ContinuousOn.add continuousOn_const
      apply ContinuousOn.mul continuousOn_id
      apply ContinuousOn.log continuousOn_id
      intro x hx; have := hx.1; simp; linarith
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]; push_cast; ring
  have h32 : Real.log 32 = 5 * Real.log 2 := by
    rw [show (32 : ℝ) = 2 ^ 5 by norm_num, log_pow]; push_cast; ring
  have hl2 := log_two_gt_d9
  have hlo : ψ 29 ≤ Real.log 4 - 2 * Real.log 2 / 4 := by
    have h29 : Real.log 32 - Real.log 29 ≤ 3 / 29 := by
      rw [← Real.log_div (by norm_num) (by norm_num)]
      have := log_le_sub_one_of_pos (show (0 : ℝ) < 32 / 29 by norm_num)
      linarith
    simp only [ψ]
    rw [show (3 : ℝ) + 29 = 32 by norm_num, h4]
    rw [h32] at h29 ⊢
    linarith
  have hhi : Real.log 4 - 2 * Real.log 2 / 4 ≤ ψ 2 := by
    simp only [ψ]
    rw [show (3 : ℝ) + 2 = 5 by norm_num, h4]
    have := log_ineq
    linarith
  obtain ⟨b, hb, hψ⟩ := intermediate_value_Icc' (by norm_num) hc ⟨hlo, hhi⟩
  exact ⟨b, hb.1, hψ⟩

end OMA.P_mo_277455

open OMA.P_mo_277455 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_277455.main) := by
  intro hmain
  obtain ⟨b, hb2, hb⟩ := exists_b
  have hf0 : φf b 0 = 1 := by simp [φf]
  have hg0 : φg b 0 = 1 := by simp [φg]
  have hfge : ∀ i, 1 ≤ φf b i := by
    intro i; unfold φf; split_ifs <;> linarith
  have hgge : ∀ i, 1 ≤ φg b i := by
    intro i; unfold φg; split_ifs <;> linarith
  have key : ∀ (φ : ℕ → ℝ), (∀ i, 1 ≤ φ i) → ∀ a m, Odd m →
      OMA.S_mo_277455.H (mk φ) (2 ^ a * m) =
        log (m.divisors.card : ℝ) + ent (∑ i ∈ range (a + 1), φ i)
          (∑ i ∈ range (a + 1), φ i * log (φ i)) := by
    intro φ hφ a m hm
    have hm0 : m ≠ 0 := by rintro rfl; simp at hm
    have hn0 : 2 ^ a * m ≠ 0 := by positivity
    have hpos : ∀ d ∈ (2 ^ a * m).divisors, 0 < mk φ d := by
      intro d hd
      rw [mk_apply φ (Nat.ne_of_gt (Nat.pos_of_mem_divisors hd))]
      linarith [hφ (d.factorization 2)]
    have hFe : OMA.S_mo_277455.F (mk φ) (2 ^ a * m) =
        (m.divisors.card : ℝ) * ∑ i ∈ range (a + 1), φ i := by
      unfold OMA.S_mo_277455.F
      rw [← sum_v2 φ a m hm]
      apply sum_congr rfl
      intro d hd
      exact mk_apply φ (Nat.ne_of_gt (Nat.pos_of_mem_divisors hd))
    have hEe : ∑ d ∈ (2 ^ a * m).divisors, mk φ d * log (mk φ d) =
        (m.divisors.card : ℝ) * ∑ i ∈ range (a + 1), φ i * log (φ i) := by
      rw [← sum_v2 (fun i => φ i * log (φ i)) a m hm]
      apply sum_congr rfl
      intro d hd
      rw [mk_apply φ (Nat.ne_of_gt (Nat.pos_of_mem_divisors hd))]
    have hτ : (0 : ℝ) < (m.divisors.card : ℝ) := by
      have : 0 < m.divisors.card := card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hm0⟩
      exact_mod_cast this
    have hS : 0 < ∑ i ∈ range (a + 1), φ i :=
      sum_pos (fun i _ => by linarith [hφ i]) ⟨0, by simp⟩
    rw [H_eq _ _ hpos (by rw [hFe]; positivity), hFe, hEe, log_mul hτ.ne' hS.ne']
    unfold ent
    field_simp
    ring
  have hH : ∀ n, 0 < n → OMA.S_mo_277455.H (mk (φf b)) n = OMA.S_mo_277455.H (mk (φg b)) n := by
    intro n hn
    obtain ⟨a, m, hm, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hn.ne'
    rw [key _ hfge a m hm, key _ hgge a m hm]
    congr 1
    by_cases ha : a = 2
    · subst ha
      simp only [sum_range_succ, sum_range_zero, φf, φg]
      norm_num
      unfold ent
      linarith [hb]
    · unfold ent
      have e1 : ∑ i ∈ range (a + 1), φf b i = ∑ i ∈ range (a + 1), φg b i :=
        sum_swap b (fun x => x) a ha
      have e2 : ∑ i ∈ range (a + 1), φf b i * log (φf b i) =
          ∑ i ∈ range (a + 1), φg b i * log (φg b i) :=
        sum_swap b (fun x => x * log x) a ha
      rw [e1, e2]
  have h4 := hmain (mk (φf b)) (mk (φg b)) (mk_mult _ hf0) (mk_mult _ hg0)
    (fun n hn => by rw [mk_apply _ hn.ne']; exact hfge _)
    (fun n hn => by rw [mk_apply _ hn.ne']; exact hgge _) hH 4 (by norm_num)
  rw [mk_apply _ (by norm_num), mk_apply _ (by norm_num)] at h4
  have hv : (4 : ℕ).factorization 2 = 2 := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, Nat.factorization_pow, Finsupp.smul_apply,
      Nat.Prime.factorization_self Nat.prime_two]; rfl
  rw [hv] at h4
  simp [φf, φg] at h4
  linarith
