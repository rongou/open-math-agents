import OMAReductions.R_Erdos820_erdos_820_variants_erdos_lower_R1_H1_R1
import Mathlib

/-!
Step H2 of Erdos820.erdos_820.variants.erdos_lower.R1.H1.R1, by double counting.
Some dyadic block [D, 2D) contains at least d(K)/(log_2 K + 1) divisors d of K. For each such d
there are at least X/(2 A D log X) primes p ≤ X with d | p - 1. Each pair (d, p) gives
m = (p - 1)/d in [1, X/D], and p - 1 = d m divides n = K m with p ≤ n + 1; distinct pairs with the
same m have distinct p. Averaging over the at most X/D values of m gives some n = K m with at
least d(K) / (2 (log_2 K + 1) A log X) primes p with p - 1 dividing n.
-/

open scoped Classical in
theorem OMA.solution : OMA.R_Erdos820_erdos_820_variants_erdos_lower_R1_H1_R1.H2 := by
  unfold OMA.R_Erdos820_erdos_820_variants_erdos_lower_R1_H1_R1.H2
  intro K X hK hKX A hA hd
  have hx : (0 : ℝ) < X := by exact_mod_cast (by omega : 0 < X)
  have hl : 0 < Real.log X := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  set L := Nat.log 2 K with hL
  set Div := K.divisors with hv
  let b : ℕ → Finset ℕ := fun j => Div.filter (fun d => Nat.log 2 d = j)
  obtain ⟨j, -, hb⟩ : ∃ j ∈ Finset.range (L + 1), Div.card ≤ (L + 1) * (b j).card := by
    by_contra hcon
    push Not at hcon
    have hm2 : ∀ d ∈ Div, Nat.log 2 d ∈ Finset.range (L + 1) := fun d hd =>
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right (Nat.divisor_le hd)))
    have hsum := Finset.card_eq_sum_card_fiberwise hm2
    have hlt := Finset.sum_lt_sum_of_nonempty (⟨0, by simp⟩ : (Finset.range (L + 1)).Nonempty) hcon
    rw [← Finset.mul_sum, Finset.sum_const, Finset.card_range, smul_eq_mul] at hlt
    have hs : ∑ i ∈ Finset.range (L + 1), (b i).card = Div.card := hsum.symm
    rw [hs] at hlt
    exact lt_irrefl _ hlt
  have hk : K ∈ Div := Nat.mem_divisors_self K (by omega)
  have hp : 0 < Div.card := Finset.card_pos.mpr ⟨K, hk⟩
  have hn : (b j).Nonempty := by
    rw [← Finset.card_pos]
    by_contra h0
    push Not at h0
    have : (b j).card = 0 := by omega
    rw [this, mul_zero] at hb
    omega
  set D := 2 ^ j with hD
  have hD0 : 0 < D := by positivity
  have hbd : ∀ d ∈ b j, D ≤ d ∧ d < 2 * D := by
    intro d hdd
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hdd
    have h0 : d ≠ 0 := Nat.ne_of_gt (Nat.pos_of_mem_divisors h1)
    rw [hD, ← h2]
    exact ⟨Nat.pow_log_le_self 2 h0, by rw [← pow_succ']; exact Nat.lt_pow_succ_log_self (by norm_num) d⟩
  have hdx : D ≤ X := by
    obtain ⟨d0, hd0⟩ := hn
    exact le_trans (hbd d0 hd0).1 (le_trans (Nat.divisor_le (Finset.mem_filter.mp hd0).1) hKX)
  let pf : ℕ → Finset ℕ := fun d => (Finset.range (X + 1)).filter (fun p => p.Prime ∧ d ∣ p - 1)
  let Q := (b j).sigma pf
  let g : (Σ _ : ℕ, ℕ) → ℕ := fun s => (s.2 - 1) / s.1
  let M := Finset.Icc 1 (X / D)
  have hg : ∀ s ∈ Q, g s ∈ M := by
    rintro ⟨d, p⟩ hs
    rw [Finset.mem_sigma] at hs
    dsimp only at hs
    obtain ⟨hdb, hp⟩ := hs
    obtain ⟨hpr, hpp, hdp⟩ := Finset.mem_filter.mp hp
    obtain ⟨hD1, -⟩ := hbd d hdb
    obtain ⟨m, hm⟩ := hdp
    have hp2 := hpp.two_le
    have hd0 : 0 < d := by omega
    have hpX : p ≤ X := by
      rw [Finset.mem_range] at hpr
      omega
    show (p - 1) / d ∈ Finset.Icc 1 (X / D)
    rw [hm, Nat.mul_div_cancel_left m hd0, Finset.mem_Icc]
    constructor
    · rcases Nat.eq_zero_or_pos m with rfl | h0
      · rw [mul_zero] at hm
        omega
      · exact h0
    · rw [Nat.le_div_iff_mul_le hD0, mul_comm m D]
      exact le_trans (Nat.mul_le_mul_right m hD1) (by omega)
  obtain ⟨m, hm, hQm⟩ : ∃ m ∈ M, Q.card ≤ M.card * (Q.filter (fun s => g s = m)).card := by
    by_contra hcon
    push Not at hcon
    have hsum := Finset.card_eq_sum_card_fiberwise hg
    have hne : M.Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, (Nat.one_le_div_iff hD0).mpr hdx⟩⟩
    have hlt := Finset.sum_lt_sum_of_nonempty hne hcon
    rw [← Finset.mul_sum, Finset.sum_const, smul_eq_mul, ← hsum] at hlt
    exact lt_irrefl _ hlt
  have h1 := Finset.mem_Icc.mp hm
  have hm0 : 0 < m := h1.1
  let T := (Finset.range (K * m + 2)).filter (fun p => p.Prime ∧ p - 1 ∣ K * m)
  have he : ∀ d p : ℕ, d ∣ p - 1 → (p - 1) / d = m → p - 1 = d * m := by
    intro d p h1 h2
    rw [← h2]
    exact (Nat.mul_div_cancel' h1).symm
  have hF : (Q.filter (fun s => g s = m)).card ≤ T.card := by
    apply Finset.card_le_card_of_injOn (fun s => s.2)
    · rintro ⟨d, p⟩ hs
      obtain ⟨hsQ, hgs⟩ := Finset.mem_filter.mp hs
      rw [Finset.mem_sigma] at hsQ
      dsimp only at hsQ
      obtain ⟨hdb, hp⟩ := hsQ
      obtain ⟨-, hpp, hdp⟩ := Finset.mem_filter.mp hp
      have hdK : d ∣ K := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hdb).1
      have hle : d * m ≤ K * m := Nat.mul_le_mul_right m (Nat.divisor_le (Finset.mem_filter.mp hdb).1)
      have hpm : p - 1 = d * m := he d p hdp hgs
      have hp2 := hpp.two_le
      show p ∈ T
      rw [Finset.mem_filter, Finset.mem_range]
      refine ⟨by omega, hpp, ?_⟩
      rw [hpm]
      exact Nat.mul_dvd_mul_right hdK m
    · rintro ⟨d, p⟩ hs ⟨d', p'⟩ hs' hpp'
      have hpe : p = p' := hpp'
      subst hpe
      have h1 := Finset.mem_filter.mp hs
      have h2 := Finset.mem_filter.mp hs'
      rw [Finset.mem_sigma] at h1 h2
      have hdp := (Finset.mem_filter.mp h1.1.2).2.2
      have hdp' := (Finset.mem_filter.mp h2.1.2).2.2
      have e1 : p - 1 = d * m := he d p hdp h1.2
      have e2 : p - 1 = d' * m := he d' p hdp' h2.2
      have hdd : d = d' := Nat.eq_of_mul_eq_mul_right hm0 (e1.symm.trans e2)
      subst hdd
      rfl
  have hq : Q.card = ∑ d ∈ b j, (pf d).card := Finset.card_sigma _ _
  have hC : M.card = X / D := by simp [M]
  have hc : ∀ d ∈ b j, (X : ℝ) ≤ A * (2 * D) * Real.log X * (pf d).card := by
    intro d hdb
    have h1 := hd d (Finset.mem_filter.mp hdb).1
    have h2 : (d : ℝ) ≤ 2 * D := by exact_mod_cast (hbd d hdb).2.le
    exact le_trans h1 (by gcongr)
  have hs : ((b j).card : ℝ) * X ≤ A * (2 * D) * Real.log X * Q.card := by
    rw [hq, Nat.cast_sum, Finset.mul_sum]
    calc ((b j).card : ℝ) * X = ∑ _d ∈ b j, (X : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum hc
  have hQT : (Q.card : ℝ) ≤ (X / D : ℝ) * T.card := by
    have h1 : Q.card ≤ (X / D) * T.card :=
      le_trans hQm (by rw [hC]; exact Nat.mul_le_mul_left _ hF)
    calc (Q.card : ℝ) ≤ ((X / D : ℕ) : ℝ) * T.card := by exact_mod_cast h1
      _ ≤ (X / D : ℝ) * T.card := by
        gcongr
        exact Nat.cast_div_le
  have hDR : (0 : ℝ) < D := by exact_mod_cast hD0
  have hbr : ((b j).card : ℝ) ≤ 2 * A * Real.log X * T.card := by
    apply le_of_mul_le_mul_right _ hx
    calc ((b j).card : ℝ) * X ≤ A * (2 * D) * Real.log X * Q.card := hs
      _ ≤ A * (2 * D) * Real.log X * ((X / D : ℝ) * T.card) := by gcongr
      _ = (2 * A * Real.log X * T.card) * X := by field_simp
  refine ⟨K * m, ?_, ?_, ?_⟩
  · calc K = K * 1 := (mul_one K).symm
      _ ≤ K * m := Nat.mul_le_mul_left K hm0
  · exact Nat.mul_le_mul_left K (le_trans h1.2 (Nat.div_le_self X D))
  · calc (K.divisors.card : ℝ) = Div.card := rfl
      _ ≤ ((L : ℝ) + 1) * (b j).card := by exact_mod_cast hb
      _ ≤ ((L : ℝ) + 1) * (2 * A * Real.log X * T.card) := by gcongr
      _ = 2 * ((L : ℝ) + 1) * A * Real.log X * T.card := by ring
