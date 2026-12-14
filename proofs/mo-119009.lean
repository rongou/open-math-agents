import OMAStatements.S_mo_119009

open OMA.S_mo_119009

namespace OMA.P_mo_119009

open Finset

lemma even_red (N : ℕ) (f : ℕ × ℕ → ℝ)
    (hf : ∀ p ∈ antidiagonal (2 * N), ¬ Even p.1 → f p = 0) :
    ∑ p ∈ antidiagonal (2 * N), f p = ∑ p ∈ antidiagonal N, f (2 * p.1, 2 * p.2) := by
  rw [← Finset.sum_image (f := f) (g := fun p : ℕ × ℕ => (2 * p.1, 2 * p.2))
    (by
      intro a _ b _ h
      simp only [Prod.mk.injEq] at h
      ext <;> omega)]
  symm
  apply Finset.sum_subset
  · intro q hq
    simp only [Finset.mem_image, HasAntidiagonal.mem_antidiagonal] at hq ⊢
    obtain ⟨p, hp, rfl⟩ := hq
    simp only
    omega
  · intro q hq hnot
    apply hf q hq
    rintro ⟨i, hi⟩
    apply hnot
    rw [HasAntidiagonal.mem_antidiagonal] at hq
    simp only [Finset.mem_image, HasAntidiagonal.mem_antidiagonal]
    exact ⟨(i, N - i), by simp only; omega, by ext <;> simp only <;> omega⟩

lemma odd_red (M : ℕ) (f : ℕ × ℕ → ℝ)
    (hf : ∀ p ∈ antidiagonal (2 * (M + 1)), Even p.1 → f p = 0) :
    ∑ p ∈ antidiagonal (2 * (M + 1)), f p =
      ∑ p ∈ antidiagonal M, f (2 * p.1 + 1, 2 * p.2 + 1) := by
  rw [← Finset.sum_image (f := f) (g := fun p : ℕ × ℕ => (2 * p.1 + 1, 2 * p.2 + 1))
    (by
      intro a _ b _ h
      simp only [Prod.mk.injEq] at h
      ext <;> omega)]
  symm
  apply Finset.sum_subset
  · intro q hq
    simp only [Finset.mem_image, HasAntidiagonal.mem_antidiagonal] at hq ⊢
    obtain ⟨p, hp, rfl⟩ := hq
    simp only
    omega
  · intro q hq hnot
    apply hf q hq
    by_contra hne
    rw [Nat.not_even_iff_odd] at hne
    obtain ⟨i, hi⟩ := hne
    apply hnot
    rw [HasAntidiagonal.mem_antidiagonal] at hq
    simp only [Finset.mem_image, HasAntidiagonal.mem_antidiagonal]
    exact ⟨(i, M - i), by simp only; omega, by ext <;> simp only <;> omega⟩

lemma icc_red (F : ℕ → ℝ) (L : ℕ) :
    ∑ i ∈ Icc 1 (L + 1), F i = ∑ p ∈ antidiagonal L, F (p.1 + 1) := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih, Finset.Nat.sum_antidiagonal_succ' (n := L)]
    ring

lemma red_r (a : ℕ → ℝ) (ha0 : a 0 = 0) (L : ℕ) :
    ∑ p ∈ antidiagonal (L + 2 + 1), a p.1 * a p.2 =
      a (L + 2) * a 1 + ∑ p ∈ antidiagonal L, a (p.1 + 1) * a (p.2 + 2) := by
  rw [Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ',
    Finset.Nat.sum_antidiagonal_succ']
  simp [ha0]

lemma red_d (g : ℕ → ℕ → ℝ) (L : ℕ) :
    ∑ p ∈ antidiagonal (L + 2), g p.1 p.2 =
      g 0 (L + 2) + g (L + 2) 0 + ∑ p ∈ antidiagonal L, g (p.1 + 1) (p.2 + 1) := by
  rw [Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ']
  simp only
  ring

end OMA.P_mo_119009

open OMA.P_mo_119009 Finset in
theorem OMA.solution : type_of% @OMA.S_mo_119009.main := by
  intro k R h2 h4 hrec r hr
  have hc_odd : ∀ m, ¬ Even m → PowerSeries.coeff m r = 0 := by
    intro m hm
    rw [hr]
    simp [hm]
  have hc0 : PowerSeries.coeff 0 r = 0 := by
    rw [hr]
    simp
  refine ⟨by rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]; exact hc0, ?_⟩
  rcases eq_or_ne k 0 with hk | hk
  · subst hk
    have hR : ∀ n, 1 ≤ n → R (2 * n) = 0 := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        intro hn
        rcases (show n = 1 ∨ n = 2 ∨ 3 ≤ n by omega) with rfl | rfl | h3
        · simpa using h2
        · simpa using h4
        · rw [hrec n h3]
          have : R (2 * n - 2) = 0 := by
            rw [show 2 * n - 2 = 2 * (n - 1) by omega]
            exact ih (n - 1) (by omega) (by omega)
          simp [this]
    have hr0 : r = 0 := by
      ext m
      rw [hr]
      split_ifs with h
      · obtain ⟨⟨j, hj⟩, hm⟩ := h
        rw [map_zero, show m = 2 * j by omega]
        exact hR j (by omega)
      · simp
    subst hr0
    simp
  obtain ⟨a, ha⟩ : ∃ a : ℕ → ℝ, ∀ i, a i = PowerSeries.coeff (2 * i) r := ⟨_, fun _ => rfl⟩
  have ha0 : a 0 = 0 := by rw [ha]; simpa using hc0
  have haR : ∀ j, 1 ≤ j → R (2 * j) = a j := by
    intro j hj
    rw [ha, hr, if_pos ⟨even_two_mul _, by omega⟩]
  have ha1 : a 1 = k / 2 := by rw [← haR 1 le_rfl]; simpa using h2
  have ha2 : a 2 = -k / 32 := by rw [← haR 2 (by omega)]; simpa using h4
  have hcd : ∀ i, PowerSeries.coeff (2 * i + 1 + 1) r = a (i + 1) := by
    intro i
    rw [ha]
    congr 1
  have hce : ∀ i, PowerSeries.coeff (2 * i) r = a i := fun i => (ha i).symm
  ext m
  rw [map_add, pow_two, pow_two, PowerSeries.coeff_mul, PowerSeries.coeff_mul,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
  simp only [PowerSeries.coeff_derivative]
  rcases Nat.even_or_odd' m with ⟨N, rfl | rfl⟩
  · rcases N with _ | M
    · simp [hc0, hc_odd 1 (by decide)]
    rw [odd_red M, even_red (M + 1)]
    rotate_left
    · intro p hp hp1
      rw [hc_odd p.1 hp1]
      ring
    · intro p hp hp1
      rw [hc_odd (p.1 + 1) (by rw [Nat.even_add_one]; exact not_not.mpr hp1)]
      ring
    simp only [hcd, hce]
    push_cast
    rcases M with _ | _ | L
    · simp [Finset.Nat.sum_antidiagonal_succ, ha0, ha1]
      ring
    · simp [Finset.Nat.sum_antidiagonal_succ, ha0, ha1, ha2]
      ring
    rw [red_d (fun i j => a (i + 1) * (2 * (i : ℝ) + 1 + 1) * (a (j + 1) * (2 * (j : ℝ) + 1 + 1))) L]
    rw [red_r a ha0 L, if_neg (by omega), mul_zero]
    simp only [zero_add, add_assoc, Nat.reduceAdd, Nat.cast_zero, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one, ha1]
    have hrec2 := hrec (L + 3) (by omega)
    rw [show L + 3 - 2 = L + 1 by omega, icc_red, show 2 * (L + 3) - 2 = 2 * (L + 2) by omega,
      haR (L + 2) (by omega), haR (L + 3) (by omega)] at hrec2
    push_cast at hrec2
    have hS : ∑ x ∈ antidiagonal L, (R (2 * (x.1 + 1)) + 4 * ((x.1 : ℝ) + 1 + 1) *
        ((L : ℝ) + 3 - ((x.1 : ℝ) + 1)) * R (2 * (x.1 + 1) + 2)) * R (2 * (L + 3) - 2 * (x.1 + 1)) =
        ∑ x ∈ antidiagonal L, (a (x.1 + 2) * (2 * ((x.1 : ℝ) + 1) + (1 + 1)) *
          (a (x.2 + 2) * (2 * ((x.2 : ℝ) + 1) + (1 + 1))) + a (x.1 + 1) * a (x.2 + 2)) := by
      apply Finset.sum_congr rfl
      intro x hx
      rw [HasAntidiagonal.mem_antidiagonal] at hx
      rw [haR (x.1 + 1) (by omega), show 2 * (x.1 + 1) + 2 = 2 * (x.1 + 2) by ring,
        haR (x.1 + 2) (by omega), show 2 * (L + 3) - 2 * (x.1 + 1) = 2 * (x.2 + 2) by omega,
        haR (x.2 + 2) (by omega)]
      have hL : (L : ℝ) = x.1 + x.2 := by exact_mod_cast hx.symm
      rw [hL]
      ring
    rw [hS, Finset.sum_add_distrib] at hrec2
    rw [hrec2]
    field_simp
    ring
  · rw [if_neg (by omega), mul_zero, Finset.sum_eq_zero ?_, Finset.sum_eq_zero ?_, add_zero]
    · intro p hp
      rw [HasAntidiagonal.mem_antidiagonal] at hp
      rcases Nat.even_or_odd p.1 with he | ho
      · rw [hc_odd p.2 (by
          intro h2'
          have := Nat.even_add.mpr ⟨fun _ => h2', fun _ => he⟩
          rw [hp] at this
          exact (Nat.not_even_iff_odd.mpr (odd_two_mul_add_one _)) this)]
        ring
      · rw [hc_odd p.1 (Nat.not_even_iff_odd.mpr ho)]
        ring
    · intro p hp
      rw [HasAntidiagonal.mem_antidiagonal] at hp
      rcases Nat.even_or_odd (p.1 + 1) with he | ho
      · rw [hc_odd (p.2 + 1) (by
          intro h2'
          have := Nat.even_add.mpr ⟨fun _ => h2', fun _ => he⟩
          rw [show p.1 + 1 + (p.2 + 1) = 2 * N + 1 + 2 by omega] at this
          exact (Nat.not_even_iff_odd.mpr (by
            rw [show 2 * N + 1 + 2 = 2 * (N + 1) + 1 by ring]; exact odd_two_mul_add_one _)) this)]
        ring
      · rw [hc_odd (p.1 + 1) (Nat.not_even_iff_odd.mpr ho)]
        ring
