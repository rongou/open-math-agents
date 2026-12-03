import OMAStatements.S_oeis_a258670

namespace OMA.A258670P
open OMA.S_oeis_a258670

lemma pam_eq_card (n m : ℕ) : partitionsAtMost n m =
    (Finset.univ.filter (fun p : m.Partition => ∀ x ∈ p.parts, x ≤ n)).card := by
  unfold partitionsAtMost
  rw [Fintype.card_subtype]

lemma pam_rec (n m : ℕ) (h1 : 1 ≤ n) (h2 : n ≤ m) :
    partitionsAtMost n m = partitionsAtMost (n - 1) m + partitionsAtMost n (m - n) := by
  rw [pam_eq_card, pam_eq_card, pam_eq_card]
  rw [← Finset.card_filter_add_card_filter_not (fun p : m.Partition => n ∈ p.parts)]
  rw [add_comm]
  congr 1
  · congr 1
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨h, hn⟩ x hx
      have := h x hx
      have : x ≠ n := fun e => hn (e ▸ hx)
      omega
    · intro h
      refine ⟨fun x hx => by have := h x hx; omega, fun hn => ?_⟩
      have := h n hn
      omega
  · let e := Nat.Partition.partitionWithPartEquiv h1 h2
    refine Finset.card_bij' (fun p hp => e ⟨p, (Finset.mem_filter.mp hp).2⟩)
      (fun q _ => (e.symm q).1) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      intro x hx
      rw [Nat.Partition.partitionWithPartEquiv_apply_parts] at hx
      exact hp.1 x (Multiset.mem_of_mem_erase hx)
    · intro q hq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
      refine ⟨?_, (e.symm q).2⟩
      intro x hx
      rw [Nat.Partition.partitionWithPartEquiv_symm_apply_parts] at hx
      rcases Multiset.mem_cons.mp hx with hx | hx
      · omega
      · exact hq x hx
    · intro p hp
      simp
    · intro q hq
      simp

lemma pam_big (n m : ℕ) (h : m < n) :
    partitionsAtMost n m = partitionsAtMost (n - 1) m := by
  unfold partitionsAtMost
  apply Fintype.card_congr
  apply Equiv.subtypeEquivRight
  intro p
  constructor
  · intro _ x hx
    have := Nat.Partition.le_of_mem_parts hx
    omega
  · intro hp x hx
    have := hp x hx
    omega

lemma pam_zero_zero : partitionsAtMost 0 0 = 1 := by
  unfold partitionsAtMost
  rw [Fintype.card_eq_one_iff]
  refine ⟨⟨default, fun x hx => by simp at hx⟩, ?_⟩
  intro y
  apply Subtype.ext
  exact Subsingleton.elim _ _

lemma pam_zero_succ (m : ℕ) : partitionsAtMost 0 (m + 1) = 0 := by
  unfold partitionsAtMost
  rw [Fintype.card_eq_zero_iff]
  constructor
  rintro ⟨p, hp⟩
  have h0 : p.parts = 0 := by
    apply Multiset.eq_zero_of_forall_notMem
    intro x hx
    have := hp x hx
    have := p.parts_pos hx
    omega
  have := p.parts_sum
  rw [h0] at this
  simp at this

lemma pam_one (m : ℕ) : partitionsAtMost 1 m = 1 := by
  induction m with
  | zero => rw [pam_big 1 0 (by norm_num)]; exact pam_zero_zero
  | succ m ih =>
    rw [pam_rec 1 (m + 1) le_rfl (by omega)]
    simp [pam_zero_succ, ih]


lemma pow_sub_pow_le' (a b : ℝ) (hb : 0 ≤ b) (hab : b ≤ a) (k : ℕ) :
    a ^ (k + 1) - b ^ (k + 1) ≤ (k + 1) * (a - b) * a ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have ha : 0 ≤ a := le_trans hb hab
    have h1 : b ^ (k + 1) ≤ a ^ (k + 1) := pow_le_pow_left₀ hb hab _
    have e : a ^ (k + 1 + 1) - b ^ (k + 1 + 1)
        = a * (a ^ (k + 1) - b ^ (k + 1)) + (a - b) * b ^ (k + 1) := by ring
    rw [e]
    have h2 : a * (a ^ (k + 1) - b ^ (k + 1)) ≤ a * ((k + 1) * (a - b) * a ^ k) :=
      mul_le_mul_of_nonneg_left ih ha
    have h3 : (a - b) * b ^ (k + 1) ≤ (a - b) * a ^ (k + 1) :=
      mul_le_mul_of_nonneg_left h1 (by linarith)
    have e2 : a * ((k + 1) * (a - b) * a ^ k) = (k + 1) * (a - b) * a ^ (k + 1) := by ring
    push_cast
    nlinarith [h2, h3]

lemma pow_sub_pow_ge' (a b : ℝ) (hb : 0 ≤ b) (hab : b ≤ a) (k : ℕ) :
    (k + 1) * (a - b) * b ^ k ≤ a ^ (k + 1) - b ^ (k + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have ha : 0 ≤ a := le_trans hb hab
    have h1 : b ^ (k + 1) ≤ a ^ (k + 1) := pow_le_pow_left₀ hb hab _
    have e : a ^ (k + 1 + 1) - b ^ (k + 1 + 1)
        = a * (a ^ (k + 1) - b ^ (k + 1)) + (a - b) * b ^ (k + 1) := by ring
    rw [e]
    have h0 : 0 ≤ (k + 1) * (a - b) * b ^ k := by
      have : 0 ≤ a - b := by linarith
      positivity
    have h2 : b * ((k + 1) * (a - b) * b ^ k) ≤ a * (a ^ (k + 1) - b ^ (k + 1)) :=
      mul_le_mul hab ih h0 ha
    push_cast
    have : b * ((k + 1) * (a - b) * b ^ k) = (k + 1) * (a - b) * b ^ (k + 1) := by ring
    nlinarith [h2, this]

noncomputable def Lb (k m : ℕ) : ℝ :=
  (m : ℝ) ^ k / ((Nat.factorial (k + 1) : ℝ) * (Nat.factorial k : ℝ))

noncomputable def Ub (k m : ℕ) : ℝ :=
  ((m : ℝ) + ((k : ℝ) + 1) ^ 2) ^ k / ((Nat.factorial (k + 1) : ℝ) * (Nat.factorial k : ℝ))

lemma fact_succ_succ (k : ℕ) :
    ((Nat.factorial (k + 1 + 1) : ℝ) * (Nat.factorial (k + 1) : ℝ)) =
    ((k : ℝ) + 2) * ((k : ℝ) + 1) * ((Nat.factorial (k + 1) : ℝ) * (Nat.factorial k : ℝ)) := by
  rw [Nat.factorial_succ (k + 1), Nat.factorial_succ k]
  push_cast
  ring

lemma lower_bound (k m : ℕ) : Lb k m ≤ partitionsAtMost (k + 1) m := by
  induction k generalizing m with
  | zero => simp [Lb, pam_one]
  | succ k ih =>
    induction m using Nat.strong_induction_on with
    | _ m ihm =>
    have hD : (0 : ℝ) < (Nat.factorial (k + 1) : ℝ) * (Nat.factorial k : ℝ) := by positivity
    have hk : (0 : ℝ) < ((k : ℝ) + 2) * ((k : ℝ) + 1) := by positivity
    by_cases hm : m < k + 1 + 1
    · rw [pam_big _ _ hm]
      refine le_trans ?_ (ih m)
      unfold Lb
      rw [fact_succ_succ, div_le_div_iff₀ (by positivity) hD]
      have hm' : (m : ℝ) ≤ k + 1 := by
        have : m ≤ k + 1 := by omega
        exact_mod_cast this
      have : (m : ℝ) ^ (k + 1) ≤ ((k : ℝ) + 2) * ((k : ℝ) + 1) * (m : ℝ) ^ k := by
        rw [pow_succ]
        have h0 : (0 : ℝ) ≤ (m : ℝ) ^ k := by positivity
        have h5 := mul_le_mul_of_nonneg_left hm' h0
        have h6 : (k : ℝ) + 1 ≤ ((k : ℝ) + 2) * ((k : ℝ) + 1) := by nlinarith
        have h7 := mul_le_mul_of_nonneg_left h6 h0
        nlinarith
      have hX := mul_le_mul_of_nonneg_left this hD.le
      nlinarith
    · push Not at hm
      rw [pam_rec _ _ (by omega) hm]
      have h1 := ih m
      have h2 := ihm (m - (k + 1 + 1)) (by omega)
      simp only [Nat.add_sub_cancel]
      push_cast
      refine le_trans ?_ (add_le_add h1 h2)
      unfold Lb
      rw [fact_succ_succ]
      have hc : ((m - (k + 1 + 1) : ℕ) : ℝ) = (m : ℝ) - (k + 2) := by
        rw [Nat.cast_sub hm]; push_cast; ring
      rw [hc]
      have hmr : (k : ℝ) + 2 ≤ m := by exact_mod_cast hm
      have key := pow_sub_pow_le' (m : ℝ) ((m : ℝ) - (k + 2)) (by linarith) (by linarith) k
      have hD2 := mul_pos hk hD
      rw [div_add_div _ _ hD.ne' hD2.ne', div_le_div_iff₀ hD2 (mul_pos hD hD2)]
      have : (m : ℝ) ^ (k + 1) ≤ ((m : ℝ) - (k + 2)) ^ (k + 1) +
          ((k : ℝ) + 2) * ((k : ℝ) + 1) * (m : ℝ) ^ k := by
        nlinarith
      have hX := mul_le_mul_of_nonneg_left this (le_of_lt (mul_pos hD hD2))
      nlinarith

lemma upper_bound (k m : ℕ) : (partitionsAtMost (k + 1) m : ℝ) ≤ Ub k m := by
  induction k generalizing m with
  | zero => simp [Ub, pam_one]
  | succ k ih =>
    induction m using Nat.strong_induction_on with
    | _ m ihm =>
    have hD : (0 : ℝ) < (Nat.factorial (k + 1) : ℝ) * (Nat.factorial k : ℝ) := by positivity
    have hk : (0 : ℝ) < ((k : ℝ) + 2) * ((k : ℝ) + 1) := by positivity
    have hm0 : (0 : ℝ) ≤ m := by positivity
    by_cases hm : m < k + 1 + 1
    · rw [pam_big _ _ hm]
      refine le_trans (ih m) ?_
      unfold Ub
      rw [fact_succ_succ, div_le_div_iff₀ hD (by positivity)]
      push_cast
      have hb : ((m : ℝ) + ((k : ℝ) + 1) ^ 2) ^ k ≤ ((m : ℝ) + ((k : ℝ) + 1 + 1) ^ 2) ^ k :=
        pow_le_pow_left₀ (by positivity) (by nlinarith) _
      have : ((k : ℝ) + 2) * ((k : ℝ) + 1) * ((m : ℝ) + ((k : ℝ) + 1) ^ 2) ^ k ≤
          ((m : ℝ) + ((k : ℝ) + 1 + 1) ^ 2) ^ (k + 1) := by
        have h0 : (0 : ℝ) ≤ ((m : ℝ) + ((k : ℝ) + 1) ^ 2) ^ k := by positivity
        have h3 : ((k : ℝ) + 2) * ((k : ℝ) + 1) ≤ (m : ℝ) + ((k : ℝ) + 1 + 1) ^ 2 := by nlinarith
        calc ((k : ℝ) + 2) * ((k : ℝ) + 1) * ((m : ℝ) + ((k : ℝ) + 1) ^ 2) ^ k
            ≤ ((m : ℝ) + ((k : ℝ) + 1 + 1) ^ 2) * ((m : ℝ) + ((k : ℝ) + 1 + 1) ^ 2) ^ k :=
              mul_le_mul h3 hb h0 (by positivity)
          _ = _ := by ring
      have hX := mul_le_mul_of_nonneg_left this hD.le
      nlinarith
    · push Not at hm
      rw [pam_rec _ _ (by omega) hm]
      have h1 := ih m
      have h2 := ihm (m - (k + 1 + 1)) (by omega)
      simp only [Nat.add_sub_cancel]
      push_cast
      refine le_trans (add_le_add h1 h2) ?_
      unfold Ub
      rw [fact_succ_succ]
      have hc : ((m - (k + 1 + 1) : ℕ) : ℝ) = (m : ℝ) - (k + 2) := by
        rw [Nat.cast_sub hm]; push_cast; ring
      rw [hc]
      push_cast
      have hmr : (k : ℝ) + 2 ≤ m := by exact_mod_cast hm
      have hb : (m : ℝ) - (k + 2) + ((k : ℝ) + 1 + 1) ^ 2
          = ((m : ℝ) + ((k : ℝ) + 1 + 1) ^ 2) - (k + 2) := by ring
      rw [hb]
      set a : ℝ := (m : ℝ) + ((k : ℝ) + 1 + 1) ^ 2 with ha
      have key := pow_sub_pow_ge' a (a - (k + 2)) (by nlinarith) (by linarith) k
      have hmono : ((m : ℝ) + ((k : ℝ) + 1) ^ 2) ^ k ≤ (a - (k + 2)) ^ k :=
        pow_le_pow_left₀ (by positivity) (by nlinarith) _
      have hD2 := mul_pos hk hD
      rw [div_add_div _ _ hD.ne' hD2.ne', div_le_div_iff₀ (mul_pos hD hD2) hD2]
      have : ((k : ℝ) + 2) * ((k : ℝ) + 1) * ((m : ℝ) + ((k : ℝ) + 1) ^ 2) ^ k
          + (a - (k + 2)) ^ (k + 1) ≤ a ^ (k + 1) := by
        have e3 : ((k : ℝ) + 1) * (a - (a - (k + 2))) = ((k : ℝ) + 2) * ((k : ℝ) + 1) := by
          ring
        rw [e3] at key
        nlinarith
      have hX := mul_le_mul_of_nonneg_left this (le_of_lt (mul_pos hD hD2))
      nlinarith


lemma ratio_bounds (n m : ℕ) (hn : 1 ≤ n) (hm : 0 < m) :
    1 ≤ (partitionsAtMost n m : ℝ) /
        (((m : ℝ) ^ (n - 1)) / ((Nat.factorial n : ℝ) * (Nat.factorial (n - 1) : ℝ))) ∧
    (partitionsAtMost n m : ℝ) /
        (((m : ℝ) ^ (n - 1)) / ((Nat.factorial n : ℝ) * (Nat.factorial (n - 1) : ℝ)))
      ≤ (1 + (n : ℝ) ^ 2 / m) ^ (n - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have hL : (m : ℝ) ^ k / ((Nat.factorial (k + 1) : ℝ) * (Nat.factorial k : ℝ)) = Lb k m := rfl
  rw [hL]
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hLpos : 0 < Lb k m := by unfold Lb; positivity
  constructor
  · rw [le_div_iff₀ hLpos, one_mul]
    exact lower_bound k m
  · rw [div_le_iff₀ hLpos]
    refine le_trans (upper_bound k m) (le_of_eq ?_)
    unfold Ub Lb
    have e : (1 + ((k + 1 : ℕ) : ℝ) ^ 2 / m) = ((m : ℝ) + ((k : ℝ) + 1) ^ 2) / m := by
      push_cast
      field_simp
    rw [e, div_pow]
    have : (m : ℝ) ^ k ≠ 0 := by positivity
    field_simp

lemma part_one (f : ℕ → ℕ) (hf : ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n ≥ N, c * (n : ℝ) ^ 4 ≤ (f n : ℝ)) :
    Filter.Tendsto
        (fun n => (partitionsAtMost n (f n) : ℝ) /
          (((f n : ℝ) ^ (n - 1)) / ((Nat.factorial n : ℝ) * (Nat.factorial (n - 1) : ℝ))))
        Filter.atTop (nhds 1) := by
  obtain ⟨c, hc, N, hN⟩ := hf
  have hg : Filter.Tendsto (fun n : ℕ => Real.exp ((1 / c) / (n : ℝ))) Filter.atTop (nhds 1) := by
    have := (Real.continuous_exp.tendsto 0).comp (tendsto_const_div_atTop_nhds_zero_nat (1 / c))
    rw [Real.exp_zero] at this
    exact this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hg ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop (max N 1)] with n hn
    have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
    have hnr : (0 : ℝ) < n := by exact_mod_cast hn1
    have hf' := hN n (le_trans (le_max_left _ _) hn)
    have hfpos : 0 < f n := by
      have : (0 : ℝ) < f n := lt_of_lt_of_le (by positivity) hf'
      exact_mod_cast this
    exact (ratio_bounds n (f n) hn1 hfpos).1
  · filter_upwards [Filter.eventually_ge_atTop (max N 1)] with n hn
    have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
    have hnr : (0 : ℝ) < n := by exact_mod_cast hn1
    have hf' := hN n (le_trans (le_max_left _ _) hn)
    have hfr : (0 : ℝ) < f n := lt_of_lt_of_le (by positivity) hf'
    have hfpos : 0 < f n := by exact_mod_cast hfr
    refine le_trans (ratio_bounds n (f n) hn1 hfpos).2 ?_
    set x : ℝ := (n : ℝ) ^ 2 / (f n : ℝ) with hx
    have hx0 : 0 ≤ x := by positivity
    have h1 : (1 + x) ^ (n - 1) ≤ Real.exp x ^ (n - 1) := by
      apply pow_le_pow_left₀ (by positivity)
      have := Real.add_one_le_exp x
      linarith
    rw [← Real.exp_nat_mul] at h1
    refine le_trans h1 (Real.exp_le_exp.mpr ?_)
    have hn' : ((n - 1 : ℕ) : ℝ) ≤ n := by
      rw [Nat.cast_sub hn1]; simp
    have h2 : ((n - 1 : ℕ) : ℝ) * x ≤ n * x := mul_le_mul_of_nonneg_right hn' hx0
    refine le_trans h2 ?_
    rw [hx, div_div, le_div_iff₀ (by positivity)]
    have : (n : ℝ) * ((n : ℝ) ^ 2 / (f n : ℝ)) * (c * n) = c * n ^ 4 / f n := by
      field_simp
    rw [this, div_le_one hfr]
    exact hf'

lemma fact_ge (n : ℕ) (hn : 2 ≤ n) : n ^ 4 ≤ Nat.factorial (2 * n) := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    have e : 2 * (n + 1) = (2 * n + 1) + 1 := by ring
    rw [e, Nat.factorial_succ, Nat.factorial_succ]
    have h1 : (n + 1) ^ 4 ≤ 16 * n ^ 4 := by
      have : n + 1 ≤ 2 * n := by omega
      calc (n + 1) ^ 4 ≤ (2 * n) ^ 4 := Nat.pow_le_pow_left this 4
        _ = 16 * n ^ 4 := by ring
    have h2 : 16 ≤ (2 * n + 1 + 1) * (2 * n + 1) := by nlinarith
    calc (n + 1) ^ 4 ≤ 16 * n ^ 4 := h1
      _ ≤ ((2 * n + 1 + 1) * (2 * n + 1)) * Nat.factorial (2 * n) :=
          Nat.mul_le_mul h2 ih
      _ = _ := by ring

end OMA.A258670P

theorem OMA.solution : type_of% @OMA.S_oeis_a258670.main := by
  refine ⟨fun f hf => OMA.A258670P.part_one f hf, ?_⟩
  have := OMA.A258670P.part_one (fun n => Nat.factorial (2 * n))
    ⟨1, one_pos, 2, fun n hn => by
      rw [one_mul]
      exact_mod_cast OMA.A258670P.fact_ge n hn⟩
  simpa [OMA.S_oeis_a258670.a258670] using this
