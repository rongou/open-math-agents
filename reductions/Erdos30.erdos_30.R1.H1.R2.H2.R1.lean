import OMAReductions.R_Erdos30_erdos_30_R1_H1_R2

-- Reduction Erdos30.erdos_30.R1.H1.R2.H2.R1 of step Erdos30.erdos_30.R1.H1.R2.H2
-- Credit: @Eloitor

/-!
For intervals of length h = b^(k+1) write T = h^k. On the first T² starting
points, weight each interval by the negative (k+1)-st moment of one plus
its prime-power count. Empty intervals have weight one.

The two inputs concern the total weight and the excess of the lag-h product
sum over the independent baseline. Their conjunction bounds the product
sum by two. A gap of length 3h would contribute at least h to this sum.

Both inputs are conjectural. The converse below shows that this moment
criterion loses no strength in either direction.
-/

namespace OMA.R_Erdos30_erdos_30_R1_H1_R2_H2_R1

open Filter Finset Chebyshev

/-- A bound for the sum of the weights at a single scale. -/
def H1 : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∀ᶠ b : ℕ in atTop,
    let h := b ^ (k + 1)
    let T := h ^ k
    let w := fun x : ℕ =>
      (1 / (1 + (((Ioc x (x + h)).filter IsPrimePow).card : ℝ))) ^ (k + 1)
    ∑ x ∈ range (T ^ 2), w x ≤ (T : ℝ)

/-- A one-sided correlation estimate for adjacent disjoint intervals. -/
def H2 : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∀ᶠ b : ℕ in atTop,
    let h := b ^ (k + 1)
    let T := h ^ k
    let w := fun x : ℕ =>
      (1 / (1 + (((Ioc x (x + h)).filter IsPrimePow).card : ℝ))) ^ (k + 1)
    ∑ x ∈ range (T ^ 2), w x * w (x + h) ≤
      (∑ x ∈ range (T ^ 2), w x) ^ 2 / (T : ℝ) ^ 2 + 1

/-- A strict increase at integral endpoints detects the half-open interval exactly. -/
lemma psi_step_iff {a b : ℕ} (hab : a ≤ b) :
    psi a < psi b ↔ ((Ioc a b).filter IsPrimePow).Nonempty := by
  unfold psi
  rw [Nat.floor_natCast, Nat.floor_natCast, ← Ioc_union_Ioc_eq_Ioc (Nat.zero_le a) hab,
    sum_union (Ioc_disjoint_Ioc_of_le le_rfl), lt_add_iff_pos_right]
  constructor
  · intro hp
    by_contra hn
    refine hp.ne' (sum_eq_zero fun x hx => ?_)
    exact ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr fun h =>
      hn ⟨x, mem_filter.mpr ⟨hx, h⟩⟩
  · rintro ⟨x, hx⟩
    obtain ⟨hm, hpp⟩ := mem_filter.mp hx
    exact sum_pos' (fun _ _ => ArithmeticFunction.vonMangoldt_nonneg)
      ⟨x, hm, lt_of_le_of_ne ArithmeticFunction.vonMangoldt_nonneg
        (fun e => ArithmeticFunction.vonMangoldt_eq_zero_iff.mp e.symm hpp)⟩

/-- A flat stretch of length 3h yields h pairs of adjacent empty windows. -/
lemma flat_pairs {n h T : ℕ} (hn : 3 * h ≤ n) (ht : n ≤ T ^ 2)
    (w : ℕ → ℝ) (hw : ∀ x, 0 ≤ w x)
    (hempty : ∀ x, n - 3 * h ≤ x → x + h ≤ n → w x = 1) :
    (h : ℝ) ≤ ∑ x ∈ range (T ^ 2), w x * w (x + h) := by
  let s := Ico (n - 3 * h) (n - 2 * h)
  have hc : s.card = h := by unfold s; rw [Nat.card_Ico]; omega
  have hs : s ⊆ range (T ^ 2) := by
    intro x hx
    obtain ⟨_, hu⟩ := mem_Ico.mp hx
    exact mem_range.mpr (by omega)
  calc
    (h : ℝ) = ∑ _x ∈ s, (1 : ℝ) := by simp [hc]
    _ = ∑ x ∈ s, w x * w (x + h) := by
      refine sum_congr rfl fun x hx => ?_
      obtain ⟨hl, hu⟩ := mem_Ico.mp hx
      rw [hempty x hl (by omega), hempty (x + h) (by omega) (by omega), one_mul]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hs fun x _ _ => mul_nonneg (hw x) (hw _)

/-- Choose k first, then round up a small power of n to get the common base b.
The slack in 2 / k ≤ ε absorbs the factor three and rounding. -/
lemma choose_scale {ε : ℝ} (he : 0 < ε) (he' : ε < 1) :
    ∃ k : ℕ, 2 ≤ k ∧ ∀ B : ℕ, ∀ᶠ n : ℕ in atTop, ∃ b : ℕ,
      B ≤ b ∧ 3 ≤ b ∧ n ≤ ((b ^ (k + 1)) ^ k) ^ 2 ∧
      3 * ((b ^ (k + 1) : ℕ) : ℝ) ≤ (n : ℝ) ^ ε := by
  obtain ⟨k, hk⟩ := exists_nat_gt (2 / ε)
  have hkε := (div_lt_iff₀ he).mp hk
  have hk2 : 2 ≤ k := by
    have : (2 : ℝ) ≤ k := by nlinarith [Nat.cast_nonneg (α := ℝ) k]
    exact_mod_cast this
  refine ⟨k, hk2, fun B => ?_⟩
  let D := (k + 1) * k
  have hD : D ≠ 0 := Nat.mul_ne_zero (by omega) (by omega)
  have hd : (0 : ℝ) < D := by positivity
  have ht : Tendsto (fun n : ℕ => (n : ℝ) ^ (D : ℝ)⁻¹) atTop atTop :=
    (tendsto_rpow_atTop (inv_pos.mpr hd)).comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (eventually_ge_atTop (max (B : ℝ) 6)),
    eventually_ge_atTop 1] with n hn hn1
  let t := (n : ℝ) ^ (D : ℝ)⁻¹
  let b := ⌈t⌉₊
  have ht6 : 6 ≤ t := (le_max_right _ _).trans hn
  have ht0 : 0 ≤ t := by linarith
  have hb : t ≤ (b : ℝ) := Nat.le_ceil t
  have hB : (B : ℝ) ≤ b := ((le_max_left _ _).trans hn).trans hb
  have hb3 : (3 : ℝ) ≤ b := by linarith
  refine ⟨b, by exact_mod_cast hB, by exact_mod_cast hb3, ?_, ?_⟩
  · have hnD : (n : ℝ) ≤ (b : ℝ) ^ D := calc
      (n : ℝ) = t ^ D := (Real.rpow_inv_natCast_pow (by positivity) hD).symm
      _ ≤ _ := pow_le_pow_left₀ ht0 hb _
    have hn' : n ≤ b ^ D := by exact_mod_cast hnD
    rw [← pow_mul b (k + 1) k]
    exact hn'.trans (Nat.le_self_pow (by decide : 2 ≠ 0) _)
  · have hsmall : 3 * (b : ℝ) ≤ t ^ 2 := by
      have hb' : (b : ℝ) < t + 1 := Nat.ceil_lt_add_one ht0
      nlinarith
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    have hexp : (D : ℝ)⁻¹ * ((2 * (k + 1) : ℕ) : ℝ) ≤ ε := by
      rw [inv_mul_le_iff₀ hd]
      unfold D
      push_cast
      nlinarith [mul_le_mul_of_nonneg_left hkε.le (show (0 : ℝ) ≤ k + 1 by positivity)]
    rw [Nat.cast_pow]
    calc
      3 * (b : ℝ) ^ (k + 1) ≤ (3 * (b : ℝ)) ^ (k + 1) := by
        rw [mul_pow]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3) (show 1 ≤ k + 1 by omega)
      _ ≤ (t ^ 2) ^ (k + 1) := pow_le_pow_left₀ (by positivity) hsmall _
      _ = (n : ℝ) ^ ((D : ℝ)⁻¹ * ((2 * (k + 1) : ℕ) : ℝ)) := by
        rw [← pow_mul, Real.rpow_mul_natCast (by positivity)]
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hn' hexp

lemma pair_sum_le {T h : ℕ} {w : ℕ → ℝ} (hw : ∀ x, 0 ≤ w x)
    (h1 : ∑ x ∈ range (T ^ 2), w x ≤ (T : ℝ))
    (h2 : ∑ x ∈ range (T ^ 2), w x * w (x + h) ≤
      (∑ x ∈ range (T ^ 2), w x) ^ 2 / (T : ℝ) ^ 2 + 1) :
    ∑ x ∈ range (T ^ 2), w x * w (x + h) ≤ 2 := by
  have hs := (sq_le_sq₀ (sum_nonneg (fun x _ => hw x)) (Nat.cast_nonneg T)).mpr h1
  exact h2.trans (by linarith [div_le_one_of_le₀ hs (sq_nonneg (T : ℝ))])

theorem main : H1 → H2 → OMA.R_Erdos30_erdos_30_R1_H1_R2.H2 := by
  intro h1 h2 ε he he'
  have he1 : ε < 1 := by linarith
  obtain ⟨k, hk, hs⟩ := choose_scale he he1
  obtain ⟨B, hB⟩ := eventually_atTop.1 ((h1 k hk).and (h2 k hk))
  filter_upwards [hs B, eventually_ge_atTop 1] with n hn hn1
  obtain ⟨b, hb, hb3, hT, hsmall⟩ := hn
  let h := b ^ (k + 1)
  let T := h ^ k
  let w := fun x : ℕ =>
    (1 / (1 + (((Ioc x (x + h)).filter IsPrimePow).card : ℝ))) ^ (k + 1)
  have hw : ∀ x, 0 ≤ w x := by intro x; unfold w; positivity
  have hp := pair_sum_le (T := T) (h := h) hw (hB b hb).1 (hB b hb).2
  have h3 : 3 ≤ h := hb3.trans (Nat.le_self_pow (by omega) _)
  have hnn : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hfit : 3 * h ≤ n := by
    have hh := hsmall.trans (Real.rpow_le_rpow_of_exponent_le hnn he1.le)
    rw [Real.rpow_one] at hh
    exact_mod_cast hh
  by_contra! hflat
  have hempty : ∀ x, n - 3 * h ≤ x → x + h ≤ n → w x = 1 := by
    intro x hxl hxu
    have hx : (n : ℝ) - (n : ℝ) ^ ε ≤ x := by
      have ha : n ≤ x + 3 * h := by omega
      have ha' : (n : ℝ) ≤ (x : ℝ) + 3 * (h : ℝ) := by exact_mod_cast ha
      change 3 * (h : ℝ) ≤ _ at hsmall
      linarith
    have hle : psi ↑(x + h) ≤ psi x :=
      (psi_mono (Nat.cast_le.mpr hxu)).trans (hflat.trans (psi_mono hx))
    have hz : (Ioc x (x + h)).filter IsPrimePow = ∅ :=
      not_nonempty_iff_eq_empty.mp (fun hne =>
        hle.not_gt ((psi_step_iff (by omega : x ≤ x + h)).mpr hne))
    simp [w, hz]
  have hlow := flat_pairs hfit hT w hw hempty
  have : (3 : ℝ) ≤ h := by exact_mod_cast h3
  linarith

/-- Count distinct prime powers by partitioning into half-open subintervals. -/
lemma count_blocks (x b m : ℕ)
    (step : ∀ i : ℕ, i < m → psi ↑(x + i * b) < psi ↑(x + (i + 1) * b)) :
    m ≤ ((Ioc x (x + m * b)).filter IsPrimePow).card := by
  induction m with
  | zero => exact Nat.zero_le _
  | succ m ih =>
    have h₀ : x ≤ x + m * b := by omega
    have h₁ : x + m * b ≤ x + (m + 1) * b := by rw [Nat.succ_mul]; omega
    have hne := (psi_step_iff h₁).mp (step m (by omega))
    have hj := ih (fun i hi => step i (by omega))
    rw [← Ioc_union_Ioc_eq_Ioc h₀ h₁, filter_union, card_union_of_disjoint]
    · exact Nat.add_le_add hj (card_pos.mpr hne)
    · exact Disjoint.mono (filter_subset _ _) (filter_subset _ _)
        (Ioc_disjoint_Ioc_of_le le_rfl)

/-- A sufficiently small fixed exponent deals uniformly with every b-step
whose right endpoint is at most b^D. -/
lemma small_steps (hg : OMA.R_Erdos30_erdos_30_R1_H1_R2.H2)
    (D : ℕ) (hD : 2 ≤ D) :
    ∀ᶠ b : ℕ in atTop, ∀ a : ℕ, a + b ≤ b ^ D → psi a < psi ↑(a + b) := by
  have hd : (2 : ℝ) ≤ D := by exact_mod_cast hD
  have hd0 : (0 : ℝ) < D := by linarith
  have hδ : (D : ℝ)⁻¹ < 21 / 40 := by rw [inv_lt_iff_one_lt_mul₀ hd0]; linarith
  obtain ⟨B, hB⟩ := eventually_atTop.1 (hg _ (inv_pos.mpr hd0) hδ)
  filter_upwards [eventually_ge_atTop B] with b hb
  intro a ha
  have hu : ((a + b : ℕ) : ℝ) ≤ (b : ℝ) ^ D := by exact_mod_cast ha
  have hl := Real.rpow_le_rpow (by positivity) hu (inv_pos.mpr hd0).le
  rw [Real.pow_rpow_inv_natCast (by positivity) (by omega)] at hl
  refine lt_of_le_of_lt (psi_mono ?_) (hB (a + b) (by omega))
  push_cast at hl ⊢
  linarith

/-- For the reverse implication the conjecture gives a pointwise upper bound
on the weight, even for the shifted windows in the correlation sum. -/
lemma uniform_weight (hg : OMA.R_Erdos30_erdos_30_R1_H1_R2.H2)
    (k : ℕ) (hk : 2 ≤ k) :
    ∀ᶠ b : ℕ in atTop,
      let h := b ^ (k + 1)
      let T := h ^ k
      ∀ x : ℕ, x ≤ T ^ 2 + h →
        (1 / (1 + (((Ioc x (x + h)).filter IsPrimePow).card : ℝ))) ^ (k + 1) ≤
          1 / (T : ℝ) := by
  let D := (k + 1) * k * 2 + 1
  have hD : 2 ≤ D := by unfold D; nlinarith
  filter_upwards [small_steps hg D hD, eventually_ge_atTop 3] with b hstep hb
  intro h T x hx
  have hT : h ≤ T ^ 2 := (Nat.le_self_pow (by omega : k ≠ 0) h).trans
    (Nat.le_self_pow (by decide : 2 ≠ 0) T)
  have he : x + h ≤ b ^ D := calc
    x + h ≤ T ^ 2 * 3 := by omega
    _ ≤ T ^ 2 * b := Nat.mul_le_mul_left _ hb
    _ = b ^ D := by unfold D T h; rw [pow_succ b ((k + 1) * k * 2), pow_mul, pow_mul]
  have hc : b ^ k ≤ ((Ioc x (x + h)).filter IsPrimePow).card := by
    unfold h
    rw [pow_succ]
    apply count_blocks
    intro i hi
    rw [Nat.succ_mul, ← add_assoc]
    apply hstep
    apply le_trans _ he
    rw [add_assoc, ← Nat.succ_mul]
    unfold h
    rw [pow_succ]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hi) _
  have hbpos : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  have hc' : (b : ℝ) ^ k ≤ 1 + (((Ioc x (x + h)).filter IsPrimePow).card : ℝ) := by
    exact le_trans (by exact_mod_cast hc : (b : ℝ) ^ k ≤
      (((Ioc x (x + h)).filter IsPrimePow).card : ℝ)) (by linarith)
  refine le_trans (pow_le_pow_left₀ (by positivity)
    (one_div_le_one_div_of_le (pow_pos hbpos k) hc') (k + 1)) ?_
  change (1 / (b : ℝ) ^ k) ^ (k + 1) ≤ 1 / (T : ℝ)
  unfold T h
  rw [one_div_pow, Nat.cast_pow, Nat.cast_pow, ← pow_mul, ← pow_mul, mul_comm k]

lemma sums_of_uniform {h T : ℕ} (ht : 0 < T) (w : ℕ → ℝ)
    (hw : ∀ x, 0 ≤ w x) (hu : ∀ x, x ≤ T ^ 2 + h → w x ≤ 1 / (T : ℝ)) :
    (∑ x ∈ range (T ^ 2), w x ≤ (T : ℝ)) ∧
    (∑ x ∈ range (T ^ 2), w x * w (x + h) ≤
      (∑ x ∈ range (T ^ 2), w x) ^ 2 / (T : ℝ) ^ 2 + 1) := by
  have ht' : (0 : ℝ) < T := by exact_mod_cast ht
  have hm : ∑ x ∈ range (T ^ 2), w x ≤ (T : ℝ) := calc
    _ ≤ ∑ _x ∈ range (T ^ 2), 1 / (T : ℝ) := by
      refine sum_le_sum fun x hx => hu x ?_
      have := mem_range.mp hx
      omega
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul, Nat.cast_pow]; field_simp
  refine ⟨hm, ?_⟩
  calc
    _ ≤ ∑ x ∈ range (T ^ 2), w x * (1 / (T : ℝ)) := by
      refine sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (hu _ ?_) (hw x)
      have := mem_range.mp hx
      omega
    _ ≤ (T : ℝ) * (1 / (T : ℝ)) := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right hm (by positivity)
    _ = 1 := by field_simp
    _ ≤ _ := le_add_of_nonneg_left (by positivity)

theorem moment_criterion :
    OMA.R_Erdos30_erdos_30_R1_H1_R2.H2 ↔ H1 ∧ H2 := by
  refine ⟨fun hg => ?_, fun h => main h.1 h.2⟩
  have both (k : ℕ) (hk : 2 ≤ k) :
      ∀ᶠ b : ℕ in atTop,
        let h := b ^ (k + 1)
        let T := h ^ k
        let w := fun x : ℕ =>
          (1 / (1 + (((Ioc x (x + h)).filter IsPrimePow).card : ℝ))) ^ (k + 1)
        (∑ x ∈ range (T ^ 2), w x ≤ (T : ℝ)) ∧
        (∑ x ∈ range (T ^ 2), w x * w (x + h) ≤
          (∑ x ∈ range (T ^ 2), w x) ^ 2 / (T : ℝ) ^ 2 + 1) := by
    filter_upwards [uniform_weight hg k hk, eventually_gt_atTop 0] with b hu hb
    let h := b ^ (k + 1)
    let T := h ^ k
    let w := fun x : ℕ =>
      (1 / (1 + (((Ioc x (x + h)).filter IsPrimePow).card : ℝ))) ^ (k + 1)
    exact sums_of_uniform (h := h) (T := T) (by unfold T h; positivity) w
      (by intro x; unfold w; positivity) hu
  exact ⟨fun k hk => (both k hk).mono fun _ hb => hb.1,
    fun k hk => (both k hk).mono fun _ hb => hb.2⟩

end OMA.R_Erdos30_erdos_30_R1_H1_R2_H2_R1
