import OMAStatements.S_mo_277305
import Mathlib

-- Problem: mo-277305
-- Upstream: https://mathoverflow.net/questions/277305
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux_mo_277305

open OMA.S_mo_277305 PowerSeries

variable {K : Type} [Field K]

theorem divXPow_zero (k : ℕ) : divXPow (0 : PowerSeries K) k = 0 := by
  ext n; simp [divXPow]

theorem divXPow_X_pow (n k : ℕ) (h : k ≤ n) :
    divXPow ((X : PowerSeries K) ^ n) k = X ^ (n - k) := by
  ext i
  simp only [divXPow, coeff_mk, coeff_X_pow]
  split_ifs <;> first | rfl | omega

theorem order_divXPow (f : PowerSeries K) (a b : ℕ) (hb : f.order = b) (hab : a ≤ b) :
    (divXPow f a).order = ((b - a : ℕ) : ℕ∞) := by
  rw [order_eq_nat] at hb ⊢
  refine ⟨?_, fun i hi => ?_⟩
  · simp only [divXPow, coeff_mk]
    rw [Nat.sub_add_cancel hab]; exact hb.1
  · simp only [divXPow, coeff_mk]
    exact hb.2 _ (by omega)

theorem order_powerSeriesDiv (g f : PowerSeries K) (a b : ℕ) (hf : f.order = a)
    (hg : g.order = b) (hab : a ≤ b) :
    (powerSeriesDiv g f).order = ((b - a : ℕ) : ℕ∞) := by
  have hu0 : (divXPow f a).order = 0 := by
    have := order_divXPow f a a hf le_rfl
    simpa using this
  have hunit : IsUnit (divXPow f a) := by
    rw [isUnit_iff_constantCoeff]
    have := (order_eq_nat.mp hu0).1
    simpa using this
  have htn : f.order.toNat = a := by rw [hf]; rfl
  unfold powerSeriesDiv
  rw [htn]
  have hmul : (divXPow g a * Ring.inverse (divXPow f a)) * divXPow f a = divXPow g a := by
    rw [mul_assoc, Ring.inverse_mul_cancel _ hunit, mul_one]
  have h1 := congrArg PowerSeries.order hmul
  rw [order_mul, hu0, add_zero, order_divXPow g a b hg hab] at h1
  exact h1

theorem step_lt (x y : PowerSeries K) (a b : ℕ) (hx : x.order = a) (hy : y.order = b)
    (hab : a < b) : ∃ y', blowupStep (x, y) = (x, y') ∧ y'.order = ((b - a : ℕ) : ℕ∞) := by
  have hle : x.order ≤ y.order := by rw [hx, hy]; exact_mod_cast hab.le
  have hq := order_powerSeriesDiv y x a b hx hy hab.le
  have hc : constantCoeff (powerSeriesDiv y x) = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply]
    apply coeff_of_lt_order
    rw [hq]; exact_mod_cast (by omega : 0 < b - a)
  refine ⟨_, ?_, hq⟩
  simp only [blowupStep, if_pos hle, hc, map_zero, sub_zero]

theorem step_gt (x y : PowerSeries K) (a b : ℕ) (hx : x.order = a) (hy : y.order = b)
    (hab : b < a) : ∃ x', blowupStep (x, y) = (x', y) ∧ x'.order = ((a - b : ℕ) : ℕ∞) := by
  have hle : ¬ x.order ≤ y.order := by rw [hx, hy]; exact_mod_cast (not_le.mpr hab)
  have hq := order_powerSeriesDiv x y b a hy hx hab.le
  have hc : constantCoeff (powerSeriesDiv x y) = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply]
    apply coeff_of_lt_order
    rw [hq]; exact_mod_cast (by omega : 0 < a - b)
  refine ⟨_, ?_, hq⟩
  simp only [blowupStep, if_neg hle, hc, map_zero, sub_zero]

theorem count_one (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (h : a = 1 ∨ b = 1) :
    euclidBlowupCount a b = 0 := by
  obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
  obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
  rw [euclidBlowupCount, if_pos (by omega)]

theorem count_lt (a b : ℕ) (ha : 2 ≤ a) (hab : a < b) :
    euclidBlowupCount a b = euclidBlowupCount a (b - a) + 1 := by
  obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
  obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
  rw [euclidBlowupCount, if_neg (by omega), if_pos (by omega), Nat.add_sub_add_right, add_comm]

theorem count_gt (a b : ℕ) (hb : 2 ≤ b) (hab : b < a) :
    euclidBlowupCount a b = euclidBlowupCount (a - b) b + 1 := by
  obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
  obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
  rw [euclidBlowupCount, if_neg (by omega), if_neg (by omega), if_pos (by omega),
    Nat.add_sub_add_right, add_comm]

theorem not_smooth_of (x y : PowerSeries K) (hx : x.order ≠ 1) (hy : y.order ≠ 1) :
    ¬ IsSmoothBranch (x, y) := by
  rintro (h | h)
  · exact hx h
  · exact hy h

theorem part1_aux : ∀ (s : ℕ) (a b : ℕ), a + b = s → ∀ (x y : PowerSeries K),
    1 ≤ a → 1 ≤ b → Nat.Coprime a b →
    x.order = (a : ℕ∞) → y.order = (b : ℕ∞) →
    IsSmoothBranch (blowupStep^[euclidBlowupCount a b] (x, y)) ∧
      ∀ n < euclidBlowupCount a b, ¬ IsSmoothBranch (blowupStep^[n] (x, y)) := by
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
  intro a b hs x y ha hb hcop hx hy
  by_cases h1 : a = 1 ∨ b = 1
  · rw [count_one a b ha hb h1]
    refine ⟨?_, fun n hn => absurd hn (Nat.not_lt_zero n)⟩
    rcases h1 with rfl | rfl
    · left; simpa using hx
    · right; simpa using hy
  · have ha2 : 2 ≤ a := by omega
    have hb2 : 2 ≤ b := by omega
    have hns : ¬ IsSmoothBranch (x, y) :=
      not_smooth_of x y (by rw [hx]; exact_mod_cast (by omega : a ≠ 1))
        (by rw [hy]; exact_mod_cast (by omega : b ≠ 1))
    have hne : a ≠ b := by
      rintro rfl
      rw [Nat.coprime_self] at hcop
      omega
    rcases Nat.lt_or_gt_of_ne hne with hab | hab
    · obtain ⟨y', hstep, hy'⟩ := step_lt x y a b hx hy hab
      have hcop' : Nat.Coprime a (b - a) := (Nat.coprime_sub_self_right hab.le).mpr hcop
      have ih' := ih (a + (b - a)) (by omega) a (b - a) rfl x y' ha (by omega) hcop' hx hy'
      rw [count_lt a b ha2 hab]
      refine ⟨?_, fun n hn => ?_⟩
      · rw [Function.iterate_succ_apply, hstep]; exact ih'.1
      · rcases n with _ | n
        · exact hns
        · rw [Function.iterate_succ_apply, hstep]; exact ih'.2 n (by omega)
    · obtain ⟨x', hstep, hx'⟩ := step_gt x y a b hx hy hab
      have hcop' : Nat.Coprime (a - b) b := (Nat.coprime_sub_self_left hab.le).mpr hcop
      have ih' := ih ((a - b) + b) (by omega) (a - b) b rfl x' y (by omega) hb hcop' hx' hy
      rw [count_gt a b hb2 hab]
      refine ⟨?_, fun n hn => ?_⟩
      · rw [Function.iterate_succ_apply, hstep]; exact ih'.1
      · rcases n with _ | n
        · exact hns
        · rw [Function.iterate_succ_apply, hstep]; exact ih'.2 n (by omega)

theorem part2_aux (p : ℕ) (hp : p.Prime) : ∀ (r : ℕ) (y : PowerSeries K),
    constantCoeff y = 0 → ¬ p ∣ r → coeff r y ≠ 0 → (∀ j < r, ¬ p ∣ j → coeff j y = 0) →
    IsSmoothBranch (blowupStep^[euclidBlowupCount p r] ((X : PowerSeries K) ^ p, y)) ∧
      ∀ n < euclidBlowupCount p r,
        ¬ IsSmoothBranch (blowupStep^[n] ((X : PowerSeries K) ^ p, y)) := by
  intro r
  induction r using Nat.strong_induction_on with
  | _ r ih =>
  intro y h0 hnd hr hvan
  have hp2 := hp.two_le
  have hr0 : r ≠ 0 := by
    rintro rfl
    exact hr (by simpa using h0)
  have hvan' : ∀ i, i < p → i < r → coeff i y = 0 := by
    intro i hip hir
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · simpa using h0
    · exact hvan i hir (fun hd => absurd (Nat.le_of_dvd hi hd) (by omega))
  have hxo : ((X : PowerSeries K) ^ p).order = (p : ℕ∞) := order_X_pow p
  rcases Nat.lt_or_gt_of_ne (show r ≠ p from fun h => hnd (h ▸ dvd_refl p)) with hrp | hrp
  · have hyo : y.order = (r : ℕ∞) := order_eq_nat.mpr ⟨hr, fun i hi => hvan' i (by omega) hi⟩
    exact part1_aux (p + r) p r rfl _ y (by omega) (by omega)
      ((Nat.Prime.coprime_iff_not_dvd hp).mpr hnd) hxo hyo
  · have hle : ((X : PowerSeries K) ^ p).order ≤ y.order := by
      rw [hxo]
      exact le_order _ _ (fun i hi => hvan' i (by exact_mod_cast hi)
        (by have : i < p := by exact_mod_cast hi
            omega))
    have hstep : blowupStep ((X : PowerSeries K) ^ p, y) =
        (X ^ p, divXPow y p - C (constantCoeff (divXPow y p))) := by
      simp only [blowupStep]
      rw [if_pos hle]
      simp only [powerSeriesDiv, hxo, ENat.toNat_natCast]
      rw [divXPow_X_pow p p le_rfl, Nat.sub_self, pow_zero, Ring.inverse_one, mul_one]
    have hcoef : ∀ j, j ≠ 0 →
        coeff j (divXPow y p - C (constantCoeff (divXPow y p))) = coeff (j + p) y := by
      intro j hj
      simp [divXPow, coeff_C, hj]
    have h0' : constantCoeff (divXPow y p - C (constantCoeff (divXPow y p))) = 0 := by simp
    have hnd' : ¬ p ∣ r - p := fun hd => hnd (by
      have := Nat.dvd_add hd (dvd_refl p)
      rwa [Nat.sub_add_cancel hrp.le] at this)
    have hr' : coeff (r - p) (divXPow y p - C (constantCoeff (divXPow y p))) ≠ 0 := by
      rw [hcoef _ (by omega), Nat.sub_add_cancel hrp.le]; exact hr
    have hvan'' : ∀ j < r - p, ¬ p ∣ j →
        coeff j (divXPow y p - C (constantCoeff (divXPow y p))) = 0 := by
      intro j hj hpj
      have hj0 : j ≠ 0 := by rintro rfl; exact hpj (dvd_zero p)
      rw [hcoef j hj0]
      exact hvan _ (by omega) (fun hd => hpj ((Nat.dvd_add_left (dvd_refl p)).mp hd))
    have ih' := ih (r - p) (by omega) _ h0' hnd' hr' hvan''
    have hns : ¬ IsSmoothBranch ((X : PowerSeries K) ^ p, y) :=
      not_smooth_of _ _ (by rw [hxo]; exact_mod_cast (by omega : p ≠ 1))
        (fun h => by
          rw [hxo, h] at hle
          have : p ≤ 1 := by exact_mod_cast hle
          omega)
    rw [count_lt p r hp2 hrp]
    refine ⟨?_, fun n hn => ?_⟩
    · rw [Function.iterate_succ_apply, hstep]; exact ih'.1
    · rcases n with _ | n
      · exact hns
      · rw [Function.iterate_succ_apply, hstep]; exact ih'.2 n (by omega)

theorem part3_aux : ∀ (k : ℕ) (y : PowerSeries K), y.order = ((2 * k + 1 : ℕ) : ℕ∞) →
    IsSmoothBranch (blowupStep^[k] ((X : PowerSeries K) ^ 2, y)) ∧
      ∀ n < k, ¬ IsSmoothBranch (blowupStep^[n] ((X : PowerSeries K) ^ 2, y)) := by
  intro k
  induction k with
  | zero =>
    intro y hy
    exact ⟨Or.inr (by simpa using hy), fun n hn => absurd hn (Nat.not_lt_zero n)⟩
  | succ k ih =>
    intro y hy
    obtain ⟨y', hstep, hy'⟩ := step_lt ((X : PowerSeries K) ^ 2) y 2 (2 * (k + 1) + 1)
      (order_X_pow 2) hy (by omega)
    rw [show 2 * (k + 1) + 1 - 2 = 2 * k + 1 by omega] at hy'
    have ih' := ih y' hy'
    have hns : ¬ IsSmoothBranch ((X : PowerSeries K) ^ 2, y) :=
      not_smooth_of _ _ (by rw [order_X_pow]; exact_mod_cast (by omega : (2 : ℕ) ≠ 1))
        (by rw [hy]; exact_mod_cast (by omega : 2 * (k + 1) + 1 ≠ 1))
    refine ⟨?_, fun n hn => ?_⟩
    · rw [Function.iterate_succ_apply, hstep]; exact ih'.1
    · rcases n with _ | n
      · exact hns
      · rw [Function.iterate_succ_apply, hstep]; exact ih'.2 n (by omega)

theorem part3_main (m : ℕ) (hm : 1 ≤ m) :
    ((X : PowerSeries K) ^ 2).order = 2 ∧
      ((X : PowerSeries K) ^ 2 + X ^ (2 * m + 1)).order = 2 ∧
      IsSmoothBranch (blowupStep^[m] ((X : PowerSeries K) ^ 2, X ^ 2 + X ^ (2 * m + 1))) ∧
      ∀ n < m, ¬ IsSmoothBranch
        (blowupStep^[n] ((X : PowerSeries K) ^ 2, X ^ 2 + X ^ (2 * m + 1))) := by
  have hxo : ((X : PowerSeries K) ^ 2).order = ((2 : ℕ) : ℕ∞) := order_X_pow 2
  have hyo : ((X : PowerSeries K) ^ 2 + X ^ (2 * m + 1)).order = ((2 : ℕ) : ℕ∞) := by
    rw [order_eq_nat]
    refine ⟨?_, fun i hi => ?_⟩
    · simp [coeff_X_pow, show (2 : ℕ) ≠ 2 * m + 1 by omega]
    · simp only [map_add, coeff_X_pow]
      rw [if_neg (by omega), if_neg (by omega), add_zero]
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have hle : ((X : PowerSeries K) ^ 2).order ≤ ((X : PowerSeries K) ^ 2 + X ^ (2 * (k + 1) + 1)).order := by
    rw [hxo, hyo]
  have hdx : divXPow ((X : PowerSeries K) ^ 2) 2 = 1 := by
    rw [divXPow_X_pow 2 2 le_rfl, Nat.sub_self, pow_zero]
  have hdy : divXPow ((X : PowerSeries K) ^ 2 + X ^ (2 * (k + 1) + 1)) 2 =
      1 + X ^ (2 * k + 1) := by
    ext n
    simp only [divXPow, coeff_mk, map_add, coeff_X_pow, coeff_one]
    split_ifs <;> first | rfl | omega
  have hq : powerSeriesDiv ((X : PowerSeries K) ^ 2 + X ^ (2 * (k + 1) + 1)) (X ^ 2) =
      1 + X ^ (2 * k + 1) := by
    unfold powerSeriesDiv
    rw [hxo, ENat.toNat_natCast, hdx, hdy, Ring.inverse_one, mul_one]
  have hstep : blowupStep ((X : PowerSeries K) ^ 2, X ^ 2 + X ^ (2 * (k + 1) + 1)) =
      (X ^ 2, X ^ (2 * k + 1)) := by
    simp only [blowupStep, if_pos hle, hq]
    rw [map_add, map_one, map_pow, constantCoeff_X, zero_pow (by omega), add_zero, map_one,
      add_sub_cancel_left]
  have aux := part3_aux (K := K) k (X ^ (2 * k + 1)) (order_X_pow _)
  have hns : ¬ IsSmoothBranch ((X : PowerSeries K) ^ 2, X ^ 2 + X ^ (2 * (k + 1) + 1)) :=
    not_smooth_of _ _ (by rw [hxo]; exact_mod_cast (by omega : (2 : ℕ) ≠ 1))
      (by rw [hyo]; exact_mod_cast (by omega : (2 : ℕ) ≠ 1))
  refine ⟨by rw [hxo]; rfl, by rw [hyo]; rfl, ?_, fun n hn => ?_⟩
  · rw [Function.iterate_succ_apply, hstep]; exact aux.1
  · rcases n with _ | n
    · exact hns
    · rw [Function.iterate_succ_apply, hstep]; exact aux.2 n (by omega)

def Pd (d : ℕ) (f : PowerSeries K) : Prop := f = 0 ∨ ∃ k, 1 ≤ k ∧ f = X ^ (d * k)

theorem pd_order {d : ℕ} (hd : 2 ≤ d) {f : PowerSeries K} (hf : Pd d f) : f.order ≠ 1 := by
  rcases hf with rfl | ⟨k, hk, rfl⟩
  · rw [order_zero]; simp
  · rw [order_X_pow]
    intro h
    have : d * k = 1 := by exact_mod_cast h
    nlinarith

theorem psd_zero (f : PowerSeries K) : powerSeriesDiv 0 f = 0 := by
  simp [powerSeriesDiv, divXPow_zero]

theorem div_pows (d α β : ℕ) (h : d * α ≤ d * β) :
    powerSeriesDiv ((X : PowerSeries K) ^ (d * β)) (X ^ (d * α)) = X ^ (d * β - d * α) := by
  unfold powerSeriesDiv
  rw [order_X_pow, ENat.toNat_natCast, divXPow_X_pow _ _ h, divXPow_X_pow _ _ le_rfl, Nat.sub_self,
    pow_zero, Ring.inverse_one, mul_one]

theorem pd_of_le {d : ℕ} (hd : 2 ≤ d) (α β : ℕ) (hab : α ≤ β) :
    Pd d (powerSeriesDiv ((X : PowerSeries K) ^ (d * β)) (X ^ (d * α)) -
      C (constantCoeff (powerSeriesDiv ((X : PowerSeries K) ^ (d * β)) (X ^ (d * α))))) := by
  obtain ⟨γ, rfl⟩ : ∃ γ, β = α + γ := ⟨β - α, by omega⟩
  rw [div_pows d α (α + γ) (Nat.mul_le_mul_left d hab), Nat.mul_add, Nat.add_sub_cancel_left]
  rcases Nat.eq_zero_or_pos γ with rfl | hγ
  · left; simp
  · right
    refine ⟨γ, hγ, ?_⟩
    rw [map_pow, constantCoeff_X, zero_pow (Nat.mul_pos (by omega) hγ).ne', map_zero, sub_zero]

theorem pd_step {d : ℕ} (hd : 2 ≤ d) (x y : PowerSeries K) (hx : Pd d x) (hy : Pd d y) :
    Pd d (blowupStep (x, y)).1 ∧ Pd d (blowupStep (x, y)).2 := by
  unfold blowupStep
  split_ifs with h
  · refine ⟨hx, ?_⟩
    rcases hy with rfl | ⟨β, hβ, rfl⟩
    · rw [psd_zero]; left; simp
    · rcases hx with rfl | ⟨α, hα, rfl⟩
      · exfalso
        rw [order_zero, order_X_pow, top_le_iff] at h
        exact ENat.natCast_ne_top _ h
      · rw [order_X_pow, order_X_pow] at h
        have hle : d * α ≤ d * β := by exact_mod_cast h
        exact pd_of_le hd α β (Nat.le_of_mul_le_mul_left hle (by omega))
  · refine ⟨?_, hy⟩
    rcases hx with rfl | ⟨α, hα, rfl⟩
    · rw [psd_zero]; left; simp
    · rcases hy with rfl | ⟨β, hβ, rfl⟩
      · exfalso
        exact h (by rw [order_zero]; exact le_top)
      · rw [order_X_pow, order_X_pow] at h
        have hlt : d * β < d * α := by exact_mod_cast (not_le.mp h)
        exact pd_of_le hd β α (Nat.le_of_lt (Nat.lt_of_mul_lt_mul_left hlt))

theorem pd_iter {d : ℕ} (hd : 2 ≤ d) : ∀ (n : ℕ) (s : PowerSeries K × PowerSeries K),
    Pd d s.1 → Pd d s.2 → Pd d (blowupStep^[n] s).1 ∧ Pd d (blowupStep^[n] s).2 := by
  intro n
  induction n with
  | zero => intro s h1 h2; exact ⟨h1, h2⟩
  | succ n ih =>
    rintro ⟨x, y⟩ h1 h2
    rw [Function.iterate_succ_apply]
    have := pd_step hd x y h1 h2
    exact ih _ this.1 this.2

end OMA.Aux_mo_277305

open OMA.Aux_mo_277305 in
theorem OMA.solution : type_of% @OMA.S_mo_277305.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold OMA.S_mo_277305.part1_coprime_orders_exact_blowup_count
    intro K _ x y a b ha hb hcop hx hy
    exact part1_aux (a + b) a b rfl x y ha hb hcop hx hy
  · unfold OMA.S_mo_277305.part2_prime_power_branch_exact_blowup_count
    intro K _ p r y hp h0 hnd hr hvan
    exact part2_aux p hp r y h0 hnd hr hvan
  · unfold OMA.S_mo_277305.part3_same_leading_orders_unbounded_blowups
    intro K _ m hm
    exact part3_main m hm
  · unfold OMA.S_mo_277305.part4_nonreduced_never_smooth
    intro K _ d a b hd ha hb n h
    have := pd_iter (K := K) hd n (PowerSeries.X ^ (d * a), PowerSeries.X ^ (d * b))
      (Or.inr ⟨a, ha, rfl⟩) (Or.inr ⟨b, hb, rfl⟩)
    rcases h with h | h
    · exact pd_order hd this.1 h
    · exact pd_order hd this.2 h
