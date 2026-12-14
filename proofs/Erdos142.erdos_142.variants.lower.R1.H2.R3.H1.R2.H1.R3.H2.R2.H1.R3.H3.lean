import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R3_H2_R2_H1_R3

/-! The derivative spectrum and the additive energy of its popular frequencies. -/

namespace OMA.DerivativeEnergy

open Finset Complex
open scoped ComplexConjugate

variable {p : ℕ} [Fact p.Prime]

lemma char_exp (u : ZMod p) :
    ZMod.stdAddChar u = Complex.exp (2 * Real.pi * I * (u.val : ℂ) / (p : ℂ)) := by
  simpa using (ZMod.stdAddChar_coe (N := p) (u.val : ℤ))

lemma char_norm (u : ZMod p) : ‖ZMod.stdAddChar u‖ = 1 :=
  Circle.norm_coe _

lemma char_conj (u : ZMod p) : conj (ZMod.stdAddChar u) = ZMod.stdAddChar (-u) := by
  change conj (ZMod.toCircle u : ℂ) = (ZMod.toCircle (-u) : ℂ)
  rw [AddChar.map_neg_eq_inv, Circle.coe_inv_eq_conj]

lemma square_expand {ι : Type*} (s : Finset ι) (v : ι → ℂ) :
    ((‖∑ a ∈ s, v a‖ ^ 2 : ℝ) : ℂ) =
      ∑ a ∈ s, ∑ b ∈ s, v a * conj (v b) := by
  rw [Complex.sq_norm, ← Complex.mul_conj, map_sum, sum_mul_sum]

abbrev IsCorrelation (f : ZMod p → ℂ) (C : ZMod p → ZMod p → ℂ) : Prop :=
  ∀ d r, C d r = ∑ x, conj (f x) * f (x + d) * ZMod.stdAddChar (x * r)

variable {f : ZMod p → ℂ} {C : ZMod p → ZMod p → ℂ}

lemma corr_bound (hc : IsCorrelation f C) (hf : ∀ x, ‖f x‖ ≤ 1) (d r : ZMod p) :
    ‖C d r‖ ≤ (p : ℝ) := by
  rw [hc]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _ : ZMod p, (1 : ℝ) := by
      apply sum_le_sum
      intro x _
      simp only [norm_mul, char_norm, mul_one, norm_conj]
      simpa using mul_le_mul (hf x) (hf (x + d)) (norm_nonneg _) zero_le_one
    _ = _ := by simp [ZMod.card]

lemma parseval (v : ZMod p → ℂ) :
    ∑ r : ZMod p, ‖∑ x : ZMod p, v x * ZMod.stdAddChar (x * r)‖ ^ 2 =
      (p : ℝ) * ∑ x, ‖v x‖ ^ 2 := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast, square_expand]
  rw [sum_comm]
  apply Eq.trans _ (mul_sum ..).symm
  apply sum_congr rfl
  intro x _
  rw [sum_comm]
  have hh (y : ZMod p) :
      ∑ r : ZMod p, v x * ZMod.stdAddChar (x * r) * conj (v y * ZMod.stdAddChar (y * r)) =
        if y = x then (p : ℂ) * (‖v x‖ ^ 2 : ℝ) else 0 := by
    simp only [map_mul, char_conj]
    have he (r : ZMod p) :
        v x * ZMod.stdAddChar (x * r) * (conj (v y) * ZMod.stdAddChar (-(y * r))) =
          (v x * conj (v y)) * ZMod.stdAddChar (r * (x-y)) := by
      rw [show r * (x-y) = x*r + -(y*r) by ring, AddChar.map_add_eq_mul]
      ring
    simp only [he, ← mul_sum, AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar p), ZMod.card]
    by_cases h : y = x
    · subst y
      simp [Complex.sq_norm, Complex.mul_conj, mul_comm]
    · simp [sub_ne_zero.mpr (Ne.symm h), h]
  simp only [hh, sum_ite_eq', mem_univ, if_true]

lemma corr_squares (hc : IsCorrelation f C) (hf : ∀ x, ‖f x‖ ≤ 1) :
    ∑ s : ZMod p × ZMod p, ‖C s.1 s.2‖ ^ 2 ≤ (p : ℝ) ^ 3 := by
  rw [Fintype.sum_prod_type]
  calc
    _ ≤ ∑ _ : ZMod p, (p : ℝ) * p := by
      apply sum_le_sum
      intro d _
      simp only [hc, parseval (fun x => conj (f x) * f (x+d))]
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      calc
        _ ≤ ∑ _ : ZMod p, (1 : ℝ) := by
          apply sum_le_sum
          intro x _
          simp only [norm_mul, norm_conj]
          have h := mul_le_mul (hf x) (hf (x+d)) (norm_nonneg _) zero_le_one
          simpa using pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) h 2
        _ = _ := by simp [ZMod.card]
    _ = _ := by simp [ZMod.card]; ring

-- Translating by k expresses the inner product of two modulated shifts
-- as a correlation at their shift and frequency differences.
lemma pair_term (hc : IsCorrelation f C) (ξ : ZMod p → ZMod p) (h k : ZMod p) :
    ‖∑ x : ZMod p, (f (x+h) * ZMod.stdAddChar (x * ξ h)) *
      conj (f (x+k) * ZMod.stdAddChar (x * ξ k))‖ = ‖C (h-k) (ξ h-ξ k)‖ := by
  let r := ξ h - ξ k
  have he (x : ZMod p) :
      (f (x+h) * ZMod.stdAddChar (x * ξ h)) * conj (f (x+k) * ZMod.stdAddChar (x * ξ k)) =
        ZMod.stdAddChar (-(k*r)) *
        (conj (f (x+k)) * f ((x+k)+(h-k)) * ZMod.stdAddChar ((x+k)*r)) := by
    simp only [map_mul, char_conj, show ∀ x : ZMod p, x+k+(h-k) = x+h by intro x; abel]
    have e : x * ξ h + -(x * ξ k) = -(k*r) + (x+k)*r := by dsimp [r]; ring
    have e' := congrArg (ZMod.stdAddChar : ZMod p → ℂ) e
    simp only [AddChar.map_add_eq_mul] at e'
    linear_combination (f (x+h) * conj (f (x+k))) * e'
  simp only [he, ← mul_sum, norm_mul, char_norm, one_mul]
  rw [hc]
  exact congrArg norm (Equiv.sum_comp (Equiv.addRight k)
    (fun y => conj (f y) * f (y+(h-k)) * ZMod.stdAddChar (y*r)))

lemma weighted_bound (hc : IsCorrelation f C) (hf : ∀ x, ‖f x‖ ≤ 1)
    (ξ : ZMod p → ZMod p) (U : Finset (ZMod p)) :
    (∑ h ∈ U, ‖C h (ξ h)‖ ^ 2) ^ 2 ≤
      (p : ℝ) ^ 3 * ∑ h ∈ U, ∑ k ∈ U, ‖C (h-k) (ξ h-ξ k)‖ := by
  -- Weight each shift by its conjugate correlation so the sum gives the spectral mass.
  let w (h : ZMod p) := conj (C h (ξ h))
  let v (x h : ZMod p) := f (x+h) * ZMod.stdAddChar (x * ξ h)
  let A (x : ZMod p) := ∑ h ∈ U, w h * v x h
  have hS : ((∑ h ∈ U, ‖C h (ξ h)‖ ^ 2 : ℝ) : ℂ) = ∑ x, conj (f x) * A x := by
    simp only [A, mul_sum, Complex.ofReal_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro h _
    rw [Complex.sq_norm, ← Complex.mul_conj]
    simp only [w, hc, v]
    rw [sum_mul]
    apply sum_congr rfl
    intro x _
    ring
  have hpos : 0 ≤ ∑ h ∈ U, ‖C h (ξ h)‖ ^ 2 := by positivity
  have hlin : ∑ h ∈ U, ‖C h (ξ h)‖ ^ 2 ≤ ∑ x, ‖A x‖ := by
    have h := norm_sum_le univ (fun x => conj (f x) * A x)
    rw [← hS, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hpos] at h
    exact h.trans (sum_le_sum fun x _ => by
      simpa [norm_mul] using mul_le_mul_of_nonneg_right (hf x) (norm_nonneg (A x)))
  have hcs := sum_mul_sq_le_sq_mul_sq univ (fun _ : ZMod p => (1:ℝ)) (fun x => ‖A x‖)
  simp only [one_mul, one_pow, sum_const, card_univ, ZMod.card, nsmul_eq_mul, mul_one] at hcs
  have hquad : ((∑ x, ‖A x‖ ^ 2 : ℝ) : ℂ) =
      ∑ h ∈ U, ∑ k ∈ U, (w h * conj (w k)) * ∑ x, v x h * conj (v x k) := by
    simp only [A, Complex.ofReal_sum, square_expand, map_mul, mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro h _
    rw [sum_comm]
    apply sum_congr rfl
    intro k _
    apply sum_congr rfl
    intro x _
    ring
  have hb : ∑ x, ‖A x‖ ^ 2 ≤ (p : ℝ)^2 * ∑ h ∈ U, ∑ k ∈ U, ‖C (h-k) (ξ h-ξ k)‖ := by
    have hpos' : 0 ≤ ∑ x, ‖A x‖ ^ 2 := by positivity
    calc
      _ = ‖((∑ x, ‖A x‖ ^ 2 : ℝ) : ℂ)‖ := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hpos']
      _ ≤ _ := by
        rw [hquad, mul_sum]
        apply (norm_sum_le _ _).trans
        apply sum_le_sum
        intro h _
        rw [mul_sum]
        apply (norm_sum_le _ _).trans
        apply sum_le_sum
        intro k _
        simp only [norm_mul, norm_conj, v, pair_term hc, w]
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        simpa [pow_two] using mul_le_mul (corr_bound hc hf h (ξ h)) (corr_bound hc hf k (ξ k))
          (norm_nonneg _) (Nat.cast_nonneg _)
  calc
    _ ≤ _ := (pow_le_pow_left₀ hpos hlin 2).trans hcs
    _ ≤ _ := mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg p)
    _ = _ := by ring

lemma group_pairs {α β R : Type*} [Fintype β] [DecidableEq β] [Semiring R]
    (s : Finset α) (g : α → β) (v : β → R) :
    (∑ z, ((s.filter fun i => g i = z).card : R) * v z) = ∑ i ∈ s, v (g i) := by
  rw [← sum_fiberwise s g (fun i => v (g i))]
  apply sum_congr rfl
  intro z _
  rw [← nsmul_eq_mul, ← sum_const]
  exact sum_congr rfl fun i hi => congrArg v (mem_filter.mp hi).2.symm

lemma count_pairs {α β : Type*} [Fintype β] [DecidableEq β]
    (s : Finset α) (g : α → β) :
    (∑ z, (s.filter fun i => g i = z).card ^ 2) =
      ((s ×ˢ s).filter fun t => g t.2 = g t.1).card := by
  calc
    _ = ∑ i ∈ s, (s.filter fun j => g j = g i).card := by
      simpa only [pow_two, Nat.cast_id] using group_pairs s g
        (fun z => (s.filter fun i => g i = z).card)
    _ = _ := by
      simp only [card_eq_sum_ones, sum_filter, sum_product]

-- Exchanging the second entries of the pairs turns equal differences into equal sums.
lemma energy_count (U : Finset (ZMod p)) (ξ : ZMod p → ZMod p) :
    let s := U ×ˢ U
    let g := fun t : ZMod p × ZMod p => (t.1-t.2, ξ t.1-ξ t.2)
    (∑ z, (s.filter fun i => g i = z).card ^ 2) =
      ((s ×ˢ s).filter fun t => t.1.1+t.1.2 = t.2.1+t.2.2 ∧
        ξ t.1.1+ξ t.1.2 = ξ t.2.1+ξ t.2.2).card := by
  intro s g
  rw [count_pairs]
  let swap := fun t : (ZMod p × ZMod p) × (ZMod p × ZMod p) =>
    ((t.1.1,t.2.2),(t.2.1,t.1.2))
  apply card_bijective swap ⟨fun _ _ h => congrArg swap h, fun t => ⟨swap t,rfl⟩⟩
  rintro ⟨⟨a,b⟩,c,d⟩
  simp only [s, g, swap, mem_filter, mem_product, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨⟨ha,hb⟩,hc,hd⟩,h,h'⟩
    exact ⟨⟨⟨ha,hd⟩,hc,hb⟩,by linear_combination -h,by linear_combination -h'⟩
  · rintro ⟨⟨⟨ha,hd⟩,hc,hb⟩,h,h'⟩
    exact ⟨⟨⟨ha,hb⟩,hc,hd⟩,by linear_combination -h,by linear_combination -h'⟩

lemma energy_bound (hc : IsCorrelation f C) (hf : ∀ x, ‖f x‖ ≤ 1)
    (ξ : ZMod p → ZMod p) (U : Finset (ZMod p)) :
    (∑ h ∈ U, ‖C h (ξ h)‖ ^ 2) ^ 4 ≤ (p : ℝ) ^ 9 *
      (((U ×ˢ U) ×ˢ (U ×ˢ U)).filter fun t => t.1.1+t.1.2 = t.2.1+t.2.2 ∧
        ξ t.1.1+ξ t.1.2 = ξ t.2.1+ξ t.2.2).card := by
  let s := U ×ˢ U
  let g := fun t : ZMod p × ZMod p => (t.1-t.2, ξ t.1-ξ t.2)
  let n := fun z => ((s.filter fun i => g i = z).card : ℝ)
  let v := fun z : ZMod p × ZMod p => ‖C z.1 z.2‖
  have he : ∑ z, n z ^ 2 = (((U ×ˢ U) ×ˢ (U ×ˢ U)).filter fun t =>
      t.1.1+t.1.2 = t.2.1+t.2.2 ∧ ξ t.1.1+ξ t.1.2 = ξ t.2.1+ξ t.2.2).card := by
    dsimp only [n]
    exact_mod_cast energy_count U ξ
  have hcs := sum_mul_sq_le_sq_mul_sq univ n v
  rw [show (∑ z, n z * v z) = _ from group_pairs s g v, he] at hcs
  have hsum : ∑ i ∈ s, v (g i) = ∑ h ∈ U, ∑ k ∈ U, ‖C (h-k) (ξ h-ξ k)‖ :=
    sum_product _ _ _
  rw [hsum] at hcs
  have h1 := weighted_bound hc hf ξ U
  have h2 := hcs.trans (mul_le_mul_of_nonneg_left (corr_squares hc hf) (Nat.cast_nonneg _))
  calc
    _ = ((∑ h ∈ U, ‖C h (ξ h)‖ ^ 2) ^ 2) ^ 2 := by ring
    _ ≤ _ := pow_le_pow_left₀ (sq_nonneg _) h1 2
    _ = _ := mul_pow _ _ 2
    _ ≤ _ := mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
    _ = _ := by ring

end OMA.DerivativeEnergy

open OMA.DerivativeEnergy Finset

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R3_H2_R2_H1_R3.H3 := by
  classical
  intro p hp f hf g1 ξ η hη hsum
  let F := fun x : ZMod p => (f x : ℂ)
  have hF (x) : ‖F x‖ ≤ 1 := by simpa [F, Real.norm_eq_abs] using hf x
  let C (d r : ZMod p) := ∑ x, (starRingEnd ℂ) (F x) * F (x+d) * ZMod.stdAddChar (x*r)
  have hc : IsCorrelation F C := fun _ _ => rfl
  have hC (h : ZMod p) : C h (ξ h) = ∑ x : ZMod p, ((g1 h x : ℝ) : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I * (((x * ξ h).val : ℕ) : ℂ) / (p : ℂ)) := by
    simp only [C, F, Complex.conj_ofReal, char_exp, g1, Complex.ofReal_mul]
  simp only [← hC] at hsum ⊢
  let U := univ.filter fun h => η / 2 * (p : ℝ)^2 ≤ ‖C h (ξ h)‖ ^ 2
  refine ⟨U, fun h hh => (mem_filter.mp hh).2, ?_⟩
  have hp' : 0 < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hb : ∑ h ∈ Uᶜ, ‖C h (ξ h)‖ ^ 2 ≤ (η/2) * (p : ℝ)^3 := by
    calc
      _ ≤ ∑ _ ∈ Uᶜ, (η/2) * (p : ℝ)^2 := by
        apply sum_le_sum
        intro h hh
        have hnot := mem_compl.mp hh
        simp only [U, mem_filter, mem_univ, true_and, not_le] at hnot
        exact hnot.le
      _ ≤ ∑ _ : ZMod p, (η/2) * (p : ℝ)^2 := by
        apply sum_le_sum_of_subset_of_nonneg (subset_univ _)
        intros
        positivity
      _ = _ := by simp [ZMod.card]; ring
  have hmass : (η/2) * (p : ℝ)^3 ≤ ∑ h ∈ U, ‖C h (ξ h)‖ ^ 2 := by
    rw [← sum_add_sum_compl U] at hsum
    linarith
  apply le_of_mul_le_mul_left (a := (p : ℝ)^9) _ (by positivity)
  calc
    _ = ((η/2) * (p : ℝ)^3)^4 := by ring
    _ ≤ _ := pow_le_pow_left₀ (by positivity) hmass 4
    _ ≤ _ := energy_bound hc hF ξ U
