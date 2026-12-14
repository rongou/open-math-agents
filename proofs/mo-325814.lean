import OMAStatements.S_mo_325814
import Mathlib

-- Credit: @pankajarm
-- Stasheff identity: odd case via the generating-function identity
-- (a+b) beta(a) beta(b) = beta(a+b) (a b + b beta(a) + a beta(b)), beta(w) = w/(e^w-1),
-- evaluated on a polynomial model of iterated brackets; even case by telescoping.

open OMA.S_mo_325814

namespace X325814

theorem bQ_eq (n : ℕ) : bernoulliQ n = bernoulli n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => simp [bernoulliQ]
    | succ n =>
      rw [bernoulliQ]
      have hs := sum_bernoulli (n + 2)
      rw [if_neg (by omega), Finset.sum_range_succ] at hs
      rw [Fin.sum_univ_eq_sum_range (fun k => ((Nat.choose (n + 2) k : ℚ) * bernoulliQ k))]
      rw [Finset.sum_congr rfl (fun k hk => by rw [ih k (by simp at hk; omega)])]
      have hc : ((n + 2).choose (n + 1) : ℚ) = n + 2 := by
        rw [Nat.choose_succ_self_right]; push_cast; ring
      rw [hc] at hs
      have : (n + 2 : ℚ) ≠ 0 := by positivity
      field_simp
      linear_combination (-1 : ℚ) * hs

theorem part1 : bernoulliQ 0 = 1 ∧ bernoulliQ 1 = -1 / 2 ∧ bernoulliQ 2 = 1 / 6 ∧
      bernoulliQ 3 = 0 ∧ bernoulliQ 4 = -1 / 30 ∧
      ∀ k : ℕ, bernoulliQ (2 * k + 3) = 0 := by
  simp only [bQ_eq]
  refine ⟨bernoulli_zero, bernoulli_one, ?_, ?_, ?_, fun k => ?_⟩
  · rw [bernoulli_eq_bernoulli'_of_ne_one (by norm_num), bernoulli'_two]
  · rw [bernoulli_eq_bernoulli'_of_ne_one (by norm_num), bernoulli'_three]
  · rw [bernoulli_eq_bernoulli'_of_ne_one (by norm_num), bernoulli'_four]
  · exact bernoulli_eq_zero_of_odd ⟨k + 1, by ring⟩ (by omega)

section EarlySec
variable {L : Type} [AddCommGroup L] [Module ℝ L] {br : L → L → L}

theorem br_zero (h : isRealLieAlg br) (y : L) : br y 0 = 0 := by
  have := h.2.2.2.1 0 y 0
  simpa using this

theorem adList_zero (h : isRealLieAlg br) (l : List L) : adList br l 0 = 0 := by
  induction l with
  | nil => rfl
  | cons y ys ih => rw [adList, ih, br_zero h]

theorem adList_rep (y : L) (n : ℕ) (X : L) : adList br (List.replicate n y) X = adPow br y n X := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ, adList, ih, adPow]

theorem bernCoeff_odd (k : ℕ) : bernCoeff (2 * k + 3) = 0 := by
  rw [bernCoeff, if_neg (by omega), part1.2.2.2.2.2 k, zero_div]

end EarlySec

theorem part2 (L : Type) [AddCommGroup L] [Module ℝ L] (br : L → L → L) (h : isRealLieAlg br) :
      (∀ x x' : L × L, (ell2_00 br x x').1 = br x.1 x'.1 ∧
        (ell2_00 br x x').2 = br x.2 x'.2) ∧
      (∀ x : L, ell1 (x, x) = 0) ∧
      (∀ x x' : L, ell2_00 br (x, x) (x', x') = (br x x', br x x')) ∧
      (∀ (n : ℕ) (x : L) (ys : Fin n → L), ellHigher br n (x, x) ys = 0) ∧
      (∀ (k : ℕ) (x : L × L) (ys : Fin (2 * k + 3) → L),
        ellHigher br (2 * k + 3) x ys = 0) := by
  refine ⟨fun x x' => ⟨rfl, rfl⟩, fun x => sub_self x, fun x x' => rfl, fun n x ys => ?_,
    fun k x ys => ?_⟩
  · simp only [ellHigher, sub_self, adList_zero h, Finset.sum_const_zero, smul_zero]
  · simp only [ellHigher, bernCoeff_odd, Rat.cast_zero, zero_smul]

theorem part3abc (L : Type) [AddCommGroup L] [Module ℝ L] (br : L → L → L) (h : isRealLieAlg br) :
      (∀ (n : ℕ) (x : L × L) (ys : Fin n → L) (τ : Equiv.Perm (Fin n)),
        ellHigher br n x (fun i => ys (τ i)) = ellHigher br n x ys) ∧
      (∀ (n : ℕ) (x : L × L) (y : L),
        2 ≤ n → ellHigher br n x (fun _ => y) = ellDiag br x y n) ∧
      (∀ x y z : L × L,
        ell2_00 br x (ell2_00 br y z) + ell2_00 br y (ell2_00 br z x) +
          ell2_00 br z (ell2_00 br x y) = 0) := by
  refine ⟨fun n x ys τ => ?_, fun n x y hn => ?_, fun x y z => ?_⟩
  · simp only [ellHigher]
    congr 1
    exact Equiv.sum_comp (Equiv.mulLeft τ) (fun σ => adList br (List.ofFn (fun i => ys (σ i))) (x.2 - x.1))
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
    simp only [ellHigher, ellDiag, List.ofFn_const, adList_rep, Finset.sum_const, Finset.card_univ,
      Fintype.card_perm, Fintype.card_fin]
    rw [bernCoeff, if_neg (by omega), ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
    congr 1
    push_cast
    have : ((k + 2).factorial : ℝ) ≠ 0 := by positivity
    field_simp
  · exact Prod.ext (h.2.2.2.2.2 x.1 y.1 z.1) (h.2.2.2.2.2 x.2 y.2 z.2)


section PolySide
open PowerSeries

abbrev RR := MvPolynomial (Fin 2) ℝ

noncomputable def bet : PowerSeries RR :=
  PowerSeries.mk (fun n => MvPolynomial.C (((bernoulli n / (n.factorial : ℚ)) : ℚ) : ℝ))

theorem bet_eq : bet = PowerSeries.map (algebraMap ℚ RR) (bernoulliPowerSeries ℚ) := by
  ext n
  simp [bet, bernoulliPowerSeries, MvPolynomial.algebraMap_apply]

theorem bet_mul : bet * (exp RR - 1) = X := by
  rw [bet_eq, ← map_exp (algebraMap ℚ RR), ← map_one (PowerSeries.map (algebraMap ℚ RR)),
    ← map_sub, ← map_mul, bernoulliPowerSeries_mul_exp_sub_one, map_X]

theorem resc_bet_mul (a : RR) : rescale a bet * (rescale a (exp RR) - 1) = C a * X := by
  rw [← map_one (rescale a), ← map_sub, ← map_mul, bet_mul, rescale_X]

theorem resc_exp_ne (a : RR) (ha : a ≠ 0) : rescale a (exp RR) - 1 ≠ 0 := by
  intro h
  have := congrArg (coeff 1) h
  simp [coeff_rescale, coeff_exp] at this
  exact ha this

theorem key_id (a b : RR) (ha : a ≠ 0) (hb : b ≠ 0) (hab : a + b ≠ 0) :
    C (a + b) * rescale a bet * rescale b bet =
      rescale (a + b) bet * (C (a * b) * X + C b * rescale a bet + C a * rescale b bet) := by
  have hs := resc_bet_mul a
  have ht := resc_bet_mul b
  have hx := resc_bet_mul (a + b)
  have hE := exp_mul_exp_eq_exp_add a b
  have hne : (rescale a (exp RR) - 1) * (rescale b (exp RR) - 1) * (rescale (a + b) (exp RR) - 1) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (resc_exp_ne a ha) (resc_exp_ne b hb)) (resc_exp_ne _ hab)
  apply mul_right_cancel₀ hne
  rw [map_add, map_mul]
  rw [map_add] at hx
  set p := rescale a (exp RR)
  set q := rescale b (exp RR)
  set r := rescale (a + b) (exp RR)
  set A := rescale a bet
  set B := rescale b bet
  set Cc := rescale (a + b) bet
  linear_combination ((C a + C b) * B * (q - 1) * (r - 1) - (C a + C b) * X * C b * (q - 1)) * hs
    + ((C a + C b) * C a * X * (r - 1) - (C a + C b) * X * C a * (p - 1)) * ht
    - (C a * C b * X * (p - 1) * (q - 1) + C b * A * (p - 1) * (q - 1) + C a * B * (q - 1) * (p - 1)) * hx
    - (C a + C b) * C a * C b * X * X * hE


theorem G_id (a b : RR) (ha : a ≠ 0) (hb : b ≠ 0) (hab : a + b ≠ 0) :
    C b * rescale a bet * rescale (a + b) bet + C a * rescale b bet * rescale (a + b) bet
      - C b * rescale a bet * rescale b bet - C a * rescale b bet * rescale a bet =
      -(C (a * b) * X * rescale (a + b) bet) := by
  have key := key_id a b ha hb hab
  rw [map_add] at key
  linear_combination (-1 : RR⟦X⟧) * key

theorem coeff_prod (a b : RR) (N : ℕ) :
    (N.factorial : RR) * coeff N (rescale a bet * rescale b bet) =
      ∑ k ∈ Finset.range (N + 1), MvPolynomial.C
        (((N.choose k * bernoulli k * bernoulli (N - k) : ℚ)) : ℝ) * a ^ k * b ^ (N - k) := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun k hk => ?_)
  have hk' : k ≤ N := by simp at hk; omega
  simp only [coeff_rescale, bet, coeff_mk]
  have hq : (N.factorial : ℚ) * (bernoulli k / (k.factorial : ℚ)) *
      (bernoulli (N - k) / ((N - k).factorial : ℚ)) = N.choose k * bernoulli k * bernoulli (N - k) := by
    have h1 := Nat.choose_mul_factorial_mul_factorial hk'
    have h2 : (k.factorial : ℚ) ≠ 0 := by positivity
    have h3 : ((N - k).factorial : ℚ) ≠ 0 := by positivity
    rw [← h1]; push_cast; field_simp
  rw [← hq, show ((N.factorial : ℕ) : RR) = MvPolynomial.C ((N.factorial : ℚ) : ℝ) by simp]
  push_cast
  simp only [map_mul]
  ring

noncomputable def gpoly (m k : ℕ) : RR :=
  ∑ j ∈ Finset.range (m - k + 1), (MvPolynomial.X 0 + MvPolynomial.X 1) ^ j *
    (MvPolynomial.X 0 ^ k * MvPolynomial.X 1 ^ (m - k - j) +
      MvPolynomial.X 0 ^ (m - k - j) * MvPolynomial.X 1 ^ k)

noncomputable def gam (m k : ℕ) : ℝ :=
  ((m.choose k * bernoulli k * bernoulli (m + 1 - k) / ((m + 1 - k : ℕ) : ℚ) : ℚ) : ℝ)

theorem Q_zero (m : ℕ) (hm : bernoulli m = 0) :
    ∑ k ∈ Finset.range (m + 1), MvPolynomial.C (gam m k) * gpoly m k = 0 := by
  set s : RR := MvPolynomial.X 0 with hsdef
  set t : RR := MvPolynomial.X 1 with htdef
  have hs : s ≠ 0 := MvPolynomial.X_ne_zero _
  have ht : t ≠ 0 := MvPolynomial.X_ne_zero _
  have hst : s + t ≠ 0 := by
    intro h
    have := congrArg (MvPolynomial.coeff (Finsupp.single 0 1)) h
    simp [hsdef, htdef, MvPolynomial.coeff_X, Finsupp.single_eq_single_iff] at this
  have hg : ∀ k ≤ m, s * t * gpoly m k = t * s ^ k * ((s + t) ^ (m + 1 - k) - t ^ (m + 1 - k)) +
      s * t ^ k * ((s + t) ^ (m + 1 - k) - s ^ (m + 1 - k)) := by
    intro k hk
    have g1 := geom_sum₂_mul (s + t) t (m + 1 - k)
    have g2 := geom_sum₂_mul (s + t) s (m + 1 - k)
    have e : gpoly m k = s ^ k * (∑ j ∈ Finset.range (m + 1 - k), (s + t) ^ j * t ^ (m + 1 - k - 1 - j)) +
        t ^ k * (∑ j ∈ Finset.range (m + 1 - k), (s + t) ^ j * s ^ (m + 1 - k - 1 - j)) := by
      unfold gpoly
      rw [show m - k + 1 = m + 1 - k by omega, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun j hj => ?_)
      rw [show m + 1 - k - 1 - j = m - k - j by omega]
      ring
    rw [e]
    linear_combination (t * s ^ k) * g1 + (s * t ^ k) * g2
  have hgam : ∀ k ≤ m, ((m + 1 : ℕ) : ℝ) * gam m k =
      ((((m + 1).choose k * bernoulli k * bernoulli (m + 1 - k) : ℚ)) : ℝ) := by
    intro k hk
    have hc : ((m.choose k : ℕ) : ℚ) * ((m + 1 : ℕ) : ℚ) = ((m + 1).choose k : ℕ) * ((m + 1 - k : ℕ) : ℚ) := by
      exact_mod_cast Nat.choose_mul_succ_eq m k
    have hne : ((m + 1 - k : ℕ) : ℚ) ≠ 0 := by
      have : 0 < m + 1 - k := by omega
      positivity
    unfold gam
    rw [← Rat.cast_natCast, ← Rat.cast_mul]
    congr 1
    field_simp
    linear_combination (bernoulli k * bernoulli (m + 1 - k)) * hc
  suffices h : ((m + 1 : ℕ) : RR) * (s * t) *
      ∑ k ∈ Finset.range (m + 1), MvPolynomial.C (gam m k) * gpoly m k = 0 by
    have hN : ((m + 1 : ℕ) : RR) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rcases mul_eq_zero.mp h with h | h
    · exact absurd h (mul_ne_zero hN (mul_ne_zero hs ht))
    · exact h
  set Bs := rescale s bet
  set Bt := rescale t bet
  set Bx := rescale (s + t) bet
  have hG := G_id s t hs ht hst
  have hR : coeff (m + 1) (C (s * t) * X * Bx) = 0 := by
    rw [mul_assoc, coeff_C_mul, coeff_succ_X_mul]
    simp [Bx, coeff_rescale, bet, hm]
  have hc := congrArg (coeff (m + 1)) hG
  rw [map_neg, hR, neg_zero, map_sub, map_sub, map_add, mul_assoc, mul_assoc, mul_assoc, mul_assoc,
    coeff_C_mul, coeff_C_mul, coeff_C_mul, coeff_C_mul] at hc
  have e1 := coeff_prod s (s + t) (m + 1)
  have e2 := coeff_prod t (s + t) (m + 1)
  have e3 := coeff_prod s t (m + 1)
  have e4 := coeff_prod t s (m + 1)
  calc ((m + 1 : ℕ) : RR) * (s * t) *
        ∑ k ∈ Finset.range (m + 1), MvPolynomial.C (gam m k) * gpoly m k
      = ∑ k ∈ Finset.range (m + 1), MvPolynomial.C
          ((((m + 1).choose k * bernoulli k * bernoulli (m + 1 - k) : ℚ)) : ℝ) *
          (t * s ^ k * ((s + t) ^ (m + 1 - k) - t ^ (m + 1 - k)) +
            s * t ^ k * ((s + t) ^ (m + 1 - k) - s ^ (m + 1 - k))) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun k hk => ?_)
        have hk' : k ≤ m := by simp at hk; omega
        rw [← hgam k hk', ← hg k hk', map_mul, map_natCast]
        ring
    _ = ∑ k ∈ Finset.range (m + 1 + 1), MvPolynomial.C
          ((((m + 1).choose k * bernoulli k * bernoulli (m + 1 - k) : ℚ)) : ℝ) *
          (t * s ^ k * ((s + t) ^ (m + 1 - k) - t ^ (m + 1 - k)) +
            s * t ^ k * ((s + t) ^ (m + 1 - k) - s ^ (m + 1 - k))) := by
        rw [Finset.sum_range_succ _ (m + 1)]
        simp
    _ = t * ((m + 1).factorial * coeff (m + 1) (Bs * Bx)) - t * ((m + 1).factorial * coeff (m + 1) (Bs * Bt))
        + s * ((m + 1).factorial * coeff (m + 1) (Bt * Bx))
        - s * ((m + 1).factorial * coeff (m + 1) (Bt * Bs)) := by
        rw [e1, e2, e3, e4]
        simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun k hk => ?_)
        ring
    _ = 0 := by
        linear_combination ((m + 1).factorial : RR) * hc

end PolySide

section LieSide

variable {L : Type} [AddCommGroup L] [Module ℝ L] {br : L → L → L}

def brL (h : isRealLieAlg br) : L →ₗ[ℝ] L →ₗ[ℝ] L :=
  LinearMap.mk₂ ℝ br h.1 h.2.2.1 h.2.1 h.2.2.2.1

theorem brL_apply (h : isRealLieAlg br) (a b : L) : brL h a b = br a b := rfl

theorem adPow_eq (h : isRealLieAlg br) (y : L) (j : ℕ) (v : L) :
    adPow br y j v = ((brL h y) ^ j) v := by
  induction j with
  | zero => rfl
  | succ j ih => rw [adPow, ih, pow_succ', Module.End.mul_apply]; rfl

theorem adPow_add (h : isRealLieAlg br) (y : L) (j : ℕ) (a b : L) :
    adPow br y j (a + b) = adPow br y j a + adPow br y j b := by
  simp only [adPow_eq h, map_add]

theorem adPow_sub (h : isRealLieAlg br) (y : L) (j : ℕ) (a b : L) :
    adPow br y j (a - b) = adPow br y j a - adPow br y j b := by
  simp only [adPow_eq h, map_sub]

theorem adPow_smul (h : isRealLieAlg br) (y : L) (j : ℕ) (c : ℝ) (a : L) :
    adPow br y j (c • a) = c • adPow br y j a := by
  simp only [adPow_eq h, map_smul]

theorem adPow_neg (h : isRealLieAlg br) (y : L) (j : ℕ) (a : L) :
    adPow br y j (-a) = -adPow br y j a := by
  simp only [adPow_eq h, map_neg]

theorem adPow_zero' (h : isRealLieAlg br) (y : L) (j : ℕ) : adPow br y j 0 = 0 := by
  simp only [adPow_eq h, map_zero]

theorem adPow_sum (h : isRealLieAlg br) (y : L) (j : ℕ) (s : Finset ℕ) (f : ℕ → L) :
    adPow br y j (∑ i ∈ s, f i) = ∑ i ∈ s, adPow br y j (f i) := by
  simp only [adPow_eq h, map_sum]

theorem br_smul_l (h : isRealLieAlg br) (c : ℝ) (a b : L) : br (c • a) b = c • br a b := h.2.2.1 c a b
theorem br_smul_r (h : isRealLieAlg br) (c : ℝ) (a b : L) : br a (c • b) = c • br a b := h.2.2.2.1 c a b

theorem br_neg_l (h : isRealLieAlg br) (a b : L) : br (-a) b = -br a b := by
  rw [← neg_one_smul ℝ a, br_smul_l h, neg_one_smul]

theorem br_neg_r (h : isRealLieAlg br) (a b : L) : br a (-b) = -br a b := by
  rw [← neg_one_smul ℝ b, br_smul_r h, neg_one_smul]

theorem br_zero_l (h : isRealLieAlg br) (b : L) : br 0 b = 0 := by
  have := br_smul_l h 0 0 b
  simpa using this

theorem br_zero_r (h : isRealLieAlg br) (b : L) : br b 0 = 0 := by
  have := br_smul_r h 0 b 0
  simpa using this

theorem br_sum_r (h : isRealLieAlg br) (a : L) (s : Finset ℕ) (f : ℕ → L) :
    br a (∑ i ∈ s, f i) = ∑ i ∈ s, br a (f i) := by
  rw [← brL_apply h, map_sum]; rfl

theorem br_sub_r (h : isRealLieAlg br) (a b c : L) : br a (b - c) = br a b - br a c := by
  rw [← brL_apply h, map_sub]; rfl

theorem br_anti (h : isRealLieAlg br) (a b : L) : br a b = -br b a := by
  have := h.2.2.2.2.1 (a + b)
  rw [h.1, h.2.1, h.2.1, h.2.2.2.2.1 a, h.2.2.2.2.1 b, zero_add, add_zero] at this
  exact eq_neg_of_add_eq_zero_left this

theorem br_deriv (h : isRealLieAlg br) (y a b : L) :
    br y (br a b) = br (br y a) b + br a (br y b) := by
  have J := h.2.2.2.2.2 y a b
  rw [br_anti h b y, br_neg_r h, br_anti h b (br y a)] at J
  linear_combination (norm := module) J

theorem tele (h : isRealLieAlg br) (y p w : L) (m : ℕ) :
    adPow br y (m + 1) (br p w) - br p (adPow br y (m + 1) w) =
      ∑ j ∈ Finset.range (m + 1), adPow br y j (br (br y p) (adPow br y (m - j) w)) := by
  induction m with
  | zero =>
    rw [Finset.sum_range_one]
    simp only [adPow, Nat.sub_zero]
    rw [br_deriv h]; abel
  | succ m ih =>
    rw [Finset.sum_range_succ']
    have e : ∀ j ∈ Finset.range (m + 1), adPow br y (j + 1) (br (br y p) (adPow br y (m + 1 - (j + 1)) w)) =
        br y (adPow br y j (br (br y p) (adPow br y (m - j) w))) := by
      intro j hj
      rw [show m + 1 - (j + 1) = m - j by omega]; rfl
    rw [Finset.sum_congr rfl e, ← br_sum_r h, ← ih]
    simp only [adPow, Nat.sub_zero]
    rw [br_sub_r h, br_deriv h y p (br y (adPow br y m w))]
    abel


noncomputable def Phi (br : L → L → L) (y p q : L) : RR →ₗ[ℝ] L :=
  (MvPolynomial.basisMonomials (Fin 2) ℝ).constr ℝ
    (fun e : Fin 2 →₀ ℕ => br (adPow br y (e 0) p) (adPow br y (e 1) q))

theorem Phi_monomial (y p q : L) (e : Fin 2 →₀ ℕ) (c : ℝ) :
    Phi br y p q (MvPolynomial.monomial e c) =
      c • br (adPow br y (e 0) p) (adPow br y (e 1) q) := by
  rw [show MvPolynomial.monomial e c = c • (MvPolynomial.basisMonomials (Fin 2) ℝ) e by
    simp [MvPolynomial.smul_monomial], map_smul, Phi, Module.Basis.constr_basis]

theorem Phi_xmul (h : isRealLieAlg br) (y p q : L) (f : RR) :
    Phi br y p q ((MvPolynomial.X 0 + MvPolynomial.X 1) * f) = br y (Phi br y p q f) := by
  induction f using MvPolynomial.induction_on' with
  | monomial e c =>
    rw [add_mul, MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul,
      MvPolynomial.monomial_mul, map_add, Phi_monomial, Phi_monomial, Phi_monomial]
    simp only [Finsupp.add_apply, Finsupp.single_apply, one_mul]
    simp only [Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero, zero_add]
    have hs : ∀ n v, adPow br y (n + 1) v = br y (adPow br y n v) := fun _ _ => rfl
    rw [add_comm 1 (e 0), add_comm 1 (e 1), hs, hs, br_smul_r h,
      br_deriv h y (adPow br y (e 0) p) (adPow br y (e 1) q), smul_add]
  | add f g hf hg => rw [mul_add, map_add, map_add, hf, hg, h.2.1]

theorem Phi_pow (h : isRealLieAlg br) (y p q : L) (j : ℕ) (f : RR) :
    Phi br y p q ((MvPolynomial.X 0 + MvPolynomial.X 1) ^ j * f) =
      adPow br y j (Phi br y p q f) := by
  induction j with
  | zero => rw [pow_zero, one_mul]; rfl
  | succ j ih => rw [pow_succ', mul_assoc, Phi_xmul h, ih]; rfl

theorem Phi_st (y p q : L) (a b : ℕ) :
    Phi br y p q (MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ b) =
      br (adPow br y a p) (adPow br y b q) := by
  rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul,
    Phi_monomial]
  simp

theorem Phi_C (y p q : L) (c : ℝ) (f : RR) :
    Phi br y p q (MvPolynomial.C c * f) = c • Phi br y p q f := by
  rw [MvPolynomial.C_mul', map_smul]

theorem Phi_gpoly (h : isRealLieAlg br) (y p q : L) (m k : ℕ) :
    Phi br y p q (gpoly m k) = ∑ j ∈ Finset.range (m - k + 1),
      (adPow br y j (br (adPow br y k p) (adPow br y (m - k - j) q)) +
        adPow br y j (br (adPow br y (m - k - j) p) (adPow br y k q))) := by
  unfold gpoly
  rw [map_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [Phi_pow h, map_add, Phi_st, Phi_st, adPow_add h]

theorem ellInsert_pos (h : isRealLieAlg br) (x : L × L) (z y : L) (p : ℕ) (hp : 1 ≤ p) :
    ellInsert br x z y p = (((bernoulli (p + 1) / ((p + 1 : ℕ) : ℚ)) : ℚ) : ℝ) •
      ∑ j ∈ Finset.range (p + 1), adPow br y j (br z (adPow br y (p - j) (x.2 - x.1))) := by
  obtain ⟨r, rfl⟩ : ∃ r, p = r + 1 := ⟨p - 1, by omega⟩
  show (((bernCoeff (r + 2) * ((r + 1).factorial : ℚ)) : ℚ) : ℝ) • _ = _
  congr 2
  rw [bernCoeff, if_neg (by omega), bQ_eq, show r + 2 = (r + 1) + 1 from rfl, Nat.factorial_succ (r + 1)]
  have : ((r + 1).factorial : ℚ) ≠ 0 := by positivity
  push_cast
  field_simp

theorem ellDiag_gen (x : L × L) (y : L) (k : ℕ) (hk : k ≠ 1) :
    ellDiag br x y k = ((bernoulli k : ℚ) : ℝ) • adPow br y k (x.2 - x.1) := by
  match k, hk with
  | 0, _ => simp [ellDiag, ell1, adPow]
  | k + 2, _ => simp only [ellDiag, bQ_eq]

theorem term_gen (h : isRealLieAlg br) (x x' : L × L) (y : L) (m k : ℕ) (hk : k < m) (hk1 : k ≠ 1) :
    ((m.choose k : ℕ) : ℝ) • (ellInsert br x' (ellDiag br x y k) y (m - k) -
      ellInsert br x (ellDiag br x' y k) y (m - k)) =
      gam m k • Phi br y (x.2 - x.1) (x'.2 - x'.1) (gpoly m k) := by
  rw [ellDiag_gen x y k hk1, ellDiag_gen x' y k hk1, ellInsert_pos h _ _ _ _ (by omega),
    ellInsert_pos h _ _ _ _ (by omega), Phi_gpoly h]
  rw [show m - k + 1 = m + 1 - k by omega]
  simp only [br_smul_l h, adPow_smul h]
  have hneg : ∀ j, adPow br y j (br (adPow br y k (x'.2 - x'.1)) (adPow br y (m - k - j) (x.2 - x.1))) =
      -adPow br y j (br (adPow br y (m - k - j) (x.2 - x.1)) (adPow br y k (x'.2 - x'.1))) := by
    intro j; rw [br_anti h, adPow_neg h]
  simp only [hneg, ← Finset.smul_sum, Finset.sum_neg_distrib, Finset.sum_add_distrib]
  unfold gam
  push_cast
  module

theorem expand1 (h : isRealLieAlg br) (x x' : L × L) :
    br (x.1 + x.2) (x'.2 - x'.1) - br (x'.1 + x'.2) (x.2 - x.1) =
      (2 : ℝ) • (br x.2 x'.2 - br x.1 x'.1) := by
  simp only [← brL_apply h, map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply]
  have a1 : brL h x'.1 x.2 = -brL h x.2 x'.1 := br_anti h _ _
  have a2 : brL h x'.1 x.1 = -brL h x.1 x'.1 := br_anti h _ _
  have a3 : brL h x'.2 x.2 = -brL h x.2 x'.2 := br_anti h _ _
  have a4 : brL h x'.2 x.1 = -brL h x.1 x'.2 := br_anti h _ _
  rw [a1, a2, a3, a4]
  module

theorem expand2 (h : isRealLieAlg br) (x x' : L × L) :
    br (x.2 - x.1) (x'.2 - x'.1) + br (x.1 + x.2) (x'.1 + x'.2) =
      (2 : ℝ) • (br x.1 x'.1 + br x.2 x'.2) := by
  simp only [← brL_apply h, map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply]
  module


theorem stash_odd (h : isRealLieAlg br) (m : ℕ) (hm : bernoulli m = 0) (hm2 : 2 ≤ m)
    (x x' : L × L) (y : L) :
    ellDiag br (ell2_00 br x x') y m +
      (Finset.range (m + 1)).sum (fun k =>
        ((Nat.choose m k : ℕ) : ℝ) •
          (ellInsert br x' (ellDiag br x y k) y (m - k) -
            ellInsert br x (ellDiag br x' y k) y (m - k))) = 0 := by
  rw [ellDiag_gen _ _ _ (by omega), hm, Rat.cast_zero, zero_smul, zero_add]
  have hterm : ∀ k ∈ Finset.range (m + 1), ((Nat.choose m k : ℕ) : ℝ) •
      (ellInsert br x' (ellDiag br x y k) y (m - k) - ellInsert br x (ellDiag br x' y k) y (m - k)) =
      gam m k • Phi br y (x.2 - x.1) (x'.2 - x'.1) (gpoly m k) := by
    intro k hk
    have hk' : k ≤ m := by simp at hk; omega
    by_cases h1 : k = 1
    · subst h1
      rw [ellInsert_pos h _ _ _ _ (by omega), ellInsert_pos h _ _ _ _ (by omega),
        show m - 1 + 1 = m by omega, hm]
      simp [gam, hm]
    by_cases h2 : k = m
    · subst h2
      rw [Nat.sub_self, ellDiag_gen _ _ _ h1, ellDiag_gen _ _ _ h1, hm]
      simp [ellInsert, ell2_01, gam, hm, br_zero_r h, adPow_zero' h]
    exact term_gen h x x' y m k (by omega) h1
  rw [Finset.sum_congr rfl hterm]
  have hQ := congrArg (Phi br y (x.2 - x.1) (x'.2 - x'.1)) (Q_zero m hm)
  rw [map_sum, map_zero] at hQ
  simpa only [Phi_C] using hQ

theorem stash_zero (h : isRealLieAlg br) (x x' : L × L) (y : L) :
    ellDiag br (ell2_00 br x x') y 0 +
      (Finset.range (0 + 1)).sum (fun k =>
        ((Nat.choose 0 k : ℕ) : ℝ) •
          (ellInsert br x' (ellDiag br x y k) y (0 - k) -
            ellInsert br x (ellDiag br x' y k) y (0 - k))) = 0 := by
  rw [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  simp only [Nat.choose_self, Nat.sub_self, ellDiag, ellInsert, ell1, ell2_00,
    ell2_01, Nat.cast_one, one_smul]
  linear_combination (norm := module) (-(1/2 : ℝ)) • expand1 h x x'


theorem bernCoeff_two : bernCoeff 2 = 1 / 12 := by
  rw [bernCoeff, if_neg (by norm_num), part1.2.2.1]; norm_num [Nat.factorial]

theorem stash_one (h : isRealLieAlg br) (x x' : L × L) (y : L) :
    ellDiag br (ell2_00 br x x') y 1 +
      (Finset.range (1 + 1)).sum (fun k =>
        ((Nat.choose 1 k : ℕ) : ℝ) •
          (ellInsert br x' (ellDiag br x y k) y (1 - k) -
            ellInsert br x (ellDiag br x' y k) y (1 - k))) = 0 := by
  rw [Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.choose_self, Nat.choose_zero_right, Nat.sub_self, Nat.sub_zero, ellDiag, ellInsert, ell1,
    ell2_00, ell2_01, Nat.cast_one, one_smul, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    adPow, bernCoeff_two, br_smul_l h, br_smul_r h, adPow_smul h]
  norm_num
  set u := x.2 - x.1
  set u' := x'.2 - x'.1
  set s := x.1 + x.2
  set s' := x'.1 + x'.2
  have r1 : br u' (br y u) = br u (br y u') - br y (br u u') := by
    have a := br_anti h u' (br y u)
    have d := br_deriv h y u u'
    linear_combination (norm := module) a + d
  have r2 : br y (br u' u) = -br y (br u u') := by rw [br_anti h u' u, br_neg_r h]
  have r3 : br s' (br s y) = br (br y s) s' := by
    rw [br_anti h s y, br_neg_r h, br_anti h s' (br y s), neg_neg]
  have r4 : br s (br s' y) = -br s (br y s') := by rw [br_anti h s' y, br_neg_r h]
  have r5 := br_deriv h y s s'
  have r6 : br (br x.1 x'.1 + br x.2 x'.2) y = -(1/2 : ℝ) • (br y (br u u') + br y (br s s')) := by
    have e2 := expand2 h x x'
    have : br y (br u u') + br y (br s s') = (2 : ℝ) • br y (br x.1 x'.1 + br x.2 x'.2) := by
      rw [← h.2.1, e2, br_smul_r h]
    rw [br_anti h _ y]
    linear_combination (norm := module) (1/2 : ℝ) • this
  linear_combination (norm := module) (1/2 : ℝ) • r6 - (1/12 : ℝ) • r1 - (1/12 : ℝ) • r2
    + (1/4 : ℝ) • r3 - (1/4 : ℝ) • r4 - (1/4 : ℝ) • r5


theorem gam_zero_even (n k : ℕ) (hn : Even n) (hk : k < n + 2) (hk1 : k ≠ 1) : gam (n + 2) k = 0 := by
  have hp : bernoulli k * bernoulli (n + 2 + 1 - k) = 0 := by
    rcases Nat.even_or_odd k with ke | ko
    · obtain ⟨a, rfl⟩ := hn
      obtain ⟨b, rfl⟩ := ke
      rw [bernoulli_eq_zero_of_odd (n := a + a + 2 + 1 - (b + b)) ⟨a - b + 1, by omega⟩ (by omega),
        mul_zero]
    · have : 1 < k := by obtain ⟨b, rfl⟩ := ko; omega
      rw [bernoulli_eq_zero_of_odd ko this, zero_mul]
  unfold gam
  rw [mul_assoc (((n + 2).choose k : ℕ) : ℚ), hp]
  simp

theorem stash_even (h : isRealLieAlg br) (n : ℕ) (hn : Even n) (x x' : L × L) (y : L) :
    ellDiag br (ell2_00 br x x') y (n + 2) +
      (Finset.range (n + 2 + 1)).sum (fun k =>
        ((Nat.choose (n + 2) k : ℕ) : ℝ) •
          (ellInsert br x' (ellDiag br x y k) y (n + 2 - k) -
            ellInsert br x (ellDiag br x' y k) y (n + 2 - k))) = 0 := by
  have hz : ∀ k ∈ Finset.range (n + 2 + 1), k ≠ 1 ∧ k ≠ n + 2 →
      ((Nat.choose (n + 2) k : ℕ) : ℝ) • (ellInsert br x' (ellDiag br x y k) y (n + 2 - k) -
        ellInsert br x (ellDiag br x' y k) y (n + 2 - k)) = 0 := by
    intro k hk hk2
    have hk' : k < n + 2 := by simp at hk; omega
    rw [term_gen h x x' y (n + 2) k hk' hk2.1, gam_zero_even n k hn hk' hk2.1, zero_smul]
  rw [Finset.sum_eq_add_of_mem 1 (n + 2) (by simp) (by simp) (by omega) hz]
  rw [show n + 2 - 1 = n + 1 by omega, Nat.sub_self, Nat.choose_self]
  have hT : ∀ a w : L, ∑ j ∈ Finset.range (n + 2),
      adPow br y j (br ((1/2 : ℝ) • br a y) (adPow br y (n + 1 - j) w)) =
      -(1/2 : ℝ) • (adPow br y (n + 2) (br a w) - br a (adPow br y (n + 2) w)) := by
    intro a w
    have t := tele h y a w (n + 1)
    rw [show n + 1 + 1 = n + 2 from rfl] at t
    rw [t, Finset.smul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [br_smul_l h, br_anti h a y, br_neg_l h, adPow_smul h, adPow_neg h, smul_neg, neg_smul]
  simp only [ellDiag, ellInsert, ell2_01, ell2_00, Nat.cast_one, one_smul]
  rw [hT, hT]
  have hq : ((n + 2 : ℕ) : ℚ) * (bernCoeff (n + 2) * ((n + 1).factorial : ℚ)) = bernoulliQ (n + 2) := by
    have hf : ((n + 2).factorial : ℚ) = (n + 2 : ℕ) * (n + 1).factorial := by
      rw [show n + 2 = (n + 1) + 1 from rfl, Nat.factorial_succ]; push_cast; ring
    have : ((n + 1).factorial : ℚ) ≠ 0 := by positivity
    have : ((n + 2 : ℕ) : ℚ) ≠ 0 := by positivity
    rw [bernCoeff, if_neg (by omega), hf]
    field_simp
  have hcoef : (((n + 2).choose 1 : ℕ) : ℝ) * (((bernCoeff (n + 2) * ((n + 1).factorial : ℚ)) : ℚ) : ℝ)
      = ((bernoulliQ (n + 2) : ℚ) : ℝ) := by
    rw [Nat.choose_one_right]; exact_mod_cast hq
  rw [← smul_sub, smul_smul, hcoef]
  have hE2 : adPow br y (n + 2) (br (x.1 + x.2) (x'.2 - x'.1)) -
      adPow br y (n + 2) (br (x'.1 + x'.2) (x.2 - x.1)) =
      (2 : ℝ) • adPow br y (n + 2) (br x.2 x'.2 - br x.1 x'.1) := by
    rw [← adPow_sub h, expand1 h, adPow_smul h]
  simp only [br_smul_r h]
  linear_combination (norm := module) (-(((bernoulliQ (n + 2) : ℚ) : ℝ) / 2)) • hE2

end LieSide

theorem stash_all {L : Type} [AddCommGroup L] [Module ℝ L] {br : L → L → L} (h : isRealLieAlg br)
    (m : ℕ) (x x' : L × L) (y : L) :
    ellDiag br (ell2_00 br x x') y m +
      (Finset.range (m + 1)).sum (fun k =>
        ((Nat.choose m k : ℕ) : ℝ) •
          (ellInsert br x' (ellDiag br x y k) y (m - k) -
            ellInsert br x (ellDiag br x' y k) y (m - k))) = 0 := by
  rcases m with _ | _ | n
  · exact stash_zero h x x' y
  · exact stash_one h x x' y
  · rcases Nat.even_or_odd n with he | ho
    · exact stash_even h n he x x' y
    · have hb : bernoulli (n + 2) = 0 :=
        bernoulli_eq_zero_of_odd (by obtain ⟨c, rfl⟩ := ho; exact ⟨c + 1, by omega⟩) (by omega)
      exact stash_odd h (n + 2) hb (by omega) x x' y

end X325814

theorem OMA.solution : type_of% @OMA.S_mo_325814.main :=
  ⟨X325814.part1, X325814.part2, fun L _ _ br h =>
    ⟨(X325814.part3abc L br h).1, (X325814.part3abc L br h).2.1, (X325814.part3abc L br h).2.2,
      fun m x x' y => X325814.stash_all h m x x' y⟩⟩
