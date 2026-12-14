import OMAStatements.S_mo_142561
import Mathlib

namespace OMA.W238

open OMA.S_mo_142561 Filter Topology

lemma prodLemma {R : Type} [CommSemiring R] {n : ℕ} (f : Fin n → Bool → Bool → R) :
    (∑ x : Signs n, ∑ z : Signs n, ∏ i, f i (x i) (z i)) = ∏ i, ∑ a, ∑ b, f i a b := by
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [Fintype.prod_sum]

lemma prodLemma1 {R : Type} [CommSemiring R] {n : ℕ} (f : Fin n → Bool → R) :
    (∑ z : Signs n, ∏ i, f i (z i)) = ∏ i, ∑ b, f i b := by
  rw [Fintype.prod_sum]

lemma shiftSum {R : Type} [AddCommMonoid R] {m : ℕ} (F : Signs (m + 1) → R) (k : Fin (m + 1)) :
    (∑ y : Signs (m + 1), F (fun i => y (i + k))) = ∑ y, F y := by
  apply Fintype.sum_equiv ((Equiv.addRight k).symm.arrowCongr (Equiv.refl Bool))
  intro y
  rfl

noncomputable def q (c : ℝ) {n : ℕ} (x z : Signs n) : ℝ :=
  ∏ i : Fin n, ((1 + c * signValue (x i) * signValue (z i)) / 4)

noncomputable def Pm (c : ℝ) (m : ℕ) : RowLaw (m + 1) := fun x y =>
  (1 / ((m + 1 : ℕ) : ℝ)) * ∑ k : Fin (m + 1), q c x (fun i => y (i + k))

noncomputable def P (c : ℝ) : Laws := fun n => match n with
  | 0 => fun _ _ => 0
  | m + 1 => Pm c m

lemma q_nonneg {c : ℝ} (h0 : 0 ≤ c) (h1 : c ≤ 1) {n : ℕ} (x z : Signs n) : 0 ≤ q c x z := by
  unfold q
  apply Finset.prod_nonneg
  intro i _
  cases x i <;> cases z i <;> simp [signValue] <;> linarith

lemma q_sum_right (c : ℝ) {n : ℕ} (x : Signs n) : (∑ z : Signs n, q c x z) = (1 / 2 : ℝ) ^ n := by
  unfold q
  rw [prodLemma1 (fun i b => (1 + c * signValue (x i) * signValue b) / 4)]
  have : ∀ i : Fin n, (∑ b : Bool, (1 + c * signValue (x i) * signValue b) / 4) = 1 / 2 := by
    intro i; cases x i <;> simp [signValue] <;> ring
  rw [Finset.prod_congr rfl (fun i _ => this i)]; simp

lemma q_sum_left (c : ℝ) {n : ℕ} (z : Signs n) : (∑ x : Signs n, q c x z) = (1 / 2 : ℝ) ^ n := by
  unfold q
  rw [prodLemma1 (fun i a => (1 + c * signValue a * signValue (z i)) / 4)]
  have : ∀ i : Fin n, (∑ a : Bool, (1 + c * signValue a * signValue (z i)) / 4) = 1 / 2 := by
    intro i; cases z i <;> simp [signValue] <;> ring
  rw [Finset.prod_congr rfl (fun i _ => this i)]; simp

lemma q_cov (c : ℝ) {n : ℕ} (i l : Fin n) :
    (∑ x : Signs n, ∑ z : Signs n, q c x z * signValue (x i) * signValue (z l)) =
      if i = l then c else 0 := by
  have key : ∀ x z : Signs n, q c x z * signValue (x i) * signValue (z l) =
      ∏ m, ((1 + c * signValue (x m) * signValue (z m)) / 4 *
        (if m = i then signValue (x m) else 1) * (if m = l then signValue (z m) else 1)) := by
    intro x z
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_ite_eq',
      Finset.prod_ite_eq']
    simp [q]
  simp_rw [key]
  rw [prodLemma (fun m a b => (1 + c * signValue a * signValue b) / 4 *
        (if m = i then signValue a else 1) * (if m = l then signValue b else 1))]
  have fac : ∀ m : Fin n, (∑ a : Bool, ∑ b : Bool, (1 + c * signValue a * signValue b) / 4 *
        (if m = i then signValue a else 1) * (if m = l then signValue b else 1)) =
      if m = i then (if m = l then c else 0) else (if m = l then 0 else 1) := by
    intro m
    by_cases hi : m = i <;> by_cases hl : m = l
    · simp only [if_pos hi, if_pos hl, Fintype.sum_bool, signValue, if_true, Bool.false_eq_true,
        if_false]; ring
    · simp only [if_pos hi, if_neg hl, Fintype.sum_bool, signValue, if_true, Bool.false_eq_true,
        if_false]; ring
    · simp only [if_neg hi, if_pos hl, Fintype.sum_bool, signValue, if_true, Bool.false_eq_true,
        if_false]; ring
    · simp only [if_neg hi, if_neg hl, Fintype.sum_bool, signValue, if_true, Bool.false_eq_true,
        if_false]; ring
  simp_rw [fac]
  by_cases hil : i = l
  · subst hil
    rw [Finset.prod_eq_single i]
    · simp
    · intro b _ hb; simp [hb]
    · simp
  · rw [if_neg hil]
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp [hil]

lemma P_SH {c : ℝ} (h0 : 0 ≤ c) (h1 : c ≤ 1) : SourceHypotheses c (P c) := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hm : (((m + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x y
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ => q_nonneg h0 h1 _ _)
  · intro x
    show (∑ y, Pm c m x y) = _
    simp only [Pm]
    rw [← Finset.mul_sum, Finset.sum_comm]
    simp_rw [shiftSum (fun y => q c x y), q_sum_right]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  · intro y
    show (∑ x, Pm c m x y) = _
    simp only [Pm]
    rw [← Finset.mul_sum, Finset.sum_comm]
    simp_rw [q_sum_left]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  · intro i j
    show (∑ x, ∑ y, Pm c m x y * signValue (x i) * signValue (y j)) = _
    simp only [Pm]
    have e : ∀ x y : Signs (m + 1), (1 / ((m + 1 : ℕ) : ℝ)) * (∑ k : Fin (m + 1), q c x (fun i => y (i + k))) *
        signValue (x i) * signValue (y j) = (1 / ((m + 1 : ℕ) : ℝ)) * ∑ k : Fin (m + 1),
        q c x (fun i => y (i + k)) * signValue (x i) * signValue ((fun i => y (i + k)) (j - k)) := by
      intro x y
      simp only [Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro k _
      simp only [sub_add_cancel]
      ring
    simp_rw [e]
    have e2 : ∀ k : Fin (m + 1), (∑ x : Signs (m + 1), ∑ y : Signs (m + 1),
        q c x (fun i => y (i + k)) * signValue (x i) * signValue ((fun i => y (i + k)) (j - k))) =
        if i = j - k then c else 0 := by
      intro k
      rw [← q_cov c i (j - k)]
      apply Finset.sum_congr rfl
      intro x _
      exact shiftSum (fun z => q c x z * signValue (x i) * signValue (z (j - k))) k
    calc _ = ∑ x : Signs (m + 1), ∑ k : Fin (m + 1), ∑ y : Signs (m + 1), (1 / ((m + 1 : ℕ) : ℝ)) *
        (q c x (fun i => y (i + k)) * signValue (x i) * signValue ((fun i => y (i + k)) (j - k))) := by
          apply Finset.sum_congr rfl
          intro x _
          simp only [Finset.mul_sum]
          rw [Finset.sum_comm]
      _ = ∑ k : Fin (m + 1), (1 / ((m + 1 : ℕ) : ℝ)) * (∑ x : Signs (m + 1), ∑ y : Signs (m + 1),
        q c x (fun i => y (i + k)) * signValue (x i) * signValue ((fun i => y (i + k)) (j - k))) := by
          rw [Finset.sum_comm]
          simp only [Finset.mul_sum]
      _ = ∑ k : Fin (m + 1), (1 / ((m + 1 : ℕ) : ℝ)) * (if k = j - i then c else 0) := by
          apply Finset.sum_congr rfl
          intro k _
          rw [e2 k]
          congr 1
          have : (i = j - k) ↔ (k = j - i) := by
            constructor
            · rintro rfl; abel
            · rintro rfl; abel
          simp only [this]
      _ = c / ((m + 1 : ℕ) : ℝ) := by
          simp only [mul_ite, mul_zero]
          rw [Finset.sum_ite_eq']
          simp only [Finset.mem_univ, if_true]
          ring

lemma P_pair {c : ℝ} (h0 : 0 ≤ c) (h1 : c ≤ 1) (n : ℕ) (hn : 0 < n) :
    AdmitsIndependentPairing c (P c n) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hm : (((m + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
  refine ⟨fun x y z => (1 / ((m + 1 : ℕ) : ℝ)) *
    ∑ k : Fin (m + 1), (if z = (fun i => y (i + k)) then q c x z else 0), ?_, ?_, ?_, ?_⟩
  · intro x y z
    apply mul_nonneg (by positivity)
    apply Finset.sum_nonneg
    intro k _
    split_ifs
    · exact q_nonneg h0 h1 _ _
    · exact le_refl _
  · intro x y
    show _ = Pm c m x y
    simp only [Pm]
    rw [← Finset.mul_sum, Finset.sum_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    rw [Finset.sum_ite_eq']
    simp
  · intro x z
    rw [← Finset.mul_sum, Finset.sum_comm]
    have e : ∀ k : Fin (m + 1), (∑ y : Signs (m + 1),
        (if z = (fun i => y (i + k)) then q c x z else 0)) = q c x z := by
      intro k
      have e1 : ∀ y : Signs (m + 1), (z = (fun i => y (i + k))) ↔ (y = fun i => z (i - k)) := by
        intro y
        constructor
        · rintro rfl; funext i; simp
        · rintro rfl; funext i; simp
      simp_rw [e1]
      rw [Finset.sum_ite_eq']
      simp
    simp_rw [e]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    unfold q
    field_simp
  · intro x y z hpos
    obtain ⟨k, _, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero (ne_of_gt (pos_of_mul_pos_right hpos
      (by positivity)))
    split_ifs at hk with hz
    · exact ⟨Equiv.addRight k, fun i => by rw [hz]; rfl⟩
    · exact absurd rfl hk

noncomputable def phi (c s t : ℝ) (n : ℕ) : ℝ :=
  (1 + c) / 2 * Real.cos ((s + t) / Real.sqrt n) + (1 - c) / 2 * Real.cos ((s - t) / Real.sqrt n)

lemma cosLim (a : ℝ) : Tendsto (fun n : ℕ => (n : ℝ) * (Real.cos (a / Real.sqrt n) - 1)) atTop
    (𝓝 (-a ^ 2 / 2)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun n => norm_nonneg _) ?_
    (tendsto_const_div_atTop_nhds_zero_nat (a ^ 4 * (5 / 96)))
  filter_upwards [eventually_ge_atTop (Nat.ceil (a ^ 2) + 1)] with n hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hn2 : a ^ 2 ≤ (n : ℝ) := by
    have := Nat.le_ceil (a ^ 2)
    have h' : ((Nat.ceil (a ^ 2) : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast hn
    linarith
  have hnpos : (0 : ℝ) < n := by linarith
  set x := a / Real.sqrt n with hx
  have hx2 : x ^ 2 = a ^ 2 / n := by
    rw [hx, div_pow, Real.sq_sqrt hnpos.le]
  have hxabs : |x| ≤ 1 := by
    rw [← sq_le_one_iff_abs_le_one, hx2, div_le_one hnpos]; exact hn2
  have hb := Real.cos_bound hxabs
  have h4 : |x| ^ 4 = (a ^ 2 / n) ^ 2 := by
    rw [show |x| ^ 4 = (|x| ^ 2) ^ 2 by ring, sq_abs, hx2]
  have e : (n : ℝ) * (Real.cos x - 1) - (-a ^ 2 / 2) = n * (Real.cos x - (1 - x ^ 2 / 2)) := by
    rw [hx2]; field_simp; ring
  rw [Real.norm_eq_abs, e, abs_mul, abs_of_pos hnpos]
  calc (n : ℝ) * |Real.cos x - (1 - x ^ 2 / 2)| ≤ n * (|x| ^ 4 * (5 / 96)) :=
        mul_le_mul_of_nonneg_left hb hnpos.le
    _ = a ^ 4 * (5 / 96) / n := by rw [h4]; field_simp

lemma phiLim (c s t : ℝ) : Tendsto (fun n : ℕ => phi c s t n ^ n) atTop
    (𝓝 (Real.exp (-(s ^ 2 + 2 * c * s * t + t ^ 2) / 2))) := by
  have h := Real.tendsto_one_add_pow_exp_of_tendsto (g := fun n => phi c s t n - 1)
    (t := -(s ^ 2 + 2 * c * s * t + t ^ 2) / 2) ?_
  · simpa using h
  have h1 := ((cosLim (s + t)).const_mul ((1 + c) / 2)).add ((cosLim (s - t)).const_mul ((1 - c) / 2))
  convert h1 using 1
  · funext n; simp only [phi]; ring
  · ring

lemma expI (θ : ℝ) : Complex.exp (Complex.I * (θ : ℂ)) = (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I := by
  rw [mul_comm, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]

lemma charEq (c s t : ℝ) (n : ℕ) (p : RowLaw n) (hp : AdmitsIndependentPairing c p) :
    sumsChar p s t = ((phi c s t n ^ n : ℝ) : ℂ) := by
  obtain ⟨w, hw0, hw1, hw2, hw3⟩ := hp
  set E : Signs n → Signs n → ℂ := fun x y => Complex.exp
      (Complex.I * (((s * rowSum x + t * rowSum y) / Real.sqrt (n : ℝ) : ℝ) : ℂ)) with hE
  have step1 : sumsChar p s t = ∑ x : Signs n, ∑ z : Signs n,
      ((∏ i : Fin n, ((1 + c * signValue (x i) * signValue (z i)) / 4) : ℝ) : ℂ) * E x z := by
    unfold sumsChar
    apply Finset.sum_congr rfl
    intro x _
    have : ∀ y z, (w x y z : ℂ) * E x y = (w x y z : ℂ) * E x z := by
      intro y z
      rcases (hw0 x y z).eq_or_lt with h | h
      · rw [← h]; simp
      · obtain ⟨σ, hσ⟩ := hw3 x y z h
        have : rowSum z = rowSum y := by
          unfold rowSum
          simp_rw [hσ]
          exact Equiv.sum_comp σ (fun i => signValue (y i))
        rw [hE]; simp only [this]
    calc (∑ y : Signs n, (p x y : ℂ) * E x y)
        = ∑ y : Signs n, ∑ z : Signs n, (w x y z : ℂ) * E x z := by
          apply Finset.sum_congr rfl
          intro y _
          rw [← hw1 x y]
          push_cast
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun z _ => this y z
      _ = ∑ z : Signs n, ((∑ y : Signs n, w x y z : ℝ) : ℂ) * E x z := by
          rw [Finset.sum_comm]
          push_cast
          simp only [Finset.sum_mul]
      _ = _ := by
          simp only [hw2]
  rw [step1]
  set g : Bool → Bool → ℂ := fun a b => (((1 + c * signValue a * signValue b) / 4 : ℝ) : ℂ) *
    Complex.exp (Complex.I * (((s * signValue a + t * signValue b) / Real.sqrt n : ℝ) : ℂ)) with hg
  have step2 : ∀ x z : Signs n,
      ((∏ i : Fin n, ((1 + c * signValue (x i) * signValue (z i)) / 4) : ℝ) : ℂ) * E x z =
      ∏ i, g (x i) (z i) := by
    intro x z
    rw [hg, Finset.prod_mul_distrib, hE]
    congr 1
    · push_cast; rfl
    · rw [← Complex.exp_sum]
      congr 1
      rw [← Finset.mul_sum]
      congr 1
      push_cast
      unfold rowSum
      push_cast
      congr 2
      rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  simp_rw [step2]
  rw [prodLemma (fun _ a b => g a b)]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  push_cast
  congr 1
  simp only [hg, Fintype.sum_bool, signValue, if_true, Bool.false_eq_true, if_false, expI, phi]
  have e1 : (s * -1 + t * -1) / Real.sqrt n = -((s + t) / Real.sqrt n) := by ring
  have e2 : (s * 1 + t * -1) / Real.sqrt n = (s - t) / Real.sqrt n := by ring
  have e3 : (s * -1 + t * 1) / Real.sqrt n = -((s - t) / Real.sqrt n) := by ring
  have e4 : (s * 1 + t * 1) / Real.sqrt n = (s + t) / Real.sqrt n := by ring
  rw [e1, e2, e3, e4, Real.cos_neg, Real.sin_neg, Real.cos_neg, Real.sin_neg]
  push_cast
  ring

lemma sumsChar_mix {n : ℕ} (a b : ℝ) (p r : RowLaw n) (s t : ℝ) :
    sumsChar (fun x y => a * p x y + b * r x y) s t =
      (a : ℂ) * sumsChar p s t + (b : ℂ) * sumsChar r s t := by
  unfold sumsChar
  push_cast
  simp only [add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]

lemma gauss_of_pair (c : ℝ) (p : Laws) (hpair : ∀ n : ℕ, 0 < n → AdmitsIndependentPairing c (p n)) :
    GaussianLimit c p := by
  intro s t
  have h := (Complex.continuous_ofReal.tendsto _).comp (phiLim c s t)
  apply h.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  simp only [Function.comp]
  rw [charEq c s t n (p n) (hpair n hn)]

theorem mainAux : ∀ c : ℝ, 0 < c → c ≤ 1 →
      (∃ p : Laws, SourceHypotheses c p ∧
        ∀ n : ℕ, 0 < n → AdmitsIndependentPairing c (p n)) ∧
      (∀ p : Laws, SourceHypotheses c p →
        (∀ n : ℕ, 0 < n → AdmitsIndependentPairing c (p n)) → GaussianLimit c p) ∧
      (c < 1 → ∃ p : Laws, SourceHypotheses c p ∧ ¬ GaussianLimit c p) := by
  intro c hc0 hc1
  refine ⟨⟨P c, P_SH hc0.le hc1, P_pair hc0.le hc1⟩, fun p _ hp => gauss_of_pair c p hp, ?_⟩
  intro hc
  refine ⟨fun n x y => c * P 1 n x y + (1 - c) * P 0 n x y, ?_, ?_⟩
  · intro n hn
    obtain ⟨a1, a2, a3, a4⟩ := P_SH (c := 1) zero_le_one le_rfl n hn
    obtain ⟨b1, b2, b3, b4⟩ := P_SH (c := 0) le_rfl zero_le_one n hn
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro x y
      have := a1 x y; have := b1 x y
      have : 0 ≤ 1 - c := by linarith
      positivity
    · intro x
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, a2, b2]; ring
    · intro y
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, a3, b3]; ring
    · intro i j
      have e : ∀ x y : Signs n, (c * P 1 n x y + (1 - c) * P 0 n x y) * signValue (x i) *
          signValue (y j) = c * (P 1 n x y * signValue (x i) * signValue (y j)) +
          (1 - c) * (P 0 n x y * signValue (x i) * signValue (y j)) := by intro x y; ring
      simp_rw [e, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [a4 i j, b4 i j]; ring
  · intro hG
    have h1 := hG 1 (-1)
    have h2 : Tendsto (fun n : ℕ => sumsChar (fun x y => c * P 1 n x y + (1 - c) * P 0 n x y) 1 (-1))
        atTop (𝓝 ((c : ℂ) * ((Real.exp (-(1 ^ 2 + 2 * 1 * 1 * (-1) + (-1) ^ 2) / 2) : ℝ) : ℂ) +
          ((1 - c : ℝ) : ℂ) * ((Real.exp (-(1 ^ 2 + 2 * 0 * 1 * (-1) + (-1) ^ 2) / 2) : ℝ) : ℂ))) := by
      simp_rw [sumsChar_mix]
      exact ((gauss_of_pair 1 (P 1) (P_pair zero_le_one le_rfl) 1 (-1)).const_mul _).add
        ((gauss_of_pair 0 (P 0) (P_pair le_rfl zero_le_one) 1 (-1)).const_mul _)
    have hu := tendsto_nhds_unique h1 h2
    have hr : Real.exp (-(1 ^ 2 + 2 * c * 1 * (-1) + (-1) ^ 2) / 2) =
        c * Real.exp (-(1 ^ 2 + 2 * 1 * 1 * (-1) + (-1) ^ 2) / 2) +
          (1 - c) * Real.exp (-(1 ^ 2 + 2 * 0 * 1 * (-1) + (-1) ^ 2) / 2) := by
      apply Complex.ofReal_injective
      push_cast at hu ⊢
      exact hu
    have hsc := strictConvexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (-1 : ℝ))
      (by norm_num) hc0 (show (0 : ℝ) < 1 - c by linarith) (by ring)
    simp only [smul_eq_mul] at hsc
    have l1 : -(1 ^ 2 + 2 * c * 1 * (-1) + (-1) ^ 2) / 2 = c * 0 + (1 - c) * (-1) := by ring
    have l2 : -(1 ^ 2 + 2 * 1 * 1 * (-1) + (-1) ^ 2) / 2 = (0 : ℝ) := by ring
    have l3 : -(1 ^ 2 + 2 * 0 * 1 * (-1) + (-1) ^ 2) / 2 = (-1 : ℝ) := by ring
    rw [l1, l2, l3] at hr
    linarith

end OMA.W238

open OMA.S_mo_142561 Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_142561.main := OMA.W238.mainAux

