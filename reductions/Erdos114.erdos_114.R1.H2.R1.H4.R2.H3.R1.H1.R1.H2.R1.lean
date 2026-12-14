import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H1_R1
import Mathlib

/-!
# Reduction of Small-Degree Short-Arc Curvature Transfer (`5 ≤ n ≤ 7`)

Splits `OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H1_R1.H2` into four independent steps:

* `H1`: Short-arc normalization, lemniscate length finiteness, and the three-bracket Crofton
  decomposition (`Ib = [-3, 3]` core, `Jr = {|w| > 3}` straight tail, `Mb '' Jr` curved tail).
* `H2`: Bounded-interval core bracket bound (`42/100`, `30/100`, `27/100` for `n = 5, 6, 7`).
* `H3`: Straight-tail bracket bound (`15/100`, `16/100`, `19/100` for `n = 5, 6, 7`).
* `H4`: Curved-tail bracket bound (`26/100`, `265/1000`, `24/100` for `n = 5, 6, 7`).

Since `42/100 + 15/100 + 26/100 = 83/100 < 9/10`, `30/100 + 16/100 + 265/1000 = 725/1000 < 73/100`,
and `27/100 + 19/100 + 24/100 = 70/100 < 367/500`, the normalized real-line deficit hypothesis
forces `lemniscateLength p < lemniscateLength (X ^ n - 1)`.
-/

namespace OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H1_R1_H2_R1

open Polynomial MeasureTheory Set Complex
open scoped ENNReal

/-- Short-arc normalization, finiteness, and three-bracket Crofton decomposition. -/
def H1 : Prop :=
  ∀ n : ℕ, 5 ≤ n → n ≤ 7 → ∀ p : ℂ[X], p.Monic → p.natDegree = n → p.coeff (n - 1) = 0 →
    (∀ x, p.derivative.IsRoot x → ‖p.eval x‖ = 1) →
    (∃ x y, p.derivative.IsRoot x ∧ p.derivative.IsRoot y ∧ p.eval x ≠ p.eval y) →
    (∀ x y, p.derivative.IsRoot x → p.derivative.IsRoot y →
      ‖p.eval x - p.eval y‖ ≤ if n = 5 then (1/36:ℝ) else if n = 6 then 2/107 else 2/151) →
    ∃ (τ : ℝ) (F : ℂ[X]) (P : ℝ → ℂ[X]),
      0 < τ ∧ τ ≤ (if n = 5 then (1/143:ℝ) else if n = 6 then 1/213 else 1/259) ∧
      F.Monic ∧ F.natDegree = n ∧ F.coeff (n - 1) = 0 ∧
      (∀ x, F.derivative.IsRoot x → (F.eval x).im = 0 ∧ |(F.eval x).re| ≤ 1) ∧
      (∃ x, F.derivative.IsRoot x ∧ F.eval x = 1) ∧ (∃ y, F.derivative.IsRoot y ∧ F.eval y = -1) ∧
      P 0 = F ∧ (P 1).coeff (n - 1) = 0 ∧
      (∀ x, (P 1).derivative.IsRoot x → ∃ r : ℝ, |r| ≤ 1 ∧ (P 1).eval x = (r:ℂ)/(1 - I*(τ:ℂ)*(r:ℂ))) ∧
      (∀ s ∈ Icc (0:ℝ) 1, (P s).Monic ∧ (P s).natDegree = n ∧
        ∀ k, HasDerivWithinAt (fun t : ℝ => (P t).coeff k)
          (I * (τ:ℂ) * ((P s)^2 % derivative (P s)).coeff k) (Icc 0 1) s) ∧
      Erdos114.lemniscateLength p ≠ ⊤ ∧ Erdos114.lemniscateLength (X^n - 1) ≠ ⊤ ∧
      let N := fun (Q : ℂ[X]) (S : Set ℂ) (θ h : ℝ) => (({x : ℝ | Q.eval (Complex.exp ((θ:ℂ)*I)*((x:ℂ)+(h:ℂ)*I)) ∈ S}).ncard : ℝ)
      let D : (ℝ → ℝ → ℝ) → ℝ := fun g => (1/2:ℝ) * ∫ θ in Ioo (0:ℝ) Real.pi, ∫ h : ℝ, g θ h
      let Ib : Set ℂ := {w | w.im = 0 ∧ |w.re| ≤ 3}
      let Jr : Set ℂ := {w | w.im = 0 ∧ 3 < |w.re|}
      let Mb : ℂ → ℂ := fun w => w / (1 - I * (τ:ℂ) * w)
      D (fun θ h => (n:ℝ) - N F {w | w.im = 0} θ h) -
        (2*τ)^(-(1/(n:ℝ))) * ((Erdos114.lemniscateLength (X^n - 1)).toReal - (Erdos114.lemniscateLength p).toReal) =
        D (fun θ h => N (X^n) Ib θ h - N F Ib θ h - N (X^n) (Mb '' Ib) θ h + N (P 1) (Mb '' Ib) θ h) +
        D (fun θ h => N (P 1) Jr θ h - N F Jr θ h) +
        D (fun θ h => N (X^n) Jr θ h - N (P 1) Jr θ h - N (X^n) (Mb '' Jr) θ h + N (P 1) (Mb '' Jr) θ h)

/-- Bounded-interval core bracket bound on `Ib = [-3, 3]`. -/
def H2 : Prop :=
  ∀ n : ℕ, 5 ≤ n → n ≤ 7 →
    (∀ Q : ℂ[X], Q.Monic → Q.natDegree = n →
      Erdos114.lemniscateLength Q ≤ ENNReal.ofReal (2*Real.pi - 2*Real.pi*Real.Gamma (-(1/(n:ℝ))) / Real.Gamma ((1 - 1/(n:ℝ))/2)^2)) →
    ∀ (τ : ℝ) (F : ℂ[X]) (P : ℝ → ℂ[X]),
    0 < τ → τ ≤ (if n = 5 then (1/143:ℝ) else if n = 6 then 1/213 else 1/259) →
    F.Monic → F.natDegree = n → F.coeff (n - 1) = 0 →
    (∀ x, F.derivative.IsRoot x → (F.eval x).im = 0 ∧ |(F.eval x).re| ≤ 1) →
    P 0 = F →
    (∀ s ∈ Icc (0:ℝ) 1, (P s).Monic ∧ (P s).natDegree = n ∧
      ∀ k, HasDerivWithinAt (fun t : ℝ => (P t).coeff k)
        (I * (τ:ℂ) * ((P s)^2 % derivative (P s)).coeff k) (Icc 0 1) s) →
    let N : ℂ[X] → Set ℂ → ℝ → ℝ → ℝ := fun Q S θ h => (({x : ℝ | Q.eval
      (Complex.exp ((θ:ℂ) * I) * ((x:ℂ) + (h:ℂ) * I)) ∈ S}).ncard : ℝ)
    let D : (ℝ → ℝ → ℝ) → ℝ := fun g => (1/2:ℝ) * ∫ θ in Ioo (0:ℝ) Real.pi, ∫ h : ℝ, g θ h
    let Ib : Set ℂ := {w | w.im = 0 ∧ |w.re| ≤ 3}
    let Mb : ℂ → ℂ := fun w => w / (1 - I * (τ:ℂ) * w)
    D (fun θ h => N (X^n) Ib θ h - N F Ib θ h - N (X^n) (Mb '' Ib) θ h + N (P 1) (Mb '' Ib) θ h) ≤
      if n = 5 then (42/100:ℝ) else if n = 6 then 30/100 else 27/100

/-- Straight-tail bracket bound on `Jr = {|w| > 3}`. -/
def H3 : Prop :=
  ∀ n : ℕ, 5 ≤ n → n ≤ 7 →
    (∀ Q : ℂ[X], Q.Monic → Q.natDegree = n →
      Erdos114.lemniscateLength Q ≤ ENNReal.ofReal (2*Real.pi - 2*Real.pi*Real.Gamma (-(1/(n:ℝ))) / Real.Gamma ((1 - 1/(n:ℝ))/2)^2)) →
    ∀ (τ : ℝ) (F : ℂ[X]) (P : ℝ → ℂ[X]),
    0 < τ → τ ≤ (if n = 5 then (1/143:ℝ) else if n = 6 then 1/213 else 1/259) →
    F.Monic → F.natDegree = n → F.coeff (n - 1) = 0 →
    (∀ x, F.derivative.IsRoot x → (F.eval x).im = 0 ∧ |(F.eval x).re| ≤ 1) →
    P 0 = F →
    (∀ s ∈ Icc (0:ℝ) 1, (P s).Monic ∧ (P s).natDegree = n ∧
      ∀ k, HasDerivWithinAt (fun t : ℝ => (P t).coeff k)
        (I * (τ:ℂ) * ((P s)^2 % derivative (P s)).coeff k) (Icc 0 1) s) →
    let N : ℂ[X] → Set ℂ → ℝ → ℝ → ℝ := fun Q S θ h => (({x : ℝ | Q.eval
      (Complex.exp ((θ:ℂ) * I) * ((x:ℂ) + (h:ℂ) * I)) ∈ S}).ncard : ℝ)
    let D : (ℝ → ℝ → ℝ) → ℝ := fun g => (1/2:ℝ) * ∫ θ in Ioo (0:ℝ) Real.pi, ∫ h : ℝ, g θ h
    let Jr : Set ℂ := {w | w.im = 0 ∧ 3 < |w.re|}
    D (fun θ h => N (P 1) Jr θ h - N F Jr θ h) ≤
      if n = 5 then (16/100:ℝ) else if n = 6 then 16/100 else 19/100

/-- Curved-tail bracket bound on `Mb '' Jr` versus `Jr`. -/
def H4 : Prop :=
  ∀ n : ℕ, 5 ≤ n → n ≤ 7 →
    (∀ Q : ℂ[X], Q.Monic → Q.natDegree = n →
      Erdos114.lemniscateLength Q ≤ ENNReal.ofReal (2*Real.pi - 2*Real.pi*Real.Gamma (-(1/(n:ℝ))) / Real.Gamma ((1 - 1/(n:ℝ))/2)^2)) →
    ∀ (τ : ℝ) (F : ℂ[X]) (P : ℝ → ℂ[X]),
    0 < τ → τ ≤ (if n = 5 then (1/143:ℝ) else if n = 6 then 1/213 else 1/259) →
    F.Monic → F.natDegree = n → F.coeff (n - 1) = 0 →
    (∀ x, F.derivative.IsRoot x → (F.eval x).im = 0 ∧ |(F.eval x).re| ≤ 1) →
    P 0 = F → (P 1).coeff (n - 1) = 0 →
    (∀ x, (P 1).derivative.IsRoot x → ∃ r : ℝ, |r| ≤ 1 ∧ (P 1).eval x = (r:ℂ)/(1 - I*(τ:ℂ)*(r:ℂ))) →
    (∀ s ∈ Icc (0:ℝ) 1, (P s).Monic ∧ (P s).natDegree = n ∧
      ∀ k, HasDerivWithinAt (fun t : ℝ => (P t).coeff k)
        (I * (τ:ℂ) * ((P s)^2 % derivative (P s)).coeff k) (Icc 0 1) s) →
    let N : ℂ[X] → Set ℂ → ℝ → ℝ → ℝ := fun Q S θ h => (({x : ℝ | Q.eval
      (Complex.exp ((θ:ℂ) * I) * ((x:ℂ) + (h:ℂ) * I)) ∈ S}).ncard : ℝ)
    let D : (ℝ → ℝ → ℝ) → ℝ := fun g => (1/2:ℝ) * ∫ θ in Ioo (0:ℝ) Real.pi, ∫ h : ℝ, g θ h
    let Jr : Set ℂ := {w | w.im = 0 ∧ 3 < |w.re|}
    let Mb : ℂ → ℂ := fun w => w / (1 - I * (τ:ℂ) * w)
    D (fun θ h => N (X^n) Jr θ h - N (P 1) Jr θ h - N (X^n) (Mb '' Jr) θ h + N (P 1) (Mb '' Jr) θ h) ≤
      if n = 5 then (26/100:ℝ) else if n = 6 then 265/1000 else 24/100

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H1_R1.H2 := by
  intro h1 h2 h3 h4 n hn5 hn7 hU hline p hp hdp hcp hunit htwo hsmall
  obtain ⟨τ, F, P, hτ, hτ0, hFm, hFd, hFc, hFre, hp1, hm1, hP0, hP1c, hP1cv, hflow, hpfin, hmodfin, hsplit⟩ :=
    h1 n hn5 hn7 p hp hdp hcp hunit htwo hsmall
  have hΔ := hline F hFm hFd hFc hFre hp1 hm1
  have e2 := h2 n hn5 hn7 hU τ F P hτ hτ0 hFm hFd hFc hFre hP0 hflow
  have e3 := h3 n hn5 hn7 hU τ F P hτ hτ0 hFm hFd hFc hFre hP0 hflow
  have e4 := h4 n hn5 hn7 hU τ F P hτ hτ0 hFm hFd hFc hFre hP0 hP1c hP1cv hflow
  dsimp only at hsplit e2 e3 e4
  simp only [Set.mem_setOf_eq] at hsplit
  have hc : 0 < (2 * τ) ^ (-(1 / (n : ℝ))) := Real.rpow_pos_of_pos (by linarith) _
  have hdiff : 0 < (2 * τ) ^ (-(1 / (n : ℝ))) *
      ((Erdos114.lemniscateLength (X ^ n - 1)).toReal - (Erdos114.lemniscateLength p).toReal) := by
    interval_cases n <;> norm_num at hΔ e2 e3 e4 hsplit ⊢ <;> linarith
  have hlt_real : (Erdos114.lemniscateLength p).toReal <
      (Erdos114.lemniscateLength (X ^ n - 1)).toReal := by
    nlinarith
  exact (ENNReal.toReal_lt_toReal hpfin hmodfin).mp hlt_real


section CircleIntegral

open Polynomial MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

noncomputable section

private lemma hausdorffMeasure_one_finite_eq_zero {s : Set ℂ} (hs : s.Finite) :
    (μH[1] : Measure ℂ) s = 0 := by
  have : NullSingletonClass (μH[1] : Measure ℂ) := Measure.nullSingletonClass_hausdorff ℂ one_pos
  exact hs.measure_zero _

private lemma le_hausdorffMeasure_one_image_of_norm_ge {f : ℝ → ℂ} {s : Set ℝ} {c : ℝ}
    (hc : 0 ≤ c) (hf : ∀ x ∈ s, ∀ y ∈ s, c * ‖x - y‖ ≤ ‖f x - f y‖) :
    ENNReal.ofReal c * volume s ≤ (μH[1] : Measure ℂ) (f '' s) := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · simp
  · rcases s.eq_empty_or_nonempty with rfl | hs_ne
    · simp
    · let g : ℂ → ℝ := Function.invFunOn f s
      have hleft : ∀ x ∈ s, g (f x) = x := by
        intro x hx
        have hx' : f x ∈ f '' s := ⟨x, hx, rfl⟩
        have hmem : g (f x) ∈ s := Function.invFunOn_mem hx'
        have hfeq : f (g (f x)) = f x := Function.invFunOn_eq hx'
        have hle := hf (g (f x)) hmem x hx
        rw [hfeq, sub_self, norm_zero] at hle
        have h0 : ‖g (f x) - x‖ = 0 :=
          le_antisymm (by nlinarith [norm_nonneg (g (f x) - x)]) (norm_nonneg _)
        exact sub_eq_zero.mp (norm_eq_zero.mp h0)
      have hlip : LipschitzOnWith (Real.toNNReal c⁻¹) g (f '' s) := by
        refine LipschitzOnWith.of_dist_le_mul fun u hu v hv => ?_
        rcases hu with ⟨x, hx, rfl⟩
        rcases hv with ⟨y, hy, rfl⟩
        rw [hleft x hx, hleft y hy, dist_eq_norm, dist_eq_norm,
          Real.coe_toNNReal c⁻¹ (inv_nonneg.mpr hc)]
        have h1 := hf x hx y hy
        rw [inv_mul_eq_div, le_div_iff₀ hc_pos, mul_comm]
        exact h1
      have h1 := hlip.hausdorffMeasure_image_le zero_le_one
      rw [ENNReal.rpow_one, hausdorffMeasure_real] at h1
      have himg : g '' (f '' s) = s := by
        ext x
        constructor
        · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
          rwa [hleft y hy]
        · intro hx
          exact ⟨f x, ⟨x, hx, rfl⟩, hleft x hx⟩
      rw [himg] at h1
      have hcoe : ((Real.toNNReal c⁻¹ : ℝ≥0) : ℝ≥0∞) = (ENNReal.ofReal c)⁻¹ :=
        ENNReal.ofReal_inv_of_pos hc_pos
      rw [hcoe] at h1
      have hne0 : ENNReal.ofReal c ≠ 0 := by
        simp [ENNReal.ofReal_eq_zero, not_le.mpr hc_pos]
      have hnetop : ENNReal.ofReal c ≠ ⊤ := ENNReal.ofReal_ne_top
      calc ENNReal.ofReal c * volume s
          ≤ ENNReal.ofReal c * ((ENNReal.ofReal c)⁻¹ * (μH[1] : Measure ℂ) (f '' s)) := by gcongr
        _ = (ENNReal.ofReal c * (ENNReal.ofReal c)⁻¹) * (μH[1] : Measure ℂ) (f '' s) := by
            rw [mul_assoc]
        _ = (μH[1] : Measure ℂ) (f '' s) := by
            rw [ENNReal.mul_inv_cancel hne0 hnetop, one_mul]

private def gridPt (a b : ℝ) (M : ℕ) (j : ℕ) : ℝ :=
  a + (j : ℝ) * ((b - a) / (M : ℝ))

private lemma gridPt_zero (a b : ℝ) (M : ℕ) : gridPt a b M 0 = a := by
  simp [gridPt]

private lemma gridPt_end (a b : ℝ) {M : ℕ} (hM : 0 < M) : gridPt a b M M = b := by
  unfold gridPt
  have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp
  ring

private lemma gridPt_sub_succ (a b : ℝ) (M j : ℕ) :
    gridPt a b M (j + 1) - gridPt a b M j = (b - a) / (M : ℝ) := by
  unfold gridPt
  push_cast
  ring

private lemma gridPt_mono {a b : ℝ} (hab : a ≤ b) (M : ℕ) {i j : ℕ} (hij : i ≤ j) :
    gridPt a b M i ≤ gridPt a b M j := by
  unfold gridPt
  have hstep : 0 ≤ (b - a) / (M : ℝ) := div_nonneg (sub_nonneg.mpr hab) (Nat.cast_nonneg M)
  have hijR : (i : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hij
  nlinarith

private lemma gridPt_Icc_subset {a b : ℝ} (hab : a ≤ b) {M : ℕ} (hM : 0 < M)
    {j : ℕ} (hj : j < M) :
    Icc (gridPt a b M j) (gridPt a b M (j + 1)) ⊆ Icc a b := by
  intro x hx
  have hlo : a ≤ gridPt a b M j :=
    (gridPt_zero a b M).symm.trans_le (gridPt_mono hab M (Nat.zero_le j))
  have hhi : gridPt a b M (j + 1) ≤ b :=
    (gridPt_mono hab M (by omega : j + 1 ≤ M)).trans_eq (gridPt_end a b hM)
  exact ⟨hlo.trans hx.1, hx.2.trans hhi⟩

private lemma Icc_eq_biUnion_grid {a b : ℝ} (hab : a ≤ b) {M : ℕ} (hM : 0 < M) :
    Icc a b = ⋃ j ∈ Finset.range M, Icc (gridPt a b M j) (gridPt a b M (j + 1)) := by
  ext x
  simp only [mem_Icc, mem_iUnion, Finset.mem_range]
  constructor
  · rintro ⟨hax, hxb⟩
    rcases eq_or_lt_of_le hab with rfl | hlt
    · refine ⟨0, hM, ?_, ?_⟩ <;> simp [gridPt, le_antisymm hxb hax]
    · have hstep_pos : 0 < (b - a) / (M : ℝ) :=
        div_pos (sub_pos.mpr hlt) (Nat.cast_pos.mpr hM)
      let k := min (M - 1) (Nat.floor ((x - a) / ((b - a) / (M : ℝ))))
      refine ⟨k, by omega, ?_, ?_⟩
      · unfold gridPt
        have hk : (k : ℝ) ≤ (x - a) / ((b - a) / (M : ℝ)) := by
          have h1 : (k : ℝ) ≤ (Nat.floor ((x - a) / ((b - a) / (M : ℝ))) : ℝ) :=
            Nat.cast_le.mpr (min_le_right _ _)
          exact h1.trans (Nat.floor_le (div_nonneg (sub_nonneg.mpr hax) (le_of_lt hstep_pos)))
        have hmul := (le_div_iff₀ hstep_pos).mp hk
        linarith
      · by_cases htop : M - 1 ≤ Nat.floor ((x - a) / ((b - a) / (M : ℝ)))
        · have hk : k = M - 1 := min_eq_left htop
          rw [hk, show M - 1 + 1 = M by omega, gridPt_end a b hM]
          exact hxb
        · have hk : k = Nat.floor ((x - a) / ((b - a) / (M : ℝ))) := min_eq_right (by omega)
          rw [hk]
          unfold gridPt
          have hltf : (x - a) / ((b - a) / (M : ℝ)) <
              (Nat.floor ((x - a) / ((b - a) / (M : ℝ))) : ℝ) + 1 :=
            Nat.lt_floor_add_one _
          have hmul := (div_lt_iff₀ hstep_pos).mp hltf
          push_cast
          linarith
  · rintro ⟨j, hj, h1, h2⟩
    exact gridPt_Icc_subset hab hM hj ⟨h1, h2⟩

private lemma hausdorffMeasure_one_image_grid_sum {a b : ℝ} (hab : a ≤ b) {M : ℕ} (hM : 0 < M)
    {γ : ℝ → ℂ} (hcont : ContinuousOn γ (Icc a b)) (hinj : InjOn γ (Icc a b)) :
    (μH[1] : Measure ℂ) (γ '' Icc a b) =
      ∑ j ∈ Finset.range M, (μH[1] : Measure ℂ) (γ '' Icc (gridPt a b M j) (gridPt a b M (j + 1))) := by
  let E : Set ℂ := γ '' ((Finset.range (M + 1)).image (gridPt a b M) : Set ℝ)
  have hE_zero : (μH[1] : Measure ℂ) E = 0 :=
    hausdorffMeasure_one_finite_eq_zero ((Finset.finite_toSet _).image γ)
  have hpiece_eq : ∀ j ∈ Finset.range M,
      (μH[1] : Measure ℂ) (γ '' Icc (gridPt a b M j) (gridPt a b M (j + 1))) =
        (μH[1] : Measure ℂ) (γ '' Ioo (gridPt a b M j) (gridPt a b M (j + 1))) := by
    intro j hj
    refine le_antisymm ?_ (measure_mono (image_mono Ioo_subset_Icc_self))
    have hsub : γ '' Icc (gridPt a b M j) (gridPt a b M (j + 1)) ⊆
        γ '' Ioo (gridPt a b M j) (gridPt a b M (j + 1)) ∪
          {γ (gridPt a b M j), γ (gridPt a b M (j + 1))} := by
      rintro _ ⟨x, hx, rfl⟩
      rcases eq_or_lt_of_le hx.1 with rfl | h1
      · exact Or.inr (Or.inl rfl)
      · rcases eq_or_lt_of_le hx.2 with rfl | h2
        · exact Or.inr (Or.inr rfl)
        · exact Or.inl ⟨x, ⟨h1, h2⟩, rfl⟩
    have hpair_zero : (μH[1] : Measure ℂ) {γ (gridPt a b M j), γ (gridPt a b M (j + 1))} = 0 :=
      hausdorffMeasure_one_finite_eq_zero ((Set.finite_singleton _).insert _)
    calc (μH[1] : Measure ℂ) (γ '' Icc (gridPt a b M j) (gridPt a b M (j + 1)))
        ≤ (μH[1] : Measure ℂ) (γ '' Ioo (gridPt a b M j) (gridPt a b M (j + 1)) ∪
            {γ (gridPt a b M j), γ (gridPt a b M (j + 1))}) := measure_mono hsub
      _ ≤ (μH[1] : Measure ℂ) (γ '' Ioo (gridPt a b M j) (gridPt a b M (j + 1))) +
            (μH[1] : Measure ℂ) {γ (gridPt a b M j), γ (gridPt a b M (j + 1))} :=
          measure_union_le _ _
      _ = (μH[1] : Measure ℂ) (γ '' Ioo (gridPt a b M j) (gridPt a b M (j + 1))) := by
          rw [hpair_zero, add_zero]
  have hmeas : ∀ j ∈ Finset.range M,
      MeasurableSet (γ '' Ioo (gridPt a b M j) (gridPt a b M (j + 1))) := by
    intro j hj
    have hj' : j < M := Finset.mem_range.mp hj
    have hle : gridPt a b M j ≤ gridPt a b M (j + 1) := gridPt_mono hab M (Nat.le_succ j)
    have hkc : IsCompact (γ '' Icc (gridPt a b M j) (gridPt a b M (j + 1))) :=
      isCompact_Icc.image_of_continuousOn (hcont.mono (gridPt_Icc_subset hab hM hj'))
    have hset : γ '' Ioo (gridPt a b M j) (gridPt a b M (j + 1)) =
        (γ '' Icc (gridPt a b M j) (gridPt a b M (j + 1))) \
          {γ (gridPt a b M j), γ (gridPt a b M (j + 1))} := by
      ext z
      constructor
      · rintro ⟨x, hx, rfl⟩
        refine ⟨⟨x, Ioo_subset_Icc_self hx, rfl⟩, ?_⟩
        rintro (h1 | h2)
        · have := hinj (gridPt_Icc_subset hab hM hj' (Ioo_subset_Icc_self hx))
            (gridPt_Icc_subset hab hM hj' (left_mem_Icc.mpr hle)) h1
          linarith [hx.1]
        · have := hinj (gridPt_Icc_subset hab hM hj' (Ioo_subset_Icc_self hx))
            (gridPt_Icc_subset hab hM hj' (right_mem_Icc.mpr hle)) h2
          linarith [hx.2]
      · rintro ⟨⟨x, hx, rfl⟩, hne⟩
        refine ⟨x, ⟨?_, ?_⟩, rfl⟩
        · exact lt_of_le_of_ne hx.1 fun h => hne (Or.inl (by rw [h]))
        · exact lt_of_le_of_ne hx.2 fun h => hne (Or.inr (by rw [h]; rfl))
    rw [hset]
    exact hkc.measurableSet.diff ((Set.finite_singleton _).insert _).measurableSet
  have hdisj : PairwiseDisjoint (Finset.range M : Set ℕ)
      (fun j => γ '' Ioo (gridPt a b M j) (gridPt a b M (j + 1))) := by
    intro i hi j hj hij
    dsimp only [Function.onFun]
    rw [Set.disjoint_left]
    rintro z ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
    have hi' : i < M := Finset.mem_range.mp hi
    have hj' : j < M := Finset.mem_range.mp hj
    have hxe : x = y := hinj (gridPt_Icc_subset hab hM hi' (Ioo_subset_Icc_self hx))
      (gridPt_Icc_subset hab hM hj' (Ioo_subset_Icc_self hy)) hxy.symm
    subst hxe
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have := gridPt_mono hab M (show i + 1 ≤ j by omega)
      linarith [hx.2, hy.1]
    · have := gridPt_mono hab M (show j + 1 ≤ i by omega)
      linarith [hy.2, hx.1]
  have hunion : γ '' Icc a b ⊆
      (⋃ j ∈ Finset.range M, γ '' Ioo (gridPt a b M j) (gridPt a b M (j + 1))) ∪ E := by
    rintro _ ⟨x, hx, rfl⟩
    rw [Icc_eq_biUnion_grid hab hM] at hx
    rcases mem_iUnion₂.mp hx with ⟨j, hj, hxj⟩
    rw [Finset.mem_range] at hj
    rcases eq_or_lt_of_le hxj.1 with rfl | h1
    · exact Or.inr ⟨gridPt a b M j, Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr (by omega), rfl⟩), rfl⟩
    · rcases eq_or_lt_of_le hxj.2 with rfl | h2
      · exact Or.inr ⟨gridPt a b M (j + 1), Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨j + 1, Finset.mem_range.mpr (by omega), rfl⟩), rfl⟩
      · exact Or.inl (mem_iUnion₂.mpr ⟨j, Finset.mem_range.mpr hj, ⟨x, ⟨h1, h2⟩, rfl⟩⟩)
  have hrev : (⋃ j ∈ Finset.range M, γ '' Ioo (gridPt a b M j) (gridPt a b M (j + 1))) ⊆ γ '' Icc a b :=
    iUnion₂_subset fun j hj => image_mono (Ioo_subset_Icc_self.trans (gridPt_Icc_subset hab hM (Finset.mem_range.mp hj)))
  have heq_open : (μH[1] : Measure ℂ) (γ '' Icc a b) =
      (μH[1] : Measure ℂ) (⋃ j ∈ Finset.range M, γ '' Ioo (gridPt a b M j) (gridPt a b M (j + 1))) := by
    refine le_antisymm ?_ (measure_mono hrev)
    calc (μH[1] : Measure ℂ) (γ '' Icc a b)
        ≤ (μH[1] : Measure ℂ) ((⋃ j ∈ Finset.range M, γ '' Ioo (gridPt a b M j) (gridPt a b M (j + 1))) ∪ E) :=
          measure_mono hunion
      _ ≤ (μH[1] : Measure ℂ) (⋃ j ∈ Finset.range M, γ '' Ioo (gridPt a b M j) (gridPt a b M (j + 1))) +
            (μH[1] : Measure ℂ) E := measure_union_le _ _
      _ = _ := by rw [hE_zero, add_zero]
  rw [heq_open, measure_biUnion_finset hdisj hmeas]
  exact Finset.sum_congr rfl fun j hj => (hpiece_eq j hj).symm

private lemma le_hausdorffMeasure_one_image_Icc {a b : ℝ} (hab : a ≤ b)
    {γ γ' : ℝ → ℂ} (hinj : InjOn γ (Icc a b))
    (hderiv : ∀ t ∈ Icc a b, HasDerivAt γ (γ' t) t)
    (hcont' : ContinuousOn γ' (Icc a b)) :
    ENNReal.ofReal (∫ t in a..b, ‖γ' t‖) ≤ (μH[1] : Measure ℂ) (γ '' Icc a b) := by
  have hcont : ContinuousOn γ (Icc a b) := fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
  rcases eq_or_lt_of_le hab with rfl | hlt
  · rw [intervalIntegral.integral_same, ENNReal.ofReal_zero]
    exact bot_le
  have happrox : ∀ ε > 0,
      ENNReal.ofReal ((∫ t in a..b, ‖γ' t‖) - 2 * ε * (b - a)) ≤ (μH[1] : Measure ℂ) (γ '' Icc a b) := by
    intro ε hε
    have huc : UniformContinuousOn γ' (Icc a b) := isCompact_Icc.uniformContinuousOn_of_continuous hcont'
    rw [Metric.uniformContinuousOn_iff] at huc
    obtain ⟨δ, hδ_pos, hδ⟩ := huc ε hε
    obtain ⟨M, hM_gt⟩ := exists_nat_gt ((b - a) / δ)
    have hM_pos : 0 < M := by
      have : (0 : ℝ) < (b - a) / δ := div_pos (sub_pos.mpr hlt) hδ_pos
      exact Nat.cast_pos.mp (this.trans hM_gt)
    have hstep_pos : 0 < (b - a) / (M : ℝ) := div_pos (sub_pos.mpr hlt) (Nat.cast_pos.mpr hM_pos)
    have hstep_lt : (b - a) / (M : ℝ) < δ := by
      rw [div_lt_iff₀ (Nat.cast_pos.mpr hM_pos)]
      have := (div_lt_iff₀ hδ_pos).mp hM_gt
      linarith
    have hcell : ∀ j ∈ Finset.range M,
        ENNReal.ofReal (max 0 (‖γ' (gridPt a b M j)‖ - ε) * ((b - a) / (M : ℝ))) ≤
          (μH[1] : Measure ℂ) (γ '' Icc (gridPt a b M j) (gridPt a b M (j + 1))) := by
      intro j hj
      have hj' : j < M := Finset.mem_range.mp hj
      have hsub := gridPt_Icc_subset hab hM_pos hj'
      set t₀ := gridPt a b M j
      set t₁ := gridPt a b M (j + 1)
      have hlen : t₁ - t₀ = (b - a) / (M : ℝ) := gridPt_sub_succ a b M j
      have ht0_mem : t₀ ∈ Icc a b := hsub (left_mem_Icc.mpr (by linarith))
      have hmvt : ∀ x ∈ Icc t₀ t₁, ∀ y ∈ Icc t₀ t₁,
          ‖(γ x - γ y) - ((x - y : ℝ) : ℂ) * γ' t₀‖ ≤ ε * ‖x - y‖ := by
        intro x hx y hy
        let g : ℝ → ℂ := fun t => γ t - (t : ℂ) * γ' t₀
        have hg_deriv : ∀ t ∈ Icc t₀ t₁, HasDerivAt g (γ' t - γ' t₀) t := by
          intro t ht
          have h1 := hderiv t (hsub ht)
          have h2 : HasDerivAt (fun s : ℝ => (s : ℂ) * γ' t₀) (γ' t₀) t := by
            have hof : HasDerivAt (fun s : ℝ => (s : ℂ)) (1 : ℂ) t := Complex.ofRealCLM.hasDerivAt
            simpa using hof.mul_const (γ' t₀)
          exact h1.sub h2
        have hg_bound : ∀ t ∈ Icc t₀ t₁, ‖deriv g t‖ ≤ ε := by
          intro t ht
          rw [(hg_deriv t ht).deriv]
          have hdist : dist t t₀ < δ := by
            rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
            linarith [ht.2, hlen]
          exact le_of_lt (by simpa [dist_eq_norm] using hδ t (hsub ht) t₀ ht0_mem hdist)
        have hconv := (convex_Icc t₀ t₁).norm_image_sub_le_of_norm_deriv_le
          (fun t ht => (hg_deriv t ht).differentiableAt) hg_bound hy hx
        have hgeq : g x - g y = (γ x - γ y) - ((x - y : ℝ) : ℂ) * γ' t₀ := by
          simp only [g, Complex.ofReal_sub]; ring
        rwa [hgeq] at hconv
      have hvol : volume (Icc t₀ t₁) = ENNReal.ofReal ((b - a) / (M : ℝ)) := by
        rw [Real.volume_Icc, hlen]
      have hlb := le_hausdorffMeasure_one_image_of_norm_ge (f := γ) (s := Icc t₀ t₁)
        (c := max 0 (‖γ' t₀‖ - ε)) (le_max_left _ _) (fun x hx y hy => ?_)
      · rw [hvol, ← ENNReal.ofReal_mul (le_max_left _ _)] at hlb
        exact hlb
      · rcases le_or_gt (‖γ' t₀‖ - ε) 0 with hneg | hpos
        · rw [max_eq_left hneg, zero_mul]; exact norm_nonneg _
        · rw [max_eq_right (le_of_lt hpos)]
          have hm := hmvt x hx y hy
          have htri : ‖((x - y : ℝ) : ℂ) * γ' t₀‖ - ‖γ x - γ y‖ ≤
              ‖(γ x - γ y) - ((x - y : ℝ) : ℂ) * γ' t₀‖ := by
            have h := norm_sub_norm_le (((x - y : ℝ) : ℂ) * γ' t₀) (γ x - γ y)
            rwa [norm_sub_rev (((x - y : ℝ) : ℂ) * γ' t₀) (γ x - γ y)] at h
          have hnorm_eq : ‖((x - y : ℝ) : ℂ) * γ' t₀‖ = ‖x - y‖ * ‖γ' t₀‖ := by
            rw [norm_mul, Complex.norm_real]
          nlinarith
    have hint_grid : ∫ t in a..b, ‖γ' t‖ =
        ∑ j ∈ Finset.range M, ∫ t in (gridPt a b M j)..(gridPt a b M (j + 1)), ‖γ' t‖ := by
      have h := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (f := fun t => ‖γ' t‖)
        (a := gridPt a b M) (n := M) fun j hj => by
          have hsub_u : uIcc (gridPt a b M j) (gridPt a b M (j + 1)) ⊆ Icc a b := by
            rw [uIcc_of_le (gridPt_mono hab M (Nat.le_succ j))]
            exact gridPt_Icc_subset hab hM_pos hj
          exact (hcont'.norm.mono hsub_u).intervalIntegrable
      rw [gridPt_zero, gridPt_end a b hM_pos] at h
      exact h.symm
    have hriem : ∀ j ∈ Finset.range M,
        ∫ t in (gridPt a b M j)..(gridPt a b M (j + 1)), ‖γ' t‖ ≤
          (‖γ' (gridPt a b M j)‖ + ε) * ((b - a) / (M : ℝ)) := by
      intro j hj
      have hj' : j < M := Finset.mem_range.mp hj
      have hsub := gridPt_Icc_subset hab hM_pos hj'
      set t₀ := gridPt a b M j
      set t₁ := gridPt a b M (j + 1)
      have hle : t₀ ≤ t₁ := gridPt_mono hab M (Nat.le_succ j)
      have hlen : t₁ - t₀ = (b - a) / (M : ℝ) := gridPt_sub_succ a b M j
      have ht0_mem : t₀ ∈ Icc a b := hsub (left_mem_Icc.mpr hle)
      have hi1 : IntervalIntegrable (fun t => ‖γ' t‖) volume t₀ t₁ := by
        have hsub_u : uIcc t₀ t₁ ⊆ Icc a b := by rw [uIcc_of_le hle]; exact hsub
        exact (hcont'.norm.mono hsub_u).intervalIntegrable
      have hdiff_le : ∀ t ∈ Icc t₀ t₁, ‖γ' t‖ ≤ ‖γ' t₀‖ + ε := by
        intro t ht
        have hdist : dist t t₀ < δ := by
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
          linarith [ht.2, hlen]
        have h1 : ‖γ' t - γ' t₀‖ < ε := by
          simpa [dist_eq_norm] using hδ t (hsub ht) t₀ ht0_mem hdist
        have h2 : |‖γ' t‖ - ‖γ' t₀‖| ≤ ‖γ' t - γ' t₀‖ := abs_norm_sub_norm_le _ _
        rw [abs_le] at h2
        linarith
      have h := intervalIntegral.integral_mono_on hle hi1 intervalIntegrable_const hdiff_le
      rw [intervalIntegral.integral_const, smul_eq_mul, hlen] at h
      linarith
    rw [hausdorffMeasure_one_image_grid_sum hab hM_pos hcont hinj]
    have hsum_step : ∑ _j ∈ Finset.range M, ((b - a) / (M : ℝ)) = b - a := by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp
    calc ENNReal.ofReal ((∫ t in a..b, ‖γ' t‖) - 2 * ε * (b - a))
        ≤ ENNReal.ofReal (∑ j ∈ Finset.range M,
            max 0 (‖γ' (gridPt a b M j)‖ - ε) * ((b - a) / (M : ℝ))) := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [hint_grid]
          have h1 : ∑ j ∈ Finset.range M,
              (∫ t in (gridPt a b M j)..(gridPt a b M (j + 1)), ‖γ' t‖) -
              2 * ε * (b - a) =
              ∑ j ∈ Finset.range M,
                ((∫ t in (gridPt a b M j)..(gridPt a b M (j + 1)), ‖γ' t‖) -
                  2 * ε * ((b - a) / (M : ℝ))) := by
            rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_step]
          rw [h1]
          refine Finset.sum_le_sum fun j hj => ?_
          have hr := hriem j hj
          have hm : ‖γ' (gridPt a b M j)‖ - ε ≤ max 0 (‖γ' (gridPt a b M j)‖ - ε) :=
            le_max_right _ _
          nlinarith
      _ = ∑ j ∈ Finset.range M,
            ENNReal.ofReal (max 0 (‖γ' (gridPt a b M j)‖ - ε) * ((b - a) / (M : ℝ))) := by
          rw [ENNReal.ofReal_sum_of_nonneg]
          intro j _; exact mul_nonneg (le_max_left _ _) (le_of_lt hstep_pos)
      _ ≤ ∑ j ∈ Finset.range M,
            (μH[1] : Measure ℂ) (γ '' Icc (gridPt a b M j) (gridPt a b M (j + 1))) :=
          Finset.sum_le_sum fun j hj => hcell j hj
  by_cases htop : (μH[1] : Measure ℂ) (γ '' Icc a b) = ⊤
  · rw [htop]; exact le_top
  · rw [ENNReal.ofReal_le_iff_le_toReal htop]
    refine le_of_forall_pos_le_add fun η hη => ?_
    have hε : 0 < η / (2 * (b - a)) := div_pos hη (by linarith)
    have hlb := happrox _ hε
    rw [ENNReal.ofReal_le_iff_le_toReal htop] at hlb
    have hcancel : 2 * (η / (2 * (b - a))) * (b - a) = η := by
      have hba : b - a ≠ 0 := by linarith
      field_simp [hba]
    linarith

-- Section 2: Model petal parameterization for z^n - 1

private lemma hausdorffMeasure_one_image_Icc_le {a b : ℝ} (hab : a ≤ b)
    {γ γ' : ℝ → ℂ} (hinj : InjOn γ (Icc a b))
    (hderiv : ∀ t ∈ Icc a b, HasDerivAt γ (γ' t) t)
    (hcont' : ContinuousOn γ' (Icc a b)) :
    (μH[1] : Measure ℂ) (γ '' Icc a b) ≤ ENNReal.ofReal (∫ t in a..b, ‖γ' t‖) := by
  have hcont : ContinuousOn γ (Icc a b) := fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
  rcases eq_or_lt_of_le hab with rfl | hlt
  · rw [Icc_self, image_singleton, hausdorffMeasure_one_finite_eq_zero (finite_singleton _)]
    exact bot_le
  have happrox : ∀ ε > 0,
      (μH[1] : Measure ℂ) (γ '' Icc a b) ≤ ENNReal.ofReal ((∫ t in a..b, ‖γ' t‖) + 2 * ε * (b - a)) := by
    intro ε hε
    have huc : UniformContinuousOn γ' (Icc a b) := isCompact_Icc.uniformContinuousOn_of_continuous hcont'
    rw [Metric.uniformContinuousOn_iff] at huc
    obtain ⟨δ, hδ_pos, hδ⟩ := huc ε hε
    obtain ⟨M, hM_gt⟩ := exists_nat_gt ((b - a) / δ)
    have hM_pos : 0 < M := by
      have : (0 : ℝ) < (b - a) / δ := div_pos (sub_pos.mpr hlt) hδ_pos
      exact Nat.cast_pos.mp (this.trans hM_gt)
    have hstep_pos : 0 < (b - a) / (M : ℝ) := div_pos (sub_pos.mpr hlt) (Nat.cast_pos.mpr hM_pos)
    have hstep_lt : (b - a) / (M : ℝ) < δ := by
      rw [div_lt_iff₀ (Nat.cast_pos.mpr hM_pos)]
      have := (div_lt_iff₀ hδ_pos).mp hM_gt
      linarith
    have hcell : ∀ j ∈ Finset.range M,
        (μH[1] : Measure ℂ) (γ '' Icc (gridPt a b M j) (gridPt a b M (j + 1))) ≤
          ENNReal.ofReal ((‖γ' (gridPt a b M j)‖ + ε) * ((b - a) / (M : ℝ))) := by
      intro j hj
      have hj' : j < M := Finset.mem_range.mp hj
      have hsub := gridPt_Icc_subset hab hM_pos hj'
      set t₀ := gridPt a b M j
      set t₁ := gridPt a b M (j + 1)
      have hlen : t₁ - t₀ = (b - a) / (M : ℝ) := gridPt_sub_succ a b M j
      have ht0_mem : t₀ ∈ Icc a b := hsub (left_mem_Icc.mpr (by linarith))
      have hderiv_bound : ∀ t ∈ Icc t₀ t₁, ‖deriv γ t‖ ≤ ‖γ' t₀‖ + ε := by
        intro t ht
        rw [(hderiv t (hsub ht)).deriv]
        have hdist : dist t t₀ < δ := by
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
          linarith [ht.2, hlen]
        have h1 : ‖γ' t - γ' t₀‖ < ε := by
          simpa [dist_eq_norm] using hδ t (hsub ht) t₀ ht0_mem hdist
        have h2 : |‖γ' t‖ - ‖γ' t₀‖| ≤ ‖γ' t - γ' t₀‖ := abs_norm_sub_norm_le _ _
        rw [abs_le] at h2
        linarith
      have hlip : LipschitzOnWith (Real.toNNReal (‖γ' t₀‖ + ε)) γ (Icc t₀ t₁) := by
        refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
        rw [dist_eq_norm, dist_eq_norm,
          Real.coe_toNNReal _ (by linarith [norm_nonneg (γ' t₀)])]
        exact (convex_Icc t₀ t₁).norm_image_sub_le_of_norm_deriv_le
          (fun t ht => (hderiv t (hsub ht)).differentiableAt) hderiv_bound hy hx
      have h1 := hlip.hausdorffMeasure_image_le zero_le_one
      rw [ENNReal.rpow_one, hausdorffMeasure_real, Real.volume_Icc, hlen] at h1
      have hcoe : ((Real.toNNReal (‖γ' t₀‖ + ε) : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal (‖γ' t₀‖ + ε) := rfl
      rw [hcoe, ← ENNReal.ofReal_mul (by linarith [norm_nonneg (γ' t₀)])] at h1
      exact h1
    have hint_grid : ∫ t in a..b, ‖γ' t‖ =
        ∑ j ∈ Finset.range M, ∫ t in (gridPt a b M j)..(gridPt a b M (j + 1)), ‖γ' t‖ := by
      have h := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (f := fun t => ‖γ' t‖)
        (a := gridPt a b M) (n := M) fun j hj => by
          have hsub_u : uIcc (gridPt a b M j) (gridPt a b M (j + 1)) ⊆ Icc a b := by
            rw [uIcc_of_le (gridPt_mono hab M (Nat.le_succ j))]
            exact gridPt_Icc_subset hab hM_pos hj
          exact (hcont'.norm.mono hsub_u).intervalIntegrable
      rw [gridPt_zero, gridPt_end a b hM_pos] at h
      exact h.symm
    have hriem : ∀ j ∈ Finset.range M,
        (‖γ' (gridPt a b M j)‖ - ε) * ((b - a) / (M : ℝ)) ≤
          ∫ t in (gridPt a b M j)..(gridPt a b M (j + 1)), ‖γ' t‖ := by
      intro j hj
      have hj' : j < M := Finset.mem_range.mp hj
      have hsub := gridPt_Icc_subset hab hM_pos hj'
      set t₀ := gridPt a b M j
      set t₁ := gridPt a b M (j + 1)
      have hle : t₀ ≤ t₁ := gridPt_mono hab M (Nat.le_succ j)
      have hlen : t₁ - t₀ = (b - a) / (M : ℝ) := gridPt_sub_succ a b M j
      have ht0_mem : t₀ ∈ Icc a b := hsub (left_mem_Icc.mpr hle)
      have hi1 : IntervalIntegrable (fun t => ‖γ' t‖) volume t₀ t₁ := by
        have hsub_u : uIcc t₀ t₁ ⊆ Icc a b := by rw [uIcc_of_le hle]; exact hsub
        exact (hcont'.norm.mono hsub_u).intervalIntegrable
      have hdiff_ge : ∀ t ∈ Icc t₀ t₁, ‖γ' t₀‖ - ε ≤ ‖γ' t‖ := by
        intro t ht
        have hdist : dist t t₀ < δ := by
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
          linarith [ht.2, hlen]
        have h1 : ‖γ' t - γ' t₀‖ < ε := by
          simpa [dist_eq_norm] using hδ t (hsub ht) t₀ ht0_mem hdist
        have h2 : |‖γ' t‖ - ‖γ' t₀‖| ≤ ‖γ' t - γ' t₀‖ := abs_norm_sub_norm_le _ _
        rw [abs_le] at h2
        linarith
      have h := intervalIntegral.integral_mono_on hle intervalIntegrable_const hi1 hdiff_ge
      rw [intervalIntegral.integral_const, smul_eq_mul, hlen] at h
      linarith
    rw [hausdorffMeasure_one_image_grid_sum hab hM_pos hcont hinj]
    have hsum_step : ∑ _j ∈ Finset.range M, ((b - a) / (M : ℝ)) = b - a := by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp
    calc ∑ j ∈ Finset.range M,
            (μH[1] : Measure ℂ) (γ '' Icc (gridPt a b M j) (gridPt a b M (j + 1)))
        ≤ ∑ j ∈ Finset.range M,
            ENNReal.ofReal ((‖γ' (gridPt a b M j)‖ + ε) * ((b - a) / (M : ℝ))) :=
          Finset.sum_le_sum fun j hj => hcell j hj
      _ = ENNReal.ofReal (∑ j ∈ Finset.range M,
            (‖γ' (gridPt a b M j)‖ + ε) * ((b - a) / (M : ℝ))) := by
          rw [← ENNReal.ofReal_sum_of_nonneg]
          intro j _; exact mul_nonneg (by linarith [norm_nonneg (γ' (gridPt a b M j))]) (le_of_lt hstep_pos)
      _ ≤ ENNReal.ofReal ((∫ t in a..b, ‖γ' t‖) + 2 * ε * (b - a)) := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [hint_grid]
          have h1 : ∑ j ∈ Finset.range M,
              (∫ t in (gridPt a b M j)..(gridPt a b M (j + 1)), ‖γ' t‖) +
              2 * ε * (b - a) =
              ∑ j ∈ Finset.range M,
                ((∫ t in (gridPt a b M j)..(gridPt a b M (j + 1)), ‖γ' t‖) +
                  2 * ε * ((b - a) / (M : ℝ))) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsum_step]
          rw [h1]
          refine Finset.sum_le_sum fun j hj => ?_
          have hr := hriem j hj
          nlinarith
  have hfin : (μH[1] : Measure ℂ) (γ '' Icc a b) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (happrox 1 zero_lt_one)
  rw [← ENNReal.ofReal_toReal hfin]
  refine ENNReal.ofReal_le_ofReal ?_
  refine le_of_forall_pos_le_add fun η hη => ?_
  have hε : 0 < η / (2 * (b - a)) := div_pos hη (by linarith)
  have hub := happrox _ hε
  rw [← ENNReal.ofReal_toReal hfin] at hub
  have hle := (ENNReal.ofReal_le_ofReal_iff (by
    have hint_nn : 0 ≤ ∫ t in a..b, ‖γ' t‖ :=
      intervalIntegral.integral_nonneg hab fun t _ => norm_nonneg _
    nlinarith)).mp hub
  have hcancel : 2 * (η / (2 * (b - a))) * (b - a) = η := by
    have hba : b - a ≠ 0 := by linarith
    field_simp [hba]
  linarith

private lemma hausdorffMeasure_one_image_Icc_eq {a b : ℝ} (hab : a ≤ b)
    {γ γ' : ℝ → ℂ} (hinj : InjOn γ (Icc a b))
    (hderiv : ∀ t ∈ Icc a b, HasDerivAt γ (γ' t) t)
    (hcont' : ContinuousOn γ' (Icc a b)) :
    (μH[1] : Measure ℂ) (γ '' Icc a b) = ∫⁻ t in Icc a b, ENNReal.ofReal ‖γ' t‖ := by
  have heq : (μH[1] : Measure ℂ) (γ '' Icc a b) = ENNReal.ofReal (∫ t in a..b, ‖γ' t‖) :=
    le_antisymm (hausdorffMeasure_one_image_Icc_le hab hinj hderiv hcont')
      (le_hausdorffMeasure_one_image_Icc hab hinj hderiv hcont')
  rw [heq, intervalIntegral.integral_of_le hab]
  have hint : IntegrableOn (fun t => ‖γ' t‖) (Ioc a b) volume :=
    (hcont'.norm.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  rw [ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun t => norm_nonneg _)]
  exact setLIntegral_congr Ioc_ae_eq_Icc

private lemma hausdorffMeasure_one_image_Ioo_eq {a b : ℝ} (hab : a < b)
    {γ γ' : ℝ → ℂ} (hinj : InjOn γ (Ioo a b))
    (hderiv : ∀ t ∈ Ioo a b, HasDerivAt γ (γ' t) t)
    (hcont' : ContinuousOn γ' (Ioo a b)) :
    MeasurableSet (γ '' Ioo a b) ∧
    (μH[1] : Measure ℂ) (γ '' Ioo a b) = ∫⁻ t in Ioo a b, ENNReal.ofReal ‖γ' t‖ := by
  let c : ℕ → ℝ := fun k => a + (b - a) / ((k : ℝ) + 3)
  let d : ℕ → ℝ := fun k => b - (b - a) / ((k : ℝ) + 3)
  have hsub : ∀ k, Icc (c k) (d k) ⊆ Ioo a b := by
    intro k t ht
    have hpos : 0 < (b - a) / ((k : ℝ) + 3) := div_pos (sub_pos.mpr hab) (by positivity)
    exact ⟨lt_of_lt_of_le (by linarith [ht.1]) ht.1, lt_of_le_of_lt ht.2 (by linarith [ht.2])⟩
  have hcd : ∀ k, c k ≤ d k := by
    intro k
    have h1 : (b - a) / ((k : ℝ) + 3) ≤ (b - a) / 3 := by
      gcongr; linarith
    dsimp only [c, d]; linarith
  have hmono : Monotone (fun k => Icc (c k) (d k)) := by
    intro j k hjk t ht
    have hle : (b - a) / ((k : ℝ) + 3) ≤ (b - a) / ((j : ℝ) + 3) := by
      gcongr
    exact ⟨by dsimp only [c] at *; linarith [ht.1], by dsimp only [d] at *; linarith [ht.2]⟩
  have hunion : (⋃ k : ℕ, Icc (c k) (d k)) = Ioo a b := by
    refine Subset.antisymm (iUnion_subset hsub) fun t ht => ?_
    rw [mem_iUnion]
    have hmin : 0 < min (t - a) (b - t) := lt_min (sub_pos.mpr ht.1) (sub_pos.mpr ht.2)
    obtain ⟨k, hk⟩ := exists_nat_gt ((b - a) / min (t - a) (b - t))
    refine ⟨k, ?_, ?_⟩
    · have hlt : (b - a) / ((k : ℝ) + 3) < min (t - a) (b - t) := by
        rw [div_lt_iff₀ (by positivity)]
        have h1 := (div_lt_iff₀ hmin).mp hk
        nlinarith
      dsimp only [c]
      linarith [min_le_left (t - a) (b - t)]
    · have hlt : (b - a) / ((k : ℝ) + 3) < min (t - a) (b - t) := by
        rw [div_lt_iff₀ (by positivity)]
        have h1 := (div_lt_iff₀ hmin).mp hk
        nlinarith
      dsimp only [d]
      linarith [min_le_right (t - a) (b - t)]
  have himg_union : γ '' Ioo a b = ⋃ k : ℕ, γ '' Icc (c k) (d k) := by
    rw [← hunion, image_iUnion]
  have hmeas : MeasurableSet (γ '' Ioo a b) := by
    rw [himg_union]
    refine MeasurableSet.iUnion fun k => ?_
    have hcont_k : ContinuousOn γ (Icc (c k) (d k)) :=
      fun t ht => (hderiv t (hsub k ht)).continuousAt.continuousWithinAt
    exact (isCompact_Icc.image_of_continuousOn hcont_k).isClosed.measurableSet
  refine ⟨hmeas, ?_⟩
  have hmono_img : Monotone (fun k => γ '' Icc (c k) (d k)) :=
    fun j k hjk => image_mono (hmono hjk)
  rw [himg_union, hmono_img.measure_iUnion]
  have hstep : ∀ k, (μH[1] : Measure ℂ) (γ '' Icc (c k) (d k)) =
      ∫⁻ t in Icc (c k) (d k), ENNReal.ofReal ‖γ' t‖ := fun k =>
    hausdorffMeasure_one_image_Icc_eq (hcd k) (hinj.mono (hsub k))
      (fun t ht => hderiv t (hsub k ht)) (hcont'.mono (hsub k))
  simp_rw [hstep]
  have hlint_eq : ∀ k, ∫⁻ t in Icc (c k) (d k), ENNReal.ofReal ‖γ' t‖ =
      ∫⁻ t : ℝ, (Icc (c k) (d k)).indicator (fun s => ENNReal.ofReal ‖γ' s‖) t :=
    fun k => (lintegral_indicator measurableSet_Icc _).symm
  simp_rw [hlint_eq]
  rw [← lintegral_iSup']
  · rw [← lintegral_indicator measurableSet_Ioo]
    congr 1; ext t
    by_cases ht : t ∈ Ioo a b
    · rw [indicator_of_mem ht]
      have ht' := hunion ▸ ht
      obtain ⟨k₀, hk₀⟩ := mem_iUnion.mp ht'
      refine le_antisymm ?_ (le_iSup_of_le k₀ (by rw [indicator_of_mem hk₀]))
      refine iSup_le fun k => ?_
      by_cases hk : t ∈ Icc (c k) (d k)
      · rw [indicator_of_mem hk]
      · rw [indicator_of_notMem hk]; exact bot_le
    · rw [indicator_of_notMem ht]
      refine le_antisymm (iSup_le fun k => ?_) bot_le
      have hnot : t ∉ Icc (c k) (d k) := fun hk => ht (hsub k hk)
      rw [indicator_of_notMem hnot]
  · intro k
    have hcont_k : ContinuousOn (fun s => ENNReal.ofReal ‖γ' s‖) (Icc (c k) (d k)) :=
      ENNReal.continuous_ofReal.comp_continuousOn (hcont'.norm.mono (hsub k))
    exact (aemeasurable_indicator_iff measurableSet_Icc).mpr (hcont_k.aemeasurable measurableSet_Icc)
  · exact ae_of_all _ fun t j k hjk =>
      indicator_le_indicator_of_subset (hmono hjk) (fun _ => bot_le) t


-- Section 3a: Complex derivative helpers

private noncomputable def complexMulEquiv (c : ℂ) (hc : c ≠ 0) : ℂ ≃L[ℝ] ℂ :=
  (ContinuousLinearEquiv.unitsEquivAut ℂ (Units.mk0 c hc)).restrictScalars ℝ

private lemma hasStrictFDerivAt_of_complex_hasStrictDerivAt {f : ℂ → ℂ} {f' z : ℂ}
    (hf : HasStrictDerivAt f f' z) (hne : f' ≠ 0) :
    HasStrictFDerivAt f (complexMulEquiv f' hne : ℂ →L[ℝ] ℂ) z := by
  have h1 : HasStrictFDerivAt f ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) f').restrictScalars ℝ) z :=
    hf.hasStrictFDerivAt.restrictScalars ℝ
  convert h1 using 1
  ext v
  simp [complexMulEquiv, mul_comm]

private lemma poly_derivative_ne_zero {n : ℕ} (hn : 2 ≤ n) {Q : ℂ[X]}
    (hQm : Q.Monic) (hQd : Q.natDegree = n) : Q.derivative ≠ 0 := by
  intro h0
  have hsub : n - 1 + 1 = n := by omega
  have hc : (derivative Q).coeff (n - 1) = (n : ℂ) := by
    have h1 : (derivative Q).coeff (n - 1) = Q.coeff n * (n : ℂ) := by
      rw [Polynomial.coeff_derivative, hsub]
      have hcast : ((n - 1 : ℕ) : ℂ) + 1 = (n : ℂ) := by exact_mod_cast hsub
      rw [hcast]
    rw [h1, ← hQd, hQm.coeff_natDegree, one_mul]
  rw [h0, Polynomial.coeff_zero] at hc
  exact Nat.cast_ne_zero.mpr (by omega) hc.symm

private lemma poly_norm_bound_of_eval_le {Q : ℂ[X]} (hQm : Q.Monic) (hQd : 1 ≤ Q.natDegree)
    (M : ℝ) (hM : 0 ≤ M) :
    ∃ R : ℝ, 0 < R ∧ ∀ z : ℂ, ‖Q.eval z‖ ≤ M → ‖z‖ ≤ R := by
  set n := Q.natDegree
  set K := ∑ k ∈ Finset.range n, ‖Q.coeff k‖
  have hK : 0 ≤ K := Finset.sum_nonneg fun _ _ => norm_nonneg _
  refine ⟨max 1 (M + K + 1), by positivity, fun z hz => ?_⟩
  by_contra hgt
  push Not at hgt
  have hz1 : 1 ≤ ‖z‖ := le_of_lt ((le_max_left _ _).trans_lt hgt)
  have hzMK : M + K + 1 < ‖z‖ := (le_max_right _ _).trans_lt hgt
  have hsum : Q.eval z = z ^ n + ∑ k ∈ Finset.range n, Q.coeff k * z ^ k := by
    have h := congr_arg (Polynomial.eval z) hQm.as_sum
    simpa [n, Polynomial.eval_finsetSum] using h
  have hle : ‖z ^ n‖ ≤ ‖Q.eval z‖ + ∑ k ∈ Finset.range n, ‖Q.coeff k * z ^ k‖ := by
    calc ‖z ^ n‖
        = ‖Q.eval z - ∑ k ∈ Finset.range n, Q.coeff k * z ^ k‖ := by rw [hsum, add_sub_cancel_right]
      _ ≤ ‖Q.eval z‖ + ‖∑ k ∈ Finset.range n, Q.coeff k * z ^ k‖ := norm_sub_le _ _
      _ ≤ ‖Q.eval z‖ + ∑ k ∈ Finset.range n, ‖Q.coeff k * z ^ k‖ := by
          gcongr; exact norm_sum_le _ _
  have hterm : ∑ k ∈ Finset.range n, ‖Q.coeff k * z ^ k‖ ≤ K * ‖z‖ ^ (n - 1) := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun k hk => ?_
    rw [norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hz1 (Nat.le_sub_one_of_lt (Finset.mem_range.mp hk)))
      (norm_nonneg _)
  have hpow1 : (1 : ℝ) ≤ ‖z‖ ^ (n - 1) := one_le_pow₀ hz1
  have hpow : ‖z‖ ^ n = ‖z‖ * ‖z‖ ^ (n - 1) := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ, mul_comm]
  rw [norm_pow, hpow] at hle
  nlinarith

private lemma poly_roots_sub_C_nodup {n : ℕ} (hn : 1 ≤ n) {Q : ℂ[X]}
    (hQd : Q.natDegree = n) {w : ℂ}
    (hreg : ∀ z : ℂ, Q.eval z = w → Q.derivative.eval z ≠ 0) :
    (Q - C w).roots.Nodup ∧ (Q - C w).roots.card = n := by
  have hdeg : (Q - C w).natDegree = n := by
    rw [sub_eq_add_neg, ← Polynomial.C_neg]
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt]
    · exact hQd
    · rw [Polynomial.natDegree_C]; omega
  have hne : Q - C w ≠ 0 := by
    intro h0
    rw [h0, Polynomial.natDegree_zero] at hdeg
    omega
  have hcard : (Q - C w).roots.card = n := by
    rw [← hdeg]
    exact (IsAlgClosed.splits (Q - C w)).natDegree_eq_card_roots.symm
  refine ⟨?_, hcard⟩
  rw [Multiset.nodup_iff_count_le_one]
  intro z
  rw [Polynomial.count_roots]
  by_contra hgt
  push Not at hgt
  have hmul : 2 ≤ (Q - C w).rootMultiplicity z := hgt
  have hdvd : (X - C z) ^ 2 ∣ Q - C w :=
    (Polynomial.le_rootMultiplicity_iff hne).1 hmul
  obtain ⟨q, hq⟩ := hdvd
  have hqz : Q.eval z = w := by
    have h0 := congr_arg (Polynomial.eval z) hq
    simp at h0
    exact sub_eq_zero.mp h0
  have hd := congr_arg Polynomial.derivative hq
  simp only [Polynomial.derivative_sub, Polynomial.derivative_C, sub_zero,
    Polynomial.derivative_mul, Polynomial.derivative_pow, Polynomial.derivative_X,
    mul_one] at hd
  have hdz := congr_arg (Polynomial.eval z) hd
  simp at hdz
  exact hreg z hqz hdz

private lemma poly_regular_roots_equiv {n : ℕ} (hn : 1 ≤ n) {Q : ℂ[X]}
    (hQd : Q.natDegree = n) {w : ℂ}
    (hreg : ∀ z : ℂ, Q.eval z = w → Q.derivative.eval z ≠ 0) :
    ∃ z : Fin n → ℂ, Function.Injective z ∧
      (∀ j, Q.eval (z j) = w) ∧
      (∀ u : ℂ, Q.eval u = w → ∃ j, z j = u) ∧
      ((Q - C w).roots.map (fun u => (‖Q.derivative.eval u‖)⁻¹)).sum =
        ∑ j : Fin n, (‖Q.derivative.eval (z j)‖)⁻¹ := by
  obtain ⟨hnodup, hcard⟩ := poly_roots_sub_C_nodup hn hQd hreg
  have hne : Q - C w ≠ 0 := by
    intro h0
    rw [h0, Polynomial.roots_zero, Multiset.card_zero] at hcard
    omega
  obtain ⟨l, hl⟩ := Quotient.exists_rep (Q - C w).roots
  have hl' : (l : Multiset ℂ) = (Q - C w).roots := hl
  have hlen : l.length = n := by
    have : (l : Multiset ℂ).card = n := by rw [hl', hcard]
    simpa using this
  have hlnodup : l.Nodup := by
    rw [← Multiset.coe_nodup, hl']
    exact hnodup
  let z : Fin n → ℂ := fun j => l[j.1]'(by omega)
  have hofFn : (List.ofFn z : Multiset ℂ) = (Q - C w).roots := by
    rw [← hl']
    congr 1
    apply List.ext_getElem
    · simp [hlen]
    · intro i h1 h2
      simp [z]
  have hinj : Function.Injective z := by
    intro i j hij
    have h1 : (⟨i.1, by omega⟩ : Fin l.length) = ⟨j.1, by omega⟩ :=
      List.nodup_iff_injective_getElem.mp hlnodup hij
    exact Fin.ext (by simpa using congr_arg Fin.val h1)
  have heval : ∀ j, Q.eval (z j) = w := by
    intro j
    have hmem : z j ∈ (Q - C w).roots := by
      rw [← hofFn]
      exact Multiset.mem_coe.mpr (List.mem_ofFn.mpr ⟨j, rfl⟩)
    rw [Polynomial.mem_roots hne, Polynomial.IsRoot.def, Polynomial.eval_sub,
      Polynomial.eval_C, sub_eq_zero] at hmem
    exact hmem
  have hsurj : ∀ u : ℂ, Q.eval u = w → ∃ j, z j = u := by
    intro u hu
    have hmem : u ∈ (Q - C w).roots := by
      rw [Polynomial.mem_roots hne, Polynomial.IsRoot.def, Polynomial.eval_sub,
        Polynomial.eval_C, hu, sub_self]
    rw [← hofFn] at hmem
    exact List.mem_ofFn.mp (Multiset.mem_coe.mp hmem)
  have hsum : ((Q - C w).roots.map (fun u => (‖Q.derivative.eval u‖)⁻¹)).sum =
      ∑ j : Fin n, (‖Q.derivative.eval (z j)‖)⁻¹ := by
    rw [← hofFn]
    simp [List.map_ofFn, List.sum_ofFn]
  exact ⟨z, hinj, heval, hsurj, hsum⟩

private lemma poly_hasStrictDerivAt (Q : ℂ[X]) (z : ℂ) :
    HasStrictDerivAt (fun w : ℂ => Q.eval w) (Q.derivative.eval z) z := by
  induction Q using Polynomial.induction_on' with
  | add p q hp hq =>
    have h := hp.add hq
    have hfun : (fun w : ℂ => (p + q).eval w) = (fun w : ℂ => p.eval w + q.eval w) := by
      ext w; exact Polynomial.eval_add
    rw [hfun, Polynomial.derivative_add, Polynomial.eval_add]
    exact h
  | monomial k a =>
    have hpow : HasStrictDerivAt (fun w : ℂ => w ^ k) ((k : ℂ) * z ^ (k - 1)) z :=
      hasStrictDerivAt_pow k z
    have hmul := hpow.const_mul a
    have hfun : (fun w : ℂ => (monomial k a).eval w) = (fun w : ℂ => a * w ^ k) := by
      ext w; exact Polynomial.eval_monomial
    have hder : (derivative (monomial k a)).eval z = a * ((k : ℂ) * z ^ (k - 1)) := by
      rw [Polynomial.derivative_monomial, Polynomial.eval_monomial]
      ring
    rw [hfun, hder]
    exact hmul


-- Section 3: Polynomial root branches on regular arcs of the unit circle

private def unitCirc (t : ℝ) : ℂ :=
  Complex.exp ((t : ℂ) * Complex.I)

private def unitCirc' (t : ℝ) : ℂ :=
  Complex.I * Complex.exp ((t : ℂ) * Complex.I)

private lemma unitCirc_norm (t : ℝ) : ‖unitCirc t‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I t

private lemma unitCirc_continuous : Continuous unitCirc :=
  Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)

private lemma unitCirc'_continuous : Continuous unitCirc' :=
  continuous_const.mul unitCirc_continuous

private lemma unitCirc_hasStrictDerivAt (t : ℝ) :
    HasStrictDerivAt unitCirc (unitCirc' t) t := by
  have h1 : HasStrictDerivAt (fun s : ℝ => (s : ℂ) * Complex.I) Complex.I t := by
    simpa using (Complex.ofRealCLM.hasStrictDerivAt (x := t)).mul_const Complex.I
  have h2 := (Complex.hasStrictDerivAt_exp ((t : ℂ) * Complex.I)).comp t h1
  rw [mul_comm (Complex.exp _) Complex.I] at h2
  exact h2

private lemma unitCirc_norm_sub_le (s t : ℝ) : ‖unitCirc s - unitCirc t‖ ≤ |s - t| := by
  have h := convex_univ.norm_image_sub_le_of_norm_deriv_le (C := 1)
    (fun x _ => (unitCirc_hasStrictDerivAt x).hasDerivAt.differentiableAt)
    (fun x _ => by
      rw [(unitCirc_hasStrictDerivAt x).hasDerivAt.deriv]
      simp [unitCirc', Complex.norm_exp_ofReal_mul_I])
    (mem_univ t) (mem_univ s)
  simpa [Real.norm_eq_abs] using h

private lemma unitCirc_injOn_Ioo : InjOn unitCirc (Ioo (0 : ℝ) (2 * Real.pi)) := by
  intro s hs t ht heq
  rw [unitCirc, unitCirc, Complex.exp_eq_exp_iff_exists_int] at heq
  obtain ⟨k, hk⟩ := heq
  have hk' : ((s : ℂ) - (t : ℂ) - (k : ℂ) * (2 * Real.pi)) * Complex.I = 0 := by
    linear_combination hk
  have hzero : (s : ℂ) - (t : ℂ) - (k : ℂ) * (2 * Real.pi) = 0 :=
    (mul_eq_zero.mp hk').resolve_right Complex.I_ne_zero
  have hreal : s - t - (k : ℝ) * (2 * Real.pi) = 0 := by
    have := congr_arg Complex.re hzero
    simpa using this
  have hlt1 : -(2 * Real.pi) < s - t := by linarith [hs.1, ht.2]
  have hlt2 : s - t < 2 * Real.pi := by linarith [hs.2, ht.1]
  have hk_lt1 : (-1 : ℝ) < (k : ℝ) := by nlinarith [Real.pi_pos]
  have hk_lt2 : (k : ℝ) < (1 : ℝ) := by nlinarith [Real.pi_pos]
  have hk0 : k = 0 := by
    have h1 : (-1 : ℤ) < k := by exact_mod_cast hk_lt1
    have h2 : k < (1 : ℤ) := by exact_mod_cast hk_lt2
    omega
  subst hk0
  simp at hreal
  linarith

private lemma exists_unitCirc_of_norm_eq_one {w : ℂ} (hw : ‖w‖ = 1) :
    ∃ t ∈ Ico (0 : ℝ) (2 * Real.pi), unitCirc t = w := by
  have hexp : Complex.exp ((w.arg : ℂ) * Complex.I) = w := by
    have h := Complex.norm_mul_exp_arg_mul_I w
    rw [hw, Complex.ofReal_one, one_mul] at h
    exact h
  by_cases harg : 0 ≤ w.arg
  · refine ⟨w.arg, ⟨harg, lt_of_le_of_lt (Complex.arg_le_pi w) (by linarith [Real.pi_pos])⟩, hexp⟩
  · push Not at harg
    refine ⟨w.arg + 2 * Real.pi, ⟨by linarith [Complex.neg_pi_lt_arg w], by linarith⟩, ?_⟩
    rw [unitCirc, Complex.ofReal_add, add_mul, Complex.exp_add]
    have h2pi : Complex.exp (((2 * Real.pi : ℝ) : ℂ) * Complex.I) = 1 := by
      push_cast
      exact Complex.exp_two_pi_mul_I
    rw [h2pi, mul_one]
    exact hexp

private lemma local_branches_at_reg_circ {n : ℕ} (hn : 1 ≤ n) {Q : ℂ[X]}
    (hQm : Q.Monic) (hQd : Q.natDegree = n) {a b r₀ : ℝ} (hr₀ : r₀ ∈ Ioo a b)
    (hreg : ∀ z : ℂ, Q.eval z = unitCirc r₀ → Q.derivative.eval z ≠ 0) :
    ∃ (δ : ℝ) (ψ : Fin n → ℝ → ℂ), 0 < δ ∧ Ioo (r₀ - δ) (r₀ + δ) ⊆ Ioo a b ∧
      (∀ j, ContinuousOn (ψ j) (Ioo (r₀ - δ) (r₀ + δ))) ∧
      (∀ j, ∀ r ∈ Ioo (r₀ - δ) (r₀ + δ), Q.eval (ψ j r) = unitCirc r) ∧
      (∀ r ∈ Ioo (r₀ - δ) (r₀ + δ), Function.Injective (fun j => ψ j r)) ∧
      (∀ r ∈ Ioo (r₀ - δ) (r₀ + δ), ∀ z : ℂ, Q.eval z = unitCirc r → ∃ j, ψ j r = z) := by
  obtain ⟨z, hinj, heval, hsurj, -⟩ := poly_regular_roots_equiv hn hQd hreg
  let hf : ∀ j : Fin n, HasStrictFDerivAt (fun w => Q.eval w)
      (complexMulEquiv (Q.derivative.eval (z j)) (hreg (z j) (heval j)) : ℂ →L[ℝ] ℂ) (z j) :=
    fun j => hasStrictFDerivAt_of_complex_hasStrictDerivAt
      (poly_hasStrictDerivAt Q (z j)) (hreg (z j) (heval j))
  let e : Fin n → OpenPartialHomeomorph ℂ ℂ := fun j =>
    (hf j).toOpenPartialHomeomorph (fun w => Q.eval w)
  have he_src : ∀ j, z j ∈ (e j).source := fun j =>
    (hf j).mem_toOpenPartialHomeomorph_source
  have he_coe : ∀ j w, e j w = Q.eval w := fun j w =>
    congr_fun (hf j).toOpenPartialHomeomorph_coe w
  have he_symm_apply : ∀ j w, w ∈ (e j).target → Q.eval ((e j).symm w) = w := fun j w hw => by
    rw [← he_coe j ((e j).symm w)]
    exact (e j).right_inv hw
  have hε_exists : ∃ ε : ℝ, 0 < ε ∧
      (∀ j, Metric.ball (z j) ε ⊆ (e j).source) ∧
      (∀ i j, i ≠ j → Disjoint (Metric.ball (z i) ε) (Metric.ball (z j) ε)) := by
    have hε1 : ∀ j, ∃ ε > 0, Metric.ball (z j) ε ⊆ (e j).source := fun j =>
      Metric.isOpen_iff.mp (e j).open_source (z j) (he_src j)
    choose ε1 hε1_pos hε1_sub using hε1
    have hpair : ∀ i j : Fin n, ∃ d > 0, i ≠ j → d ≤ dist (z i) (z j) / 2 := by
      intro i j
      by_cases h : i = j
      · exact ⟨1, zero_lt_one, fun hne => absurd h hne⟩
      · refine ⟨dist (z i) (z j) / 2, by positivity [dist_pos.mpr (hinj.ne h)], fun _ => le_rfl⟩
    choose d hd_pos hd_le using hpair
    have hne_fin : (Finset.univ : Finset (Fin n)).Nonempty := by
      have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
      exact Finset.univ_nonempty
    let ε_src := (Finset.univ.image ε1).min' (hne_fin.image _)
    let ε_sep := ((Finset.univ ×ˢ Finset.univ).image (fun p : Fin n × Fin n => d p.1 p.2)).min'
      ((hne_fin.product hne_fin).image _)
    have hε_src_pos : 0 < ε_src := by
      rw [Finset.lt_min'_iff]
      rintro y hy
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hy
      exact hε1_pos j
    have hε_sep_pos : 0 < ε_sep := by
      rw [Finset.lt_min'_iff]
      rintro y hy
      obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp hy
      exact hd_pos p.1 p.2
    refine ⟨min ε_src ε_sep, lt_min hε_src_pos hε_sep_pos, ?_, ?_⟩
    · intro j
      refine (Metric.ball_subset_ball ?_).trans (hε1_sub j)
      exact (min_le_left _ _).trans (Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)))
    · intro i j hij
      rw [Set.disjoint_left]
      intro w hwi hwj
      have h1 : min ε_src ε_sep ≤ dist (z i) (z j) / 2 :=
        ((min_le_right _ _).trans (Finset.min'_le _ _
          (Finset.mem_image_of_mem (fun p : Fin n × Fin n => d p.1 p.2)
            (Finset.mem_univ (i, j))))).trans (hd_le i j hij)
      have htri := dist_triangle (z i) w (z j)
      rw [dist_comm w (z j)] at htri
      simp only [Metric.mem_ball, dist_comm w] at hwi hwj
      linarith
  obtain ⟨ε, hε_pos, hε_sub, hε_disj⟩ := hε_exists
  let Uj : Fin n → Set ℂ := fun j => (e j).target ∩ (e j).symm ⁻¹' Metric.ball (z j) ε
  have hUj_open : ∀ j, IsOpen (Uj j) := fun j =>
    (e j).continuousOn_symm.isOpen_inter_preimage (e j).open_target Metric.isOpen_ball
  have hUj_mem : ∀ j, unitCirc r₀ ∈ Uj j := fun j => by
    have ht : unitCirc r₀ ∈ (e j).target := by
      rw [← heval j, ← he_coe j]
      exact (e j).map_source (he_src j)
    refine ⟨ht, ?_⟩
    show (e j).symm (unitCirc r₀) ∈ Metric.ball (z j) ε
    rw [← heval j, ← he_coe j, (e j).left_inv (he_src j)]
    exact Metric.mem_ball_self hε_pos
  have hU_open : IsOpen (⋂ j : Fin n, Uj j) := isOpen_iInter_of_finite hUj_open
  have hU_mem : unitCirc r₀ ∈ ⋂ j : Fin n, Uj j := Set.mem_iInter.mpr hUj_mem
  obtain ⟨δ₁, hδ₁_pos, hδ₁_sub⟩ := Metric.isOpen_iff.mp hU_open (unitCirc r₀) hU_mem
  obtain ⟨R, hR_pos, hR_bound⟩ := poly_norm_bound_of_eval_le hQm (by omega) 1 (by norm_num)
  let K : Set ℂ := Metric.closedBall 0 R \ ⋃ j : Fin n, Metric.ball (z j) ε
  have hK_comp : IsCompact K :=
    (isCompact_closedBall (0 : ℂ) R).diff (isOpen_iUnion fun j => Metric.isOpen_ball)
  have hδ₂_exists : ∃ δ₂ > 0, ∀ w ∈ K, δ₂ ≤ ‖Q.eval w - unitCirc r₀‖ := by
    by_cases hKne : K.Nonempty
    · obtain ⟨w₀, hw₀K, hw₀min⟩ := hK_comp.exists_isMinOn hKne
        ((Q.continuous.sub continuous_const).norm.continuousOn)
      have hw₀_pos : 0 < ‖Q.eval w₀ - unitCirc r₀‖ := by
        rw [norm_pos_iff, sub_ne_zero]
        intro heq
        obtain ⟨j, hj⟩ := hsurj w₀ heq
        exact hw₀K.2 (Set.mem_iUnion.mpr ⟨j, by rw [← hj]; exact Metric.mem_ball_self hε_pos⟩)
      exact ⟨‖Q.eval w₀ - unitCirc r₀‖, hw₀_pos, fun w hw => hw₀min hw⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hKne
      exact ⟨1, zero_lt_one, fun w hw => by rw [hKne] at hw; exact hw.elim⟩
  obtain ⟨δ₂, hδ₂_pos, hδ₂_le⟩ := hδ₂_exists
  let δ := min (min (min (r₀ - a) (b - r₀)) δ₁) δ₂
  have hδ_pos : 0 < δ := by
    have ha : 0 < r₀ - a := sub_pos.mpr hr₀.1
    have hb : 0 < b - r₀ := sub_pos.mpr hr₀.2
    positivity
  let ψ : Fin n → ℝ → ℂ := fun j r => (e j).symm (unitCirc r)
  have hmemU : ∀ r ∈ Ioo (r₀ - δ) (r₀ + δ), unitCirc r ∈ ⋂ j : Fin n, Uj j := by
    intro r hr
    apply hδ₁_sub
    rw [Metric.mem_ball, Complex.dist_eq]
    have h0 := unitCirc_norm_sub_le r r₀
    have h1 : |r - r₀| < δ := abs_sub_lt_iff.mpr ⟨by linarith [hr.2], by linarith [hr.1]⟩
    have h2 : δ ≤ δ₁ := (min_le_left _ _).trans (min_le_right _ _)
    linarith
  refine ⟨δ, ψ, hδ_pos, ?_, ?_, ?_, ?_, ?_⟩
  · intro r hr
    have h1 : δ ≤ r₀ - a := ((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _)
    have h2 : δ ≤ b - r₀ := ((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _)
    exact ⟨by linarith [hr.1], by linarith [hr.2]⟩
  · intro j
    have hmap : MapsTo unitCirc (Ioo (r₀ - δ) (r₀ + δ)) (e j).target :=
      fun r hr => (Set.mem_iInter.mp (hmemU r hr) j).1
    exact (e j).continuousOn_symm.comp unitCirc_continuous.continuousOn hmap
  · intro j r hr
    exact he_symm_apply j (unitCirc r) (Set.mem_iInter.mp (hmemU r hr) j).1
  · intro r hr i j hij
    by_contra hne
    have hi : ψ i r ∈ Metric.ball (z i) ε := (Set.mem_iInter.mp (hmemU r hr) i).2
    have hj : ψ j r ∈ Metric.ball (z j) ε := (Set.mem_iInter.mp (hmemU r hr) j).2
    dsimp only at hij
    rw [hij] at hi
    exact Set.disjoint_left.mp (hε_disj i j hne) hi hj
  · intro r hr w hw
    have hdist : ‖Q.eval w - unitCirc r₀‖ < δ₂ := by
      rw [hw]
      have h0 := unitCirc_norm_sub_le r r₀
      have h1 : |r - r₀| < δ := abs_sub_lt_iff.mpr ⟨by linarith [hr.2], by linarith [hr.1]⟩
      have h2 : δ ≤ δ₂ := min_le_right _ _
      linarith
    have hwR : w ∈ Metric.closedBall (0 : ℂ) R := by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact hR_bound w (by rw [hw, unitCirc_norm])
    have hw_union : w ∈ ⋃ j : Fin n, Metric.ball (z j) ε := by
      by_contra hnot
      have := hδ₂_le w ⟨hwR, hnot⟩
      linarith
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hw_union
    refine ⟨j, ?_⟩
    have hw_src : w ∈ (e j).source := hε_sub j hj
    dsimp [ψ]
    rw [← hw, ← he_coe j w, (e j).left_inv hw_src]

private lemma clopen_subset_eq_univ_of_isPreconnected {X : Type*} [TopologicalSpace X]
    {S : Set X} (hS : IsPreconnected S) {A : Set S} (hA : IsClopen A) (hne : A.Nonempty) :
    A = Set.univ := by
  have : PreconnectedSpace S := isPreconnected_iff_preconnectedSpace.mp hS
  exact hA.eq_univ hne

private lemma unique_lift_on_uIcc_circ {Q : ℂ[X]} {a b r₀ c : ℝ}
    (hr₀ : r₀ ∈ Ioo a b) (hc : c ∈ Ioo a b)
    (hreg : ∀ r ∈ Ioo a b, ∀ z : ℂ, Q.eval z = unitCirc r → Q.derivative.eval z ≠ 0)
    {u v : ℝ → ℂ} (hu : ContinuousOn u (uIcc r₀ c)) (hv : ContinuousOn v (uIcc r₀ c))
    (hQu : ∀ r ∈ uIcc r₀ c, Q.eval (u r) = unitCirc r)
    (hQv : ∀ r ∈ uIcc r₀ c, Q.eval (v r) = unitCirc r)
    (heq₀ : u r₀ = v r₀) :
    ∀ r ∈ uIcc r₀ c, u r = v r := by
  let S : Set ℝ := uIcc r₀ c
  have hS_sub : S ⊆ Ioo a b := by
    intro r hr
    rw [Set.mem_uIcc] at hr
    rcases hr with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨lt_of_lt_of_le hr₀.1 h1, lt_of_le_of_lt h2 hc.2⟩
    · exact ⟨lt_of_lt_of_le hc.1 h1, lt_of_le_of_lt h2 hr₀.2⟩
  have hA_closed : IsClosed {r : S | u r.1 = v r.1} := by
    have hcu : Continuous (fun r : S => u r.1) := continuousOn_iff_continuous_domRestrict.mp hu
    have hcv : Continuous (fun r : S => v r.1) := continuousOn_iff_continuous_domRestrict.mp hv
    exact isClosed_eq hcu hcv
  have hA_open : IsOpen {r : S | u r.1 = v r.1} := by
    rw [isOpen_iff_mem_nhds]
    rintro ⟨r, hrS⟩ heq
    have hne : Q.derivative.eval (u r) ≠ 0 := hreg r (hS_sub hrS) (u r) (hQu r hrS)
    let hf := hasStrictFDerivAt_of_complex_hasStrictDerivAt (poly_hasStrictDerivAt Q (u r)) hne
    let e := hf.toOpenPartialHomeomorph (fun w => Q.eval w)
    have hsrc : u r ∈ e.source := hf.mem_toOpenPartialHomeomorph_source
    have hcu : Continuous (fun t : S => u t.1) := continuousOn_iff_continuous_domRestrict.mp hu
    have hcv : Continuous (fun t : S => v t.1) := continuousOn_iff_continuous_domRestrict.mp hv
    have hnbhd : {t : S | u t.1 ∈ e.source ∧ v t.1 ∈ e.source} ∈ 𝓝 (⟨r, hrS⟩ : S) := by
      refine Filter.inter_mem ?_ ?_
      · exact hcu.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds hsrc)
      · exact hcv.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds (by rw [← heq]; exact hsrc))
    refine Filter.mem_of_superset hnbhd ?_
    rintro ⟨t, htS⟩ ⟨htu, htv⟩
    have hcoe : ∀ w, e w = Q.eval w := fun w => congr_fun hf.toOpenPartialHomeomorph_coe w
    exact e.injOn htu htv (by rw [hcoe, hcoe, hQu t htS, hQv t htS])
  have huniv : {r : S | u r.1 = v r.1} = Set.univ :=
    clopen_subset_eq_univ_of_isPreconnected isPreconnected_uIcc ⟨hA_closed, hA_open⟩
      ⟨⟨r₀, left_mem_uIcc⟩, heq₀⟩
  intro r hr
  have : (⟨r, hr⟩ : S) ∈ ({t : S | u t.1 = v t.1} : Set S) := by rw [huniv]; trivial
  exact this

private lemma exists_branches_on_Ioo_circ {n : ℕ} (hn : 2 ≤ n) {Q : ℂ[X]}
    (hQm : Q.Monic) (hQd : Q.natDegree = n) {a b : ℝ} (hab : a < b)
    (hreg : ∀ r ∈ Ioo a b, ∀ z : ℂ, Q.eval z = unitCirc r → Q.derivative.eval z ≠ 0) :
    ∃ γ : Fin n → ℝ → ℂ,
      (∀ j, ∀ r ∈ Ioo a b, Q.eval (γ j r) = unitCirc r) ∧
      (∀ j, ∀ r ∈ Ioo a b, HasStrictDerivAt (γ j) (unitCirc' r / Q.derivative.eval (γ j r)) r) ∧
      (∀ j, ContinuousOn (fun r => unitCirc' r / Q.derivative.eval (γ j r)) (Ioo a b)) ∧
      (∀ r ∈ Ioo a b, Function.Injective (fun j => γ j r)) ∧
      (∀ r ∈ Ioo a b, ∀ z : ℂ, Q.eval z = unitCirc r → ∃ j, γ j r = z) := by
  set r₀ : ℝ := (a + b) / 2 with hr₀_def
  have hr₀ : r₀ ∈ Ioo a b := ⟨by linarith [hr₀_def], by linarith [hr₀_def]⟩
  obtain ⟨z₀, hz₀_inj, hz₀_eval, -, -⟩ := poly_regular_roots_equiv (by omega) hQd (hreg r₀ hr₀)
  let Good : ℝ → Prop := fun c =>
    ∃ γ : Fin n → ℝ → ℂ, (∀ j, γ j r₀ = z₀ j) ∧
      (∀ j, ContinuousOn (γ j) (uIcc r₀ c)) ∧
      (∀ j, ∀ r ∈ uIcc r₀ c, Q.eval (γ j r) = unitCirc r)
  have hGood_r₀ : Good r₀ :=
    ⟨fun j _ => z₀ j, fun _ => rfl, fun _ => continuousOn_const, fun j r hr => by
      rw [uIcc_self, Set.mem_singleton_iff] at hr; rw [hr]; exact hz₀_eval j⟩
  have hstep : ∀ c ∈ Ioo a b, ∀ c' ∈ Ioo a b, Good c →
      (∃ ψ : Fin n → ℝ → ℂ,
        (∀ j, ContinuousOn (ψ j) (uIcc c c')) ∧
        (∀ j, ∀ r ∈ uIcc c c', Q.eval (ψ j r) = unitCirc r) ∧
        (∀ z : ℂ, Q.eval z = unitCirc c → ∃ k, ψ k c = z)) →
      Good c' := by
    intro c hc c' hc' ⟨γ, hγ0, hγc, hγQ⟩ ⟨ψ, hψc, hψQ, hψsurj⟩
    have hmatch : ∀ j : Fin n, ∃ k : Fin n, ψ k c = γ j c := fun j =>
      hψsurj (γ j c) (hγQ j c right_mem_uIcc)
    choose perm hperm using hmatch
    classical
    let γ' : Fin n → ℝ → ℂ := fun j r => if r ∈ uIcc r₀ c then γ j r else ψ (perm j) r
    have hsub : uIcc r₀ c' ⊆ uIcc r₀ c ∪ uIcc c c' := by
      intro r hr
      rw [Set.mem_uIcc] at hr
      by_cases hrc : r ∈ uIcc r₀ c
      · exact Or.inl hrc
      · refine Or.inr ?_
        rw [Set.mem_uIcc] at hrc ⊢
        push Not at hrc
        rcases hr with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨(hrc.1 h1).le, h2⟩
        · have hrc_lt : r < c := by
            by_contra hge; push Not at hge
            exact not_lt.mpr h2 (hrc.2 hge)
          exact Or.inr ⟨h1, hrc_lt.le⟩
    refine ⟨γ', ?_, ?_, ?_⟩
    · intro j
      simp [γ', left_mem_uIcc, hγ0 j]
    · intro j
      have hc1 : ContinuousOn (γ' j) (uIcc r₀ c) :=
        (hγc j).congr fun r hr => by simp [γ', hr]
      have hc2 : ContinuousOn (γ' j) (uIcc c c') := by
        refine (hψc (perm j)).congr fun r hr => ?_
        by_cases hrc : r ∈ uIcc r₀ c
        · simp only [γ', hrc, ↓reduceIte]
          have hsub_both : uIcc c r ⊆ uIcc r₀ c ∧ uIcc c r ⊆ uIcc c c' := by
            constructor
            · intro t ht
              rw [Set.mem_uIcc] at ht hrc ⊢
              rcases hrc with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · rcases ht with ⟨t1, t2⟩ | ⟨t1, t2⟩
                · exact Or.inl ⟨by linarith, by linarith⟩
                · exact Or.inl ⟨by linarith, by linarith⟩
              · rcases ht with ⟨t1, t2⟩ | ⟨t1, t2⟩
                · exact Or.inr ⟨by linarith, by linarith⟩
                · exact Or.inr ⟨by linarith, by linarith⟩
            · intro t ht
              rw [Set.mem_uIcc] at ht hr ⊢
              rcases hr with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · rcases ht with ⟨t1, t2⟩ | ⟨t1, t2⟩
                · exact Or.inl ⟨by linarith, by linarith⟩
                · exact Or.inl ⟨by linarith, by linarith⟩
              · rcases ht with ⟨t1, t2⟩ | ⟨t1, t2⟩
                · exact Or.inr ⟨by linarith, by linarith⟩
                · exact Or.inr ⟨by linarith, by linarith⟩
          have hr_mem : r ∈ Ioo a b := by
            rw [Set.mem_uIcc] at hrc
            rcases hrc with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact ⟨lt_of_lt_of_le hr₀.1 h1, lt_of_le_of_lt h2 hc.2⟩
            · exact ⟨lt_of_lt_of_le hc.1 h1, lt_of_le_of_lt h2 hr₀.2⟩
          exact (unique_lift_on_uIcc_circ hc hr_mem hreg
            ((hγc j).mono hsub_both.1) ((hψc (perm j)).mono hsub_both.2)
            (fun t ht => hγQ j t (hsub_both.1 ht))
            (fun t ht => hψQ (perm j) t (hsub_both.2 ht))
            (hperm j).symm) r right_mem_uIcc
        · simp [γ', hrc]
      exact (hc1.union_of_isClosed hc2 isClosed_Icc isClosed_Icc).mono hsub
    · intro j r hr
      by_cases hrc : r ∈ uIcc r₀ c
      · simp only [γ', hrc, ↓reduceIte]; exact hγQ j r hrc
      · simp only [γ', hrc, ↓reduceIte]
        have hr2 : r ∈ uIcc c c' := (hsub hr).resolve_left hrc
        exact hψQ (perm j) r hr2
  have hGood_open : IsOpen {x : Ioo a b | Good x.1} := by
    rw [isOpen_iff_mem_nhds]
    rintro ⟨c, hc⟩ hGc
    obtain ⟨δ, ψ, hδ_pos, hδ_sub, hψc, hψQ, -, hψsurj⟩ :=
      local_branches_at_reg_circ (by omega) hQm hQd hc (hreg c hc)
    have hnbhd : {x : Ioo a b | x.1 ∈ Ioo (c - δ) (c + δ)} ∈ 𝓝 (⟨c, hc⟩ : Ioo a b) :=
      continuous_subtype_val.continuousAt.preimage_mem_nhds
        (isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩)
    refine Filter.mem_of_superset hnbhd ?_
    rintro ⟨c', hc'⟩ hcc'
    have hsub_u : uIcc c c' ⊆ Ioo (c - δ) (c + δ) := by
      intro t ht
      rw [Set.mem_uIcc] at ht
      rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨by linarith [hcc'.1], by linarith [hcc'.2]⟩
      · exact ⟨by linarith [hcc'.1], by linarith [hcc'.2]⟩
    exact hstep c hc c' hc' hGc ⟨ψ, fun j => (hψc j).mono hsub_u,
      fun j r hr => hψQ j r (hsub_u hr), hψsurj c ⟨by linarith, by linarith⟩⟩
  have hGood_closed : IsClosed {x : Ioo a b | Good x.1} := by
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    rintro ⟨c, hc⟩ hnotGc
    obtain ⟨δ, ψ, hδ_pos, hδ_sub, hψc, hψQ, -, hψsurj⟩ :=
      local_branches_at_reg_circ (by omega) hQm hQd hc (hreg c hc)
    have hnbhd : {x : Ioo a b | x.1 ∈ Ioo (c - δ) (c + δ)} ∈ 𝓝 (⟨c, hc⟩ : Ioo a b) :=
      continuous_subtype_val.continuousAt.preimage_mem_nhds
        (isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩)
    refine Filter.mem_of_superset hnbhd ?_
    rintro ⟨c', hc'⟩ hcc' hGc'
    apply hnotGc
    have hsub_u : uIcc c' c ⊆ Ioo (c - δ) (c + δ) := by
      intro t ht
      rw [Set.mem_uIcc] at ht
      rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨by linarith [hcc'.1], by linarith [hcc'.2]⟩
      · exact ⟨by linarith [hcc'.1], by linarith [hcc'.2]⟩
    exact hstep c' hc' c hc hGc' ⟨ψ, fun j => (hψc j).mono hsub_u,
      fun j r hr => hψQ j r (hsub_u hr), hψsurj c' hcc'⟩
  have hGood_univ : {x : Ioo a b | Good x.1} = Set.univ :=
    clopen_subset_eq_univ_of_isPreconnected isPreconnected_Ioo ⟨hGood_closed, hGood_open⟩
      ⟨⟨r₀, hr₀⟩, hGood_r₀⟩
  have hGood_all : ∀ c ∈ Ioo a b, Good c := fun c hc => by
    have : (⟨c, hc⟩ : Ioo a b) ∈ ({x : Ioo a b | Good x.1} : Set (Ioo a b)) := by
      rw [hGood_univ]; trivial
    exact this
  classical
  let γ : Fin n → ℝ → ℂ := fun j r =>
    if hr : r ∈ Ioo a b then (Classical.choose (hGood_all r hr)) j r else 0
  have hγ_eq_choose : ∀ c (hc : c ∈ Ioo a b),
      ∀ (γc : Fin n → ℝ → ℂ), (∀ j, γc j r₀ = z₀ j) →
      (∀ j, ContinuousOn (γc j) (uIcc r₀ c)) →
      (∀ j, ∀ r ∈ uIcc r₀ c, Q.eval (γc j r) = unitCirc r) →
      ∀ j, ∀ r ∈ uIcc r₀ c, γ j r = γc j r := by
    intro c hc γc h0 hcc hcQ j r hr
    have hr_mem : r ∈ Ioo a b := by
      rw [Set.mem_uIcc] at hr
      rcases hr with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨lt_of_lt_of_le hr₀.1 h1, lt_of_le_of_lt h2 hc.2⟩
      · exact ⟨lt_of_lt_of_le hc.1 h1, lt_of_le_of_lt h2 hr₀.2⟩
    simp only [γ, hr_mem, ↓reduceDIte]
    have hspec := Classical.choose_spec (hGood_all r hr_mem)
    have hsub_r : uIcc r₀ r ⊆ uIcc r₀ c := by
      intro t ht
      rw [Set.mem_uIcc] at ht hr ⊢
      rcases hr with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rcases ht with ⟨t1, t2⟩ | ⟨t1, t2⟩
        · exact Or.inl ⟨by linarith, by linarith⟩
        · exact Or.inl ⟨by linarith, by linarith⟩
      · rcases ht with ⟨t1, t2⟩ | ⟨t1, t2⟩
        · exact Or.inr ⟨by linarith, by linarith⟩
        · exact Or.inr ⟨by linarith, by linarith⟩
    exact unique_lift_on_uIcc_circ hr₀ hr_mem hreg
      (hspec.2.1 j) ((hcc j).mono hsub_r)
      (hspec.2.2 j) (fun t ht => hcQ j t (hsub_r ht))
      (by rw [hspec.1 j, h0 j]) r right_mem_uIcc
  have hγQ : ∀ j, ∀ r ∈ Ioo a b, Q.eval (γ j r) = unitCirc r := by
    intro j r hr
    simp only [γ, hr, ↓reduceDIte]
    exact (Classical.choose_spec (hGood_all r hr)).2.2 j r right_mem_uIcc
  have hγ_cont : ∀ j, ContinuousOn (γ j) (Ioo a b) := by
    intro j
    rw [continuousOn_iff_continuous_domRestrict]
    rw [continuous_iff_continuousAt]
    rintro ⟨r, hr⟩
    obtain ⟨c, hc, hrc⟩ : ∃ c ∈ Ioo a b, r ∈ interior (uIcc r₀ c) ∨ r = r₀ := by
      by_cases h : r = r₀
      · exact ⟨r₀, hr₀, Or.inr h⟩
      · rcases lt_or_gt_of_ne h with hlt | hgt
        · refine ⟨(a + r) / 2, ⟨by linarith [hr.1], by linarith [hr.2]⟩, Or.inl ?_⟩
          rw [Set.uIcc_of_ge (by linarith [hr.1] : (a + r) / 2 ≤ r₀), interior_Icc]
          exact ⟨by linarith [hr.1], hlt⟩
        · refine ⟨(r + b) / 2, ⟨by linarith [hr.1], by linarith [hr.2]⟩, Or.inl ?_⟩
          rw [Set.uIcc_of_le (by linarith [hr.2] : r₀ ≤ (r + b) / 2), interior_Icc]
          exact ⟨hgt, by linarith [hr.2]⟩
    rcases hrc with hint | rfl
    · obtain ⟨γc, h0, hcc, hcQ⟩ := hGood_all c hc
      have heq_on : ∀ t ∈ uIcc r₀ c, γ j t = γc j t := hγ_eq_choose c hc γc h0 hcc hcQ j
      have hca : ContinuousAt (γ j) r := by
        have hca' : ContinuousAt (γc j) r := (hcc j).continuousAt (mem_interior_iff_mem_nhds.mp hint)
        refine hca'.congr ?_
        filter_upwards [mem_interior_iff_mem_nhds.mp hint] with t ht
        exact (heq_on t ht).symm
      exact hca.comp continuous_subtype_val.continuousAt
    · set cL := (a + r₀) / 2 with hcL_def
      set cR := (r₀ + b) / 2 with hcR_def
      have hcL : cL ∈ Ioo a b := ⟨by linarith [hr₀.1, hcL_def], by linarith [hr₀.2, hcL_def]⟩
      have hcR : cR ∈ Ioo a b := ⟨by linarith [hr₀.1, hcR_def], by linarith [hr₀.2, hcR_def]⟩
      obtain ⟨γL, h0L, hcL_cont, hQL⟩ := hGood_all cL hcL
      obtain ⟨γR, h0R, hcR_cont, hQR⟩ := hGood_all cR hcR
      have h1 : ContinuousOn (γ j) (Icc cL r₀) := by
        have : Icc cL r₀ = uIcc r₀ cL := (Set.uIcc_of_ge (by linarith [hr₀.1, hcL_def])).symm
        rw [this]
        exact (hcL_cont j).congr fun t ht => hγ_eq_choose cL hcL γL h0L hcL_cont hQL j t ht
      have h2 : ContinuousOn (γ j) (Icc r₀ cR) := by
        have : Icc r₀ cR = uIcc r₀ cR := (Set.uIcc_of_le (by linarith [hr₀.2, hcR_def])).symm
        rw [this]
        exact (hcR_cont j).congr fun t ht => hγ_eq_choose cR hcR γR h0R hcR_cont hQR j t ht
      have hU : ContinuousOn (γ j) (Icc cL cR) := by
        have : Icc cL cR = Icc cL r₀ ∪ Icc r₀ cR :=
          (Set.Icc_union_Icc_eq_Icc (by linarith [hr₀.1, hcL_def]) (by linarith [hr₀.2, hcR_def])).symm
        rw [this]
        exact h1.union_of_isClosed h2 isClosed_Icc isClosed_Icc
      have hca : ContinuousAt (γ j) r₀ :=
        hU.continuousAt (Icc_mem_nhds (by linarith [hr₀.1, hcL_def]) (by linarith [hr₀.2, hcR_def]))
      exact ContinuousAt.comp (f := Subtype.val) (g := γ j) hca continuous_subtype_val.continuousAt
  have hγ_deriv : ∀ j, ∀ r ∈ Ioo a b,
      HasStrictDerivAt (γ j) (unitCirc' r / Q.derivative.eval (γ j r)) r := by
    intro j r hr
    have hne : Q.derivative.eval (γ j r) ≠ 0 := hreg r hr (γ j r) (hγQ j r hr)
    let hf := hasStrictFDerivAt_of_complex_hasStrictDerivAt (poly_hasStrictDerivAt Q (γ j r)) hne
    let e := hf.toOpenPartialHomeomorph (fun w => Q.eval w)
    have hsrc : γ j r ∈ e.source := hf.mem_toOpenPartialHomeomorph_source
    have hinv_f := hf.to_localInverse
    rw [hγQ j r hr] at hinv_f
    have hcomp_f := hinv_f.comp r (unitCirc_hasStrictDerivAt r).hasStrictFDerivAt
    have hlin : (((complexMulEquiv (Q.derivative.eval (γ j r)) hne).symm : ℂ →L[ℝ] ℂ).comp
        (ContinuousLinearMap.toSpanSingleton ℝ (unitCirc' r))) =
        ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
          (unitCirc' r / Q.derivative.eval (γ j r)) := by
      ext
      simp [complexMulEquiv, div_eq_inv_mul, mul_comm]
    have hcomp : HasStrictDerivAt (fun t : ℝ => e.symm (unitCirc t))
        (unitCirc' r / Q.derivative.eval (γ j r)) r := by
      rw [hlin] at hcomp_f
      exact hcomp_f
    have hca : ContinuousAt (γ j) r := (hγ_cont j).continuousAt (isOpen_Ioo.mem_nhds hr)
    have hcoe : ∀ w, e w = Q.eval w := fun w => congr_fun hf.toOpenPartialHomeomorph_coe w
    have hmem : ∀ᶠ t in 𝓝 r, γ j t = e.symm (unitCirc t) := by
      filter_upwards [isOpen_Ioo.mem_nhds hr,
        hca.preimage_mem_nhds (e.open_source.mem_nhds hsrc)] with t ht htsrc
      have hQt : Q.eval (γ j t) = unitCirc t := hγQ j t ht
      have hli := e.left_inv htsrc
      rw [hcoe, hQt] at hli
      exact hli.symm
    exact hcomp.congr_of_eventuallyEq (Filter.EventuallyEq.symm hmem)
  have hγ'_cont : ∀ j, ContinuousOn (fun r => unitCirc' r / Q.derivative.eval (γ j r)) (Ioo a b) := by
    intro j
    exact unitCirc'_continuous.continuousOn.div
      (Q.derivative.continuous.comp_continuousOn (hγ_cont j))
      (fun r hr => hreg r hr (γ j r) (hγQ j r hr))
  have hγ_inj : ∀ r ∈ Ioo a b, Function.Injective (fun j => γ j r) := by
    intro r hr i j hij
    have hspec := Classical.choose_spec (hGood_all r hr)
    have hi_eq : ∀ t ∈ uIcc r₀ r, γ i t = (Classical.choose (hGood_all r hr)) i t :=
      hγ_eq_choose r hr _ hspec.1 hspec.2.1 hspec.2.2 i
    have hj_eq : ∀ t ∈ uIcc r₀ r, γ j t = (Classical.choose (hGood_all r hr)) j t :=
      hγ_eq_choose r hr _ hspec.1 hspec.2.1 hspec.2.2 j
    have heq_all := unique_lift_on_uIcc_circ hr hr₀ hreg
      ((hspec.2.1 i).mono (by rw [uIcc_comm])) ((hspec.2.1 j).mono (by rw [uIcc_comm]))
      (fun t ht => hspec.2.2 i t (by rwa [uIcc_comm] at ht))
      (fun t ht => hspec.2.2 j t (by rwa [uIcc_comm] at ht))
      (by rw [← hi_eq r right_mem_uIcc, ← hj_eq r right_mem_uIcc]; exact hij)
    have h0 := heq_all r₀ right_mem_uIcc
    rw [hspec.1 i, hspec.1 j] at h0
    exact hz₀_inj h0
  have hγ_surj : ∀ r ∈ Ioo a b, ∀ z : ℂ, Q.eval z = unitCirc r → ∃ j, γ j r = z := by
    intro r hr z hz
    obtain ⟨w, hwinj, hweval, hwsurj, -⟩ := poly_regular_roots_equiv (by omega) hQd (hreg r hr)
    have himg_sub : Finset.univ.image (fun j : Fin n => γ j r) ⊆
        Finset.univ.image (fun j : Fin n => w j) := by
      intro u hu
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨k, hk⟩ := hwsurj (γ j r) (hγQ j r hr)
      exact Finset.mem_image.mpr ⟨k, Finset.mem_univ _, hk⟩
    have hcard_eq : (Finset.univ.image (fun j : Fin n => γ j r)).card =
        (Finset.univ.image (fun j : Fin n => w j)).card := by
      rw [Finset.card_image_of_injective _ (hγ_inj r hr),
        Finset.card_image_of_injective _ hwinj]
    have heq_set := Finset.eq_of_subset_of_card_le himg_sub hcard_eq.ge
    obtain ⟨k, hk⟩ := hwsurj z hz
    have hz_mem : z ∈ Finset.univ.image (fun j : Fin n => γ j r) := by
      rw [heq_set]
      exact Finset.mem_image.mpr ⟨k, Finset.mem_univ _, hk⟩
    obtain ⟨j, -, hj⟩ := Finset.mem_image.mp hz_mem
    exact ⟨j, hj⟩
  exact ⟨γ, hγQ, hγ_deriv, hγ'_cont, hγ_inj, hγ_surj⟩


theorem circle_inverse_speed_lintegral_eq_lemniscateLength {n : ℕ} (hn : 2 ≤ n) {P : ℂ[X]}
    (hPm : P.Monic) (hPd : P.natDegree = n) :
    let S : ℂ[X] → ℂ → ℝ := fun Q w =>
      ((Q - C w).roots.map (fun z => (‖Q.derivative.eval z‖)⁻¹)).sum
    ∫⁻ t in Set.Ioo (0 : ℝ) (2 * Real.pi), ENNReal.ofReal (S P (Complex.exp (Complex.I * (t : ℂ)))) =
      Erdos114.lemniscateLength P := by
  intro S
  have hP'_ne : P.derivative ≠ 0 := poly_derivative_ne_zero hn hPm hPd
  -- Finite set of critical angles in (0, 2*pi)
  let CritAngles : Set ℝ :=
    {t ∈ Ioo (0 : ℝ) (2 * Real.pi) | ∃ c ∈ P.derivative.roots.toFinset, P.eval c = unitCirc t}
  have hCrit_fin : CritAngles.Finite := by
    have himg_sub : unitCirc '' CritAngles ⊆ P.eval '' (P.derivative.roots.toFinset : Set ℂ) := by
      rintro _ ⟨t, ⟨_, c, hc, hce⟩, rfl⟩
      exact ⟨c, Finset.mem_coe.mpr hc, hce⟩
    have himg_fin : (unitCirc '' CritAngles).Finite :=
      ((Finset.finite_toSet _).image P.eval).subset himg_sub
    exact himg_fin.of_finite_image (unitCirc_injOn_Ioo.mono fun _ ht => ht.1)
  classical
  let pts : Finset ℝ := insert (0 : ℝ) (insert (2 * Real.pi) hCrit_fin.toFinset)
  have h0_mem : (0 : ℝ) ∈ pts := Finset.mem_insert_self _ _
  have h2pi_mem : 2 * Real.pi ∈ pts := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hpts_card : 2 ≤ pts.card := by
    have hsub : ({0, 2 * Real.pi} : Finset ℝ) ⊆ pts := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact h0_mem
      · exact h2pi_mem
    have hpair : ({0, 2 * Real.pi} : Finset ℝ).card = 2 :=
      Finset.card_pair (by linarith [Real.pi_pos])
    linarith [Finset.card_le_card hsub]
  let m : ℕ := pts.card - 1
  have hm_eq : pts.card = m + 1 := by omega
  let a : Fin (m + 1) ↪o ℝ := pts.orderEmbOfFin hm_eq
  have ha_mem : ∀ k : Fin (m + 1), a k ∈ pts := fun k => Finset.orderEmbOfFin_mem pts hm_eq k
  have ha_bounds : ∀ x ∈ pts, 0 ≤ x ∧ x ≤ 2 * Real.pi := by
    intro x hx
    simp only [pts, Finset.mem_insert, Set.Finite.mem_toFinset] at hx
    rcases hx with rfl | rfl | hx
    · exact ⟨le_rfl, by linarith [Real.pi_pos]⟩
    · exact ⟨by linarith [Real.pi_pos], le_rfl⟩
    · exact ⟨le_of_lt hx.1.1, le_of_lt hx.1.2⟩
  have ha_range : Set.range a = (pts : Set ℝ) := Finset.range_orderEmbOfFin pts hm_eq
  have ha_zero : a ⟨0, by omega⟩ = 0 := by
    have hge : 0 ≤ a ⟨0, by omega⟩ := (ha_bounds _ (ha_mem _)).1
    have hmem : (0 : ℝ) ∈ Set.range a := by rw [ha_range]; exact Finset.mem_coe.mpr h0_mem
    obtain ⟨k, hk⟩ := hmem
    have hle : a ⟨0, by omega⟩ ≤ a k := a.monotone (Fin.zero_le k)
    linarith
  have ha_last : a ⟨m, by omega⟩ = 2 * Real.pi := by
    have hle : a ⟨m, by omega⟩ ≤ 2 * Real.pi := (ha_bounds _ (ha_mem _)).2
    have hmem : 2 * Real.pi ∈ Set.range a := by rw [ha_range]; exact Finset.mem_coe.mpr h2pi_mem
    obtain ⟨k, hk⟩ := hmem
    have hge : a k ≤ a ⟨m, by omega⟩ := a.monotone (by exact Nat.le_of_lt_succ k.2)
    linarith
  let lo : Fin m → ℝ := fun i => a ⟨i.1, by omega⟩
  let hi : Fin m → ℝ := fun i => a ⟨i.1 + 1, by omega⟩
  have hlo_lt_hi : ∀ i : Fin m, lo i < hi i := fun i =>
    a.strictMono (show (⟨i.1, by omega⟩ : Fin (m + 1)) < ⟨i.1 + 1, by omega⟩ from Nat.lt_succ_self _)
  have hIoo_sub : ∀ i : Fin m, Ioo (lo i) (hi i) ⊆ Ioo (0 : ℝ) (2 * Real.pi) := by
    intro i t ht
    have h1 : 0 ≤ lo i := by
      rw [← ha_zero]; exact a.monotone (Nat.zero_le i.1)
    have h2 : hi i ≤ 2 * Real.pi := by
      rw [← ha_last]; exact a.monotone (by exact i.2)
    exact ⟨lt_of_le_of_lt h1 ht.1, lt_of_lt_of_le ht.2 h2⟩
  have hIoo_disj_pts : ∀ i : Fin m, ∀ t ∈ Ioo (lo i) (hi i), t ∉ pts := by
    intro i t ht hmem
    have hmem' : t ∈ Set.range a := by rw [ha_range]; exact Finset.mem_coe.mpr hmem
    obtain ⟨k, rfl⟩ := hmem'
    have h1 : (⟨i.1, by omega⟩ : Fin (m + 1)) < k := a.lt_iff_lt.mp ht.1
    have h2 : k < (⟨i.1 + 1, by omega⟩ : Fin (m + 1)) := a.lt_iff_lt.mp ht.2
    have h1' : i.1 < k.1 := h1
    have h2' : k.1 < i.1 + 1 := h2
    omega
  have hIoo_reg : ∀ i : Fin m, ∀ t ∈ Ioo (lo i) (hi i),
      ∀ z : ℂ, P.eval z = unitCirc t → P.derivative.eval z ≠ 0 := by
    intro i t ht z hz hdz
    have hz_root : z ∈ P.derivative.roots.toFinset := by
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hP'_ne, Polynomial.IsRoot.def]
      exact hdz
    have ht_crit : t ∈ CritAngles := ⟨hIoo_sub i ht, z, hz_root, hz⟩
    have ht_pts : t ∈ pts :=
      Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hCrit_fin.mem_toFinset.mpr ht_crit))
    exact hIoo_disj_pts i t ht ht_pts
  have hIoo_pair_disj : Pairwise fun i₁ i₂ : Fin m =>
      Disjoint (Ioo (lo i₁) (hi i₁)) (Ioo (lo i₂) (hi i₂)) := by
    intro i₁ i₂ hne
    rw [Set.disjoint_left]
    intro t ht₁ ht₂
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · have hle : hi i₁ ≤ lo i₂ := a.monotone (show (i₁.1 + 1 : ℕ) ≤ i₂.1 by omega)
      linarith [ht₁.2, ht₂.1]
    · have hle : hi i₂ ≤ lo i₁ := a.monotone (show (i₂.1 + 1 : ℕ) ≤ i₁.1 by omega)
      linarith [ht₂.2, ht₁.1]
  have hcover_Ico : ∀ t ∈ Ico (0 : ℝ) (2 * Real.pi), t ∉ pts →
      ∃ i : Fin m, t ∈ Ioo (lo i) (hi i) := by
    intro t ht hnot
    let S_lt : Finset (Fin (m + 1)) := Finset.univ.filter fun k => a k < t
    have h0_lt : (⟨0, by omega⟩ : Fin (m + 1)) ∈ S_lt := by
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [ha_zero]
      exact lt_of_le_of_ne ht.1 (fun h => hnot (h ▸ h0_mem))
    let kmax := S_lt.max' ⟨⟨0, by omega⟩, h0_lt⟩
    have hkmax_mem : kmax ∈ S_lt := Finset.max'_mem S_lt _
    have hkmax_lt : a kmax < t := (Finset.mem_filter.mp hkmax_mem).2
    have hkmax_ne_m : kmax.1 < m := by
      have hkm : kmax.1 ≤ m := Nat.le_of_lt_succ kmax.2
      by_contra hge
      have heq : kmax = ⟨m, by omega⟩ := Fin.ext (show kmax.1 = m by omega)
      rw [heq, ha_last] at hkmax_lt
      linarith [ht.2]
    refine ⟨⟨kmax.1, hkmax_ne_m⟩, hkmax_lt, ?_⟩
    have hnext_not : (⟨kmax.1 + 1, by omega⟩ : Fin (m + 1)) ∉ S_lt := by
      intro hmem
      have hle := Finset.le_max' S_lt _ hmem
      have : kmax.1 + 1 ≤ kmax.1 := hle
      omega
    rw [Finset.mem_filter] at hnext_not
    have hge : t ≤ hi ⟨kmax.1, hkmax_ne_m⟩ := by
      by_contra hlt; push Not at hlt
      exact hnext_not ⟨Finset.mem_univ _, hlt⟩
    exact lt_of_le_of_ne hge (fun heq => hnot (heq ▸ ha_mem _))
  -- Construct branches on each interval I_i = Ioo (lo i) (hi i)
  have hbr : ∀ i : Fin m, ∃ γ : Fin n → ℝ → ℂ,
      (∀ j, ∀ r ∈ Ioo (lo i) (hi i), P.eval (γ j r) = unitCirc r) ∧
      (∀ j, ∀ r ∈ Ioo (lo i) (hi i),
        HasStrictDerivAt (γ j) (unitCirc' r / P.derivative.eval (γ j r)) r) ∧
      (∀ j, ContinuousOn (fun r => unitCirc' r / P.derivative.eval (γ j r)) (Ioo (lo i) (hi i))) ∧
      (∀ r ∈ Ioo (lo i) (hi i), Function.Injective (fun j => γ j r)) ∧
      (∀ r ∈ Ioo (lo i) (hi i), ∀ z : ℂ, P.eval z = unitCirc r → ∃ j, γ j r = z) :=
    fun i => exists_branches_on_Ioo_circ hn hPm hPd (hlo_lt_hi i) (hIoo_reg i)
  choose γ hγP hγ_deriv hγ'_cont hγ_inj hγ_surj using hbr
  let γ' : Fin m → Fin n → ℝ → ℂ := fun i j r => unitCirc' r / P.derivative.eval (γ i j r)
  -- Each branch is injective on its interval
  have hγ_injOn : ∀ (i : Fin m) (j : Fin n), InjOn (γ i j) (Ioo (lo i) (hi i)) := by
    intro i j r₁ hr₁ r₂ hr₂ heq
    have h1 : unitCirc r₁ = unitCirc r₂ := by
      rw [← hγP i j r₁ hr₁, ← hγP i j r₂ hr₂, heq]
    exact unitCirc_injOn_Ioo (hIoo_sub i hr₁) (hIoo_sub i hr₂) h1
  -- Branch images are pairwise disjoint across Fin m x Fin n
  let imgSet : Fin m × Fin n → Set ℂ := fun p => γ p.1 p.2 '' Ioo (lo p.1) (hi p.1)
  have himg_disj : Pairwise fun p₁ p₂ : Fin m × Fin n => Disjoint (imgSet p₁) (imgSet p₂) := by
    intro p₁ p₂ hne
    rw [Set.disjoint_left]
    rintro z ⟨t₁, ht₁, rfl⟩ ⟨t₂, ht₂, heq⟩
    have hu : unitCirc t₁ = unitCirc t₂ := by
      rw [← hγP p₁.1 p₁.2 t₁ ht₁, ← hγP p₂.1 p₂.2 t₂ ht₂, heq]
    have ht_eq : t₁ = t₂ := unitCirc_injOn_Ioo (hIoo_sub p₁.1 ht₁) (hIoo_sub p₂.1 ht₂) hu
    subst ht_eq
    have hi_eq : p₁.1 = p₂.1 := by
      by_contra hne_i
      exact Set.disjoint_left.mp (hIoo_pair_disj hne_i) ht₁ ht₂
    have hj_eq : p₁.2 = p₂.2 := by
      cases p₁; cases p₂; dsimp only at hi_eq heq ⊢
      subst hi_eq
      exact hγ_inj _ t₁ ht₁ heq.symm
    exact hne (Prod.ext hi_eq hj_eq)
  -- Bad set F_bad of points mapping to unitCirc '' pts is finite
  let Fbad : Set ℂ := {z : ℂ | ∃ t ∈ pts, P.eval z = unitCirc t}
  have hFbad_fin : Fbad.Finite := by
    have hP_ne : P ≠ 0 := hPm.ne_zero
    have heq : Fbad = ⋃ t ∈ pts, {z : ℂ | P.eval z = unitCirc t} := by
      ext z; simp [Fbad]
    rw [heq]
    refine Set.Finite.biUnion (Finset.finite_toSet pts) fun t _ => ?_
    have hsub : {z : ℂ | P.eval z = unitCirc t} ⊆ ((P - C (unitCirc t)).roots.toFinset : Set ℂ) := by
      intro z hz
      dsimp only [mem_ofPred_eq] at hz
      rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots, Polynomial.IsRoot.def]
      · simp [hz]
      · intro h0
        have hdeg : (P - C (unitCirc t)).natDegree = n := by
          rw [sub_eq_add_neg, Polynomial.natDegree_add_eq_left_of_natDegree_lt]
          · exact hPd
          · rw [Polynomial.natDegree_neg, Polynomial.natDegree_C, hPd]; omega
        rw [h0, Polynomial.natDegree_zero] at hdeg; omega
    exact (Finset.finite_toSet _).subset hsub
  -- Lemniscate decomposition: lemniscate P = (⋃ p, imgSet p) ∪ Fbad
  have hlem_eq : Erdos114.lemniscate P = (⋃ p : Fin m × Fin n, imgSet p) ∪ Fbad := by
    ext z
    constructor
    · intro hz
      obtain ⟨t, ht, hteq⟩ := exists_unitCirc_of_norm_eq_one hz
      by_cases hmem : t ∈ pts
      · exact Or.inr ⟨t, hmem, hteq.symm⟩
      · obtain ⟨i, hi_t⟩ := hcover_Ico t ht hmem
        obtain ⟨j, hj⟩ := hγ_surj i t hi_t z hteq.symm
        exact Or.inl (mem_iUnion.mpr ⟨(i, j), t, hi_t, hj⟩)
    · rintro (hz | ⟨t, _, hteq⟩)
      · obtain ⟨⟨i, j⟩, t, ht, rfl⟩ := mem_iUnion.mp hz
        show ‖P.eval (γ i j t)‖ = 1
        rw [hγP i j t ht, unitCirc_norm]
      · show ‖P.eval z‖ = 1
        rw [hteq, unitCirc_norm]
  -- Hausdorff measure identity: μH[1] (lemniscate P) = ∑ p, ∫⁻ t in I_p, ofReal ‖γ' p t‖
  have hhaus_branch : ∀ p : Fin m × Fin n,
      MeasurableSet (imgSet p) ∧
      (μH[1] : Measure ℂ) (imgSet p) = ∫⁻ t in Ioo (lo p.1) (hi p.1), ENNReal.ofReal ‖γ' p.1 p.2 t‖ :=
    fun p => hausdorffMeasure_one_image_Ioo_eq (hlo_lt_hi p.1) (hγ_injOn p.1 p.2)
      (fun t ht => (hγ_deriv p.1 p.2 t ht).hasDerivAt) (hγ'_cont p.1 p.2)
  have hhaus_eq : Erdos114.lemniscateLength P =
      ∑ p : Fin m × Fin n, ∫⁻ t in Ioo (lo p.1) (hi p.1), ENNReal.ofReal ‖γ' p.1 p.2 t‖ := by
    rw [Erdos114.lemniscateLength, hlem_eq]
    have hdiff : (μH[1] : Measure ℂ) ((⋃ p : Fin m × Fin n, imgSet p) ∪ Fbad) =
        (μH[1] : Measure ℂ) (⋃ p : Fin m × Fin n, imgSet p) := by
      refine le_antisymm ?_ (measure_mono subset_union_left)
      calc (μH[1] : Measure ℂ) ((⋃ p : Fin m × Fin n, imgSet p) ∪ Fbad)
          ≤ (μH[1] : Measure ℂ) (⋃ p : Fin m × Fin n, imgSet p) + (μH[1] : Measure ℂ) Fbad :=
            measure_union_le _ _
        _ = (μH[1] : Measure ℂ) (⋃ p : Fin m × Fin n, imgSet p) := by
            rw [hausdorffMeasure_one_finite_eq_zero hFbad_fin, add_zero]
    rw [hdiff, measure_iUnion himg_disj (fun p => (hhaus_branch p).1), tsum_fintype]
    exact Finset.sum_congr rfl fun p _ => (hhaus_branch p).2
  -- For each θ, relate the line intersection count to the sum of branch counts for a.e. h
  -- On each regular subinterval Ioo (lo i) (hi i), S P (exp (I * t)) = ∑ j, ‖γ' i j t‖
  have hS_eq : ∀ i : Fin m, ∀ t ∈ Ioo (lo i) (hi i),
      S P (Complex.exp (Complex.I * (t : ℂ))) = ∑ j : Fin n, ‖γ' i j t‖ := by
    intro i t ht
    have hcirc : Complex.exp (Complex.I * (t : ℂ)) = unitCirc t := by
      simp [unitCirc, mul_comm]
    rw [hcirc]
    obtain ⟨z, hz_inj, hz_eval, _, hz_sum⟩ :=
      poly_regular_roots_equiv (by omega) hPd (hIoo_reg i t ht)
    dsimp only [S]
    rw [hz_sum]
    have hbij : ∃ σ : Fin n ≃ Fin n, ∀ j, γ i (σ j) t = z j := by
      let f : Fin n → Fin n := fun j => Classical.choose (hγ_surj i t ht (z j) (hz_eval j))
      have hf_spec : ∀ j, γ i (f j) t = z j :=
        fun j => Classical.choose_spec (hγ_surj i t ht (z j) (hz_eval j))
      have hf_inj : Function.Injective f := by
        intro j₁ j₂ heq
        apply hz_inj
        rw [← hf_spec j₁, ← hf_spec j₂, heq]
      exact ⟨Equiv.ofBijective f ((Finite.injective_iff_bijective).mp hf_inj), hf_spec⟩
    obtain ⟨σ, hσ⟩ := hbij
    calc ∑ j : Fin n, (‖P.derivative.eval (z j)‖)⁻¹
        = ∑ j : Fin n, (‖P.derivative.eval (γ i (σ j) t)‖)⁻¹ := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [hσ j]
      _ = ∑ k : Fin n, (‖P.derivative.eval (γ i k t)‖)⁻¹ :=
          Fintype.sum_equiv σ _ _ (fun _ => rfl)
      _ = ∑ k : Fin n, ‖γ' i k t‖ := by
          refine Finset.sum_congr rfl fun k _ => ?_
          dsimp only [γ']
          rw [norm_div]
          have hu' : ‖unitCirc' t‖ = 1 := by
            simp [unitCirc', Complex.norm_exp_ofReal_mul_I]
          rw [hu', one_div]
  have hlint_i : ∀ i : Fin m,
      ∫⁻ t in Ioo (lo i) (hi i), ENNReal.ofReal (S P (Complex.exp (Complex.I * (t : ℂ)))) =
      ∑ j : Fin n, ∫⁻ t in Ioo (lo i) (hi i), ENNReal.ofReal ‖γ' i j t‖ := by
    intro i
    have hcongr : ∫⁻ t in Ioo (lo i) (hi i), ENNReal.ofReal (S P (Complex.exp (Complex.I * (t : ℂ)))) =
        ∫⁻ t in Ioo (lo i) (hi i), ∑ j : Fin n, ENNReal.ofReal ‖γ' i j t‖ := by
      refine setLIntegral_congr_fun measurableSet_Ioo (fun t ht => ?_)
      rw [hS_eq i t ht, ENNReal.ofReal_sum_of_nonneg (fun j _ => norm_nonneg _)]
    rw [hcongr]
    refine lintegral_finsetSum' Finset.univ fun j _ => ?_
    have hcont : ContinuousOn (fun t => ENNReal.ofReal ‖γ' i j t‖) (Ioo (lo i) (hi i)) :=
      ENNReal.continuous_ofReal.comp_continuousOn (hγ'_cont i j).norm
    exact hcont.aemeasurable measurableSet_Ioo
  have hIoo_ae : (Ioo (0 : ℝ) (2 * Real.pi) : Set ℝ) =ᵐ[volume] ⋃ i : Fin m, Ioo (lo i) (hi i) := by
    have hsub : (⋃ i : Fin m, Ioo (lo i) (hi i)) ⊆ Ioo (0 : ℝ) (2 * Real.pi) :=
      iUnion_subset hIoo_sub
    have hdiff_sub : Ioo (0 : ℝ) (2 * Real.pi) \ (⋃ i : Fin m, Ioo (lo i) (hi i)) ⊆ (pts : Set ℝ) := by
      intro t ⟨ht, hnot⟩
      by_contra hnot_pts
      obtain ⟨i, hi_t⟩ := hcover_Ico t ⟨le_of_lt ht.1, ht.2⟩ hnot_pts
      exact hnot (mem_iUnion.mpr ⟨i, hi_t⟩)
    have hdiff_zero : volume (Ioo (0 : ℝ) (2 * Real.pi) \ (⋃ i : Fin m, Ioo (lo i) (hi i))) = 0 :=
      measure_mono_null hdiff_sub ((Finset.finite_toSet pts).measure_zero volume)
    exact Filter.EventuallyEq.symm (ae_eq_set.mpr ⟨by
      rw [sdiff_eq_empty.mpr hsub, measure_empty], hdiff_zero⟩)
  rw [setLIntegral_congr hIoo_ae, lintegral_iUnion (fun _ => measurableSet_Ioo) hIoo_pair_disj,
    tsum_fintype]
  simp_rw [hlint_i]
  rw [← Fintype.sum_prod_type', hhaus_eq]

theorem circle_inverse_speed_lintegral_Icc_eq {n : ℕ} (hn : 2 ≤ n) {P : ℂ[X]}
    (hPm : P.Monic) (hPd : P.natDegree = n) :
    let S : ℂ[X] → ℂ → ℝ := fun Q w =>
      ((Q - C w).roots.map (fun z => (‖Q.derivative.eval z‖)⁻¹)).sum
    ∫⁻ t in Set.Icc (0 : ℝ) (2 * Real.pi), ENNReal.ofReal (S P (Complex.exp (Complex.I * (t : ℂ)))) =
      Erdos114.lemniscateLength P := by
  intro S
  rw [Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
  exact circle_inverse_speed_lintegral_eq_lemniscateLength hn hPm hPd

theorem circle_inverse_speed_integral_le_lemniscateLength {n : ℕ} (hn : 2 ≤ n) {P : ℂ[X]}
    (hPm : P.Monic) (hPd : P.natDegree = n) :
    let S : ℂ[X] → ℂ → ℝ := fun Q w =>
      ((Q - C w).roots.map (fun z => (‖Q.derivative.eval z‖)⁻¹)).sum
    ENNReal.ofReal (∫ θ in Set.Ioo (0 : ℝ) (2 * Real.pi),
      S P (Complex.exp (Complex.I * (θ : ℂ)))) ≤ Erdos114.lemniscateLength P := by
  intro S
  have hlint_total := circle_inverse_speed_lintegral_eq_lemniscateLength hn hPm hPd
  have hS_nonneg : ∀ t : ℝ, 0 ≤ S P (Complex.exp (Complex.I * (t : ℂ))) := fun t =>
    Multiset.sum_nonneg fun x hx => by
      obtain ⟨z, _, rfl⟩ := Multiset.mem_map.mp hx
      exact inv_nonneg.mpr (norm_nonneg _)
  by_cases hInt : IntegrableOn (fun θ : ℝ => S P (Complex.exp (Complex.I * (θ : ℂ))))
      (Ioo (0 : ℝ) (2 * Real.pi)) volume
  · dsimp only at hlint_total
    rw [← ofReal_integral_eq_lintegral_ofReal hInt (ae_of_all _ hS_nonneg)] at hlint_total
    exact le_of_eq hlint_total
  · rw [integral_undef hInt, ENNReal.ofReal_zero]
    exact bot_le

end

end CircleIntegral

section UniversalBounds567

noncomputable section
open Polynomial MeasureTheory Set Filter
open scoped Topology ENNReal BigOperators

private def realBetaIntegral (s t : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..1, x ^ (s - 1) * (1 - x) ^ (t - 1)

theorem beta_kernel_ofReal (s t x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) :
    (x : ℂ) ^ ((s : ℂ) - 1) * (1 - (x : ℂ)) ^ ((t : ℂ) - 1) =
      ((x ^ (s - 1) * (1 - x) ^ (t - 1) : ℝ) : ℂ) := by
  rw [← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_sub,
    ← Complex.ofReal_sub, ← Complex.ofReal_cpow hx.1,
    ← Complex.ofReal_cpow (sub_nonneg.mpr hx.2), Complex.ofReal_mul]

theorem realBetaIntegral_convergent (s t : ℝ) (hs : 0 < s) (ht : 0 < t) :
    IntervalIntegrable (fun x : ℝ => x ^ (s - 1) * (1 - x) ^ (t - 1)) volume 0 1 := by
  have H := Complex.betaIntegral_convergent (u := (s : ℂ)) (v := (t : ℂ)) hs ht
  apply (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
  apply H.1.re.congr
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  rw [beta_kernel_ofReal s t x ⟨hx.1.le, hx.2⟩]
  rfl

theorem realBetaIntegral_complex (s t : ℝ) :
    Complex.betaIntegral (s : ℂ) (t : ℂ) = (realBetaIntegral s t : ℂ) := by
  rw [realBetaIntegral, ← intervalIntegral.integral_ofReal, Complex.betaIntegral]
  exact intervalIntegral.integral_congr fun x hx =>
    beta_kernel_ofReal s t x (by simpa only [uIcc_of_le zero_le_one] using hx)

theorem realBetaIntegral_eq_gamma (s t : ℝ) (hs : 0 < s) (ht : 0 < t) :
    realBetaIntegral s t = Real.Gamma s * Real.Gamma t / Real.Gamma (s + t) := by
  apply Complex.ofReal_injective
  rw [← realBetaIntegral_complex, Complex.betaIntegral_eq_Gamma_mul_div _ _ hs ht]
  rw [← Complex.ofReal_add, Complex.Gamma_ofReal]
  simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.Gamma_ofReal]

theorem realBetaIntegral_pos (s t : ℝ) (hs : 0 < s) (ht : 0 < t) :
    0 < realBetaIntegral s t := by
  rw [realBetaIntegral_eq_gamma s t hs ht]
  exact div_pos (mul_pos (Real.Gamma_pos_of_pos hs) (Real.Gamma_pos_of_pos ht))
    (Real.Gamma_pos_of_pos (add_pos hs ht))

theorem choose_shift_eq_pochhammer (a : ℝ) (k : ℕ) :
    Ring.choose (a + k - 1) k = (ascPochhammer ℝ k).eval a / (k.factorial : ℝ) := by
  rw [← Ring.multichoose_eq]
  apply (eq_div_iff (by positivity : (k.factorial : ℝ) ≠ 0)).mpr
  have H := Ring.factorial_nsmul_multichoose_eq_ascPochhammer a k
  simpa only [nsmul_eq_mul, ascPochhammer_smeval_cast, ascPochhammer_smeval_eq_eval, mul_comm] using H

theorem hasSum_pochhammer_rpow (a u : ℝ) (hu : |u| < 1) :
    HasSum (fun k : ℕ => (ascPochhammer ℝ k).eval a / (k.factorial : ℝ) * u ^ k)
      (1 / (1 - u) ^ a) := by
  have H := (Real.one_div_one_sub_rpow_hasFPowerSeriesOnBall_zero a).hasSum
    (show u ∈ Metric.eball (0 : ℝ) 1 from by simpa [enorm_eq_nnnorm] using! hu)
  simpa only [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul,
    choose_shift_eq_pochhammer, zero_add] using H

private def pochhammerCoefficient (a : ℝ) (k : ℕ) : ℝ :=
  (ascPochhammer ℝ k).eval a / (k.factorial : ℝ)

theorem pochhammerCoefficient_pos (a : ℝ) (ha : 0 < a) (k : ℕ) :
    0 < pochhammerCoefficient a k :=
  div_pos (ascPochhammer_pos k a ha) (by positivity)

theorem pochhammerCoefficient_succ (a : ℝ) (k : ℕ) :
    pochhammerCoefficient a (k + 1) = pochhammerCoefficient a k * (a + k) / (k + 1) := by
  unfold pochhammerCoefficient
  rw [ascPochhammer_succ_eval, Nat.factorial_succ]
  push_cast
  field_simp

theorem pochhammerCoefficient_le_one (a : ℝ) (ha : 0 < a) (ha1 : a ≤ 1) (k : ℕ) :
    pochhammerCoefficient a k ≤ 1 := by
  induction k with
  | zero => simp [pochhammerCoefficient]
  | succ k ih =>
    rw [pochhammerCoefficient_succ]
    apply (div_le_one (by positivity : (0 : ℝ) < (k : ℝ) + 1)).mpr
    exact (mul_le_mul_of_nonneg_right ih (by positivity)).trans (by linarith)

private def betaHalfTerm (s : ℝ) (k : ℕ) : ℝ :=
  pochhammerCoefficient (1 - s) k * (1 / 2 : ℝ) ^ k / (s + k)

theorem betaHalfTerm_nonneg (s : ℝ) (hs : 0 < s) (hs1 : s < 1) (k : ℕ) :
    0 ≤ betaHalfTerm s k := by
  unfold betaHalfTerm
  exact div_nonneg (mul_nonneg (pochhammerCoefficient_pos _ (by linarith) k).le
    (pow_nonneg (by norm_num) k)) (by positivity)

theorem betaHalfTerm_le_geometric (s : ℝ) (hs : 0 < s) (hs1 : s < 1) (k : ℕ) :
    betaHalfTerm s k ≤ (1 / 2 : ℝ) ^ k / s := by
  unfold betaHalfTerm
  apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (pochhammerCoefficient_le_one _ (by linarith) (by linarith) k)
    (pow_nonneg (by norm_num) k)) (by positivity)).trans
  simp only [one_mul]
  exact div_le_div_of_nonneg_left (pow_nonneg (by norm_num) k) hs (le_add_of_nonneg_right (Nat.cast_nonneg k))

theorem summable_betaHalfTerm (s : ℝ) (hs : 0 < s) (hs1 : s < 1) :
    Summable (betaHalfTerm s) := by
  apply Summable.of_nonneg_of_le (betaHalfTerm_nonneg s hs hs1)
    (betaHalfTerm_le_geometric s hs hs1)
  exact (hasSum_geometric_of_abs_lt_one (by norm_num : |(1 / 2 : ℝ)| < 1)).summable.div_const s

theorem lintegral_rpow_zero_Ioc (q s : ℝ) (hq : 0 < q) (hs : 0 < s) :
    (∫⁻ t in Ioc (0 : ℝ) q, ENNReal.ofReal (t ^ (s - 1))) =
      ENNReal.ofReal (q ^ s / s) := by
  have hi : IntervalIntegrable (fun t : ℝ => t ^ (s - 1)) volume 0 q :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  rw [← ofReal_integral_eq_lintegral_ofReal hi.1 (by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact Real.rpow_nonneg ht.1.le _)]
  rw [← intervalIntegral.integral_of_le hq.le,
    integral_rpow (Or.inl (by linarith : -1 < s - 1))]
  simp only [sub_add_cancel, Real.zero_rpow hs.ne', sub_zero]

theorem beta_half_integrand_series (s t : ℝ) (hs : 0 < s) (hs1 : s < 1)
    (ht : t ∈ Ioc (0 : ℝ) (1 / 2)) :
    ENNReal.ofReal (t ^ (s - 1) * (1 - t) ^ (s - 1)) =
      ∑' k : ℕ, ENNReal.ofReal (pochhammerCoefficient (1 - s) k * t ^ (s + k - 1)) := by
  have H := (hasSum_pochhammer_rpow (1 - s) t (by rw [abs_of_pos ht.1]; linarith [ht.2])).mul_left
    (t ^ (s - 1))
  have he (k : ℕ) : t ^ (s - 1) *
      ((ascPochhammer ℝ k).eval (1 - s) / (k.factorial : ℝ) * t ^ k) =
      pochhammerCoefficient (1 - s) k * t ^ (s + k - 1) := by
    rw [show s + (k : ℝ) - 1 = (s - 1) + k by ring, Real.rpow_add ht.1,
      Real.rpow_natCast]
    unfold pochhammerCoefficient
    ring
  have hr : 1 / (1 - t) ^ (1 - s) = (1 - t) ^ (s - 1) := by
    rw [show s - 1 = -(1 - s) by ring, Real.rpow_neg (by linarith [ht.2])]
    exact one_div _
  have H' : HasSum (fun k : ℕ => pochhammerCoefficient (1 - s) k * t ^ (s + k - 1))
      (t ^ (s - 1) * (1 - t) ^ (s - 1)) := by simpa only [he, hr] using H
  rw [← H'.tsum_eq]
  apply ENNReal.ofReal_tsum_of_nonneg _ H'.summable
  intro k
  exact mul_nonneg (pochhammerCoefficient_pos _ (by linarith) k).le (Real.rpow_nonneg ht.1.le _)

theorem lintegral_beta_half_series (s : ℝ) (hs : 0 < s) (hs1 : s < 1) :
    (∫⁻ t in Ioc (0 : ℝ) (1 / 2), ENNReal.ofReal (t ^ (s - 1) * (1 - t) ^ (s - 1))) =
      ENNReal.ofReal ((1 / 2 : ℝ) ^ s * ∑' k : ℕ, betaHalfTerm s k) := by
  calc
    _ = ∫⁻ t in Ioc (0 : ℝ) (1 / 2),
        ∑' k : ℕ, ENNReal.ofReal (pochhammerCoefficient (1 - s) k * t ^ (s + k - 1)) :=
      setLIntegral_congr_fun measurableSet_Ioc fun t ht => beta_half_integrand_series s t hs hs1 ht
    _ = ∑' k : ℕ, ∫⁻ t in Ioc (0 : ℝ) (1 / 2),
        ENNReal.ofReal (pochhammerCoefficient (1 - s) k * t ^ (s + k - 1)) := by
      apply lintegral_tsum
      intro k
      have hm : Measurable (fun t : ℝ => ENNReal.ofReal
        (pochhammerCoefficient (1 - s) k * t ^ (s + k - 1))) := by fun_prop
      exact hm.aemeasurable
    _ = ∑' k : ℕ, ENNReal.ofReal ((1 / 2 : ℝ) ^ s * betaHalfTerm s k) := by
      apply tsum_congr
      intro k
      rw [show (fun t : ℝ => ENNReal.ofReal (pochhammerCoefficient (1 - s) k * t ^ (s + k - 1))) =
        (fun t : ℝ => ENNReal.ofReal (pochhammerCoefficient (1 - s) k) *
          ENNReal.ofReal (t ^ (s + k - 1))) by
        funext t; exact ENNReal.ofReal_mul (pochhammerCoefficient_pos _ (by linarith) k).le]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        lintegral_rpow_zero_Ioc (1 / 2) (s + k) (by norm_num) (by positivity),
        ← ENNReal.ofReal_mul (pochhammerCoefficient_pos _ (by linarith) k).le,
        Real.rpow_add (by norm_num : (0 : ℝ) < 1 / 2), Real.rpow_natCast]
      congr 1
      unfold betaHalfTerm
      ring
    _ = _ := (ENNReal.ofReal_tsum_of_nonneg (fun k => mul_nonneg
      (Real.rpow_nonneg (by norm_num) _) (betaHalfTerm_nonneg s hs hs1 k))
      ((summable_betaHalfTerm s hs hs1).mul_left _)).symm.trans (by
        rw [tsum_mul_left])

theorem realBetaIntegral_diagonal_half (s : ℝ) (hs : 0 < s) :
    realBetaIntegral s s =
      2 * ∫ t in (0 : ℝ)..(1 / 2), t ^ (s - 1) * (1 - t) ^ (s - 1) := by
  have hi := realBetaIntegral_convergent s s hs hs
  have hmid : (1 / 2 : ℝ) ∈ uIcc (0 : ℝ) 1 := by norm_num
  obtain ⟨hi₁, hi₂⟩ := (IntervalIntegrable.trans_iff hmid).mp hi
  have hsym : (∫ t in (1 / 2 : ℝ)..1, t ^ (s - 1) * (1 - t) ^ (s - 1)) =
      ∫ t in (0 : ℝ)..(1 / 2), t ^ (s - 1) * (1 - t) ^ (s - 1) := by
    have H := intervalIntegral.integral_comp_sub_left
      (fun t : ℝ => t ^ (s - 1) * (1 - t) ^ (s - 1)) (a := (0 : ℝ)) (b := 1 / 2) 1
    norm_num only [sub_zero, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at H
    rw [← H]
    apply intervalIntegral.integral_congr
    intro t _
    dsimp only
    rw [show 1 - (1 - t) = t by ring, mul_comm]
  unfold realBetaIntegral
  rw [← intervalIntegral.integral_add_adjacent_intervals hi₁ hi₂, hsym]
  ring

theorem realBetaIntegral_diagonal_series (s : ℝ) (hs : 0 < s) (hs1 : s < 1) :
    realBetaIntegral s s =
      2 * (1 / 2 : ℝ) ^ s * ∑' k : ℕ, betaHalfTerm s k := by
  rw [realBetaIntegral_diagonal_half s hs]
  have hi := ((IntervalIntegrable.trans_iff
    (show (1 / 2 : ℝ) ∈ uIcc (0 : ℝ) 1 by norm_num)).mp (realBetaIntegral_convergent s s hs hs)).1
  have H := lintegral_beta_half_series s hs hs1
  have hn : 0 ≤ᵐ[volume.restrict (Ioc (0 : ℝ) (1 / 2))]
      (fun t : ℝ => t ^ (s - 1) * (1 - t) ^ (s - 1)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact mul_nonneg (Real.rpow_nonneg ht.1.le _) (Real.rpow_nonneg (by linarith [ht.2]) _)
  rw [← ofReal_integral_eq_lintegral_ofReal hi.1 hn,
    ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at H
  have hnonneg : 0 ≤ ∫ t in (0 : ℝ)..(1 / 2), t ^ (s - 1) * (1 - t) ^ (s - 1) := by
    rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    exact integral_nonneg_of_ae hn
  have he := (ENNReal.ofReal_eq_ofReal_iff hnonneg (mul_nonneg (Real.rpow_nonneg (by norm_num) _)
    (tsum_nonneg (betaHalfTerm_nonneg s hs hs1)))).mp H
  rw [he]
  ring

private def betaHalfPartial (s : ℝ) (N : ℕ) : ℝ :=
  ∑ k ∈ Finset.range N, betaHalfTerm s k

theorem betaHalfPartial_le (s : ℝ) (hs : 0 < s) (hs1 : s < 1) (N : ℕ) :
    betaHalfPartial s N ≤ ∑' k : ℕ, betaHalfTerm s k :=
  (summable_betaHalfTerm s hs hs1).sum_le_tsum _ (fun k _ => betaHalfTerm_nonneg s hs hs1 k)

theorem betaHalfSeries_le (s : ℝ) (hs : 0 < s) (hs1 : s < 1) (N : ℕ) :
    (∑' k : ℕ, betaHalfTerm s k) ≤ betaHalfPartial s N + 2 * (1 / 2 : ℝ) ^ N / s := by
  have ht (k : ℕ) : betaHalfTerm s (k + N) ≤ ((1 / 2 : ℝ) ^ N / s) * (1 / 2 : ℝ) ^ k := by
    apply (betaHalfTerm_le_geometric s hs hs1 (k + N)).trans_eq
    rw [pow_add]
    ring
  have hsumm : Summable (fun k : ℕ => betaHalfTerm s (k + N)) :=
    (summable_nat_add_iff N).mpr (summable_betaHalfTerm s hs hs1)
  have hgeom := (hasSum_geometric_of_abs_lt_one (by norm_num : |(1 / 2 : ℝ)| < 1)).mul_left
    ((1 / 2 : ℝ) ^ N / s)
  have htail := hsumm.tsum_le_tsum ht hgeom.summable
  rw [hgeom.tsum_eq] at htail
  have hsplit := (summable_betaHalfTerm s hs hs1).sum_add_tsum_nat_add N
  dsimp only [betaHalfPartial]
  rw [← hsplit]
  have he : ((1 / 2 : ℝ) ^ N / s) * (1 - 1 / 2)⁻¹ = 2 * (1 / 2 : ℝ) ^ N / s := by ring
  rw [he] at htail
  exact add_le_add le_rfl htail

theorem realBetaIntegral_diagonal_bounds (s : ℝ) (hs : 0 < s) (hs1 : s < 1) (N : ℕ) :
    2 * (1 / 2 : ℝ) ^ s * betaHalfPartial s N ≤ realBetaIntegral s s ∧
    realBetaIntegral s s ≤ 2 * (1 / 2 : ℝ) ^ s *
      (betaHalfPartial s N + 2 * (1 / 2 : ℝ) ^ N / s) := by
  rw [realBetaIntegral_diagonal_series s hs hs1]
  constructor
  · exact mul_le_mul_of_nonneg_left (betaHalfPartial_le s hs hs1 N) (by positivity)
  · exact mul_le_mul_of_nonneg_left (betaHalfSeries_le s hs hs1 N) (by positivity)

theorem negative_gamma_ratio_beta (x : ℝ) (hx : 0 < x) (hx1 : x < 1) :
    -Real.Gamma (-x) / Real.Gamma ((1 - x) / 2) ^ 2 =
      1 / (x * realBetaIntegral ((1 - x) / 2) ((1 - x) / 2)) := by
  have hb : 0 < (1 - x) / 2 := by linarith
  have hg := (Real.Gamma_pos_of_pos hb).ne'
  have hrec := Real.Gamma_add_one (neg_ne_zero.mpr hx.ne')
  have hgn : Real.Gamma (-x) ≠ 0 := by
    have hp := Real.Gamma_pos_of_pos (show 0 < -x + 1 by linarith)
    rw [hrec] at hp
    exact (mul_ne_zero_iff.mp hp.ne').2
  rw [realBetaIntegral_eq_gamma _ _ hb hb,
    show (1 - x) / 2 + (1 - x) / 2 = -x + 1 by ring, hrec]
  field_simp

theorem positive_gamma_ratio_beta (x : ℝ) (hx : 0 < x) :
    Real.Gamma x / Real.Gamma ((1 + x) / 2) ^ 2 =
      1 / (x * realBetaIntegral ((1 + x) / 2) ((1 + x) / 2)) := by
  have ha : 0 < (1 + x) / 2 := by linarith
  have hg := (Real.Gamma_pos_of_pos ha).ne'
  have hgx := (Real.Gamma_pos_of_pos hx).ne'
  rw [realBetaIntegral_eq_gamma _ _ ha ha,
    show (1 + x) / 2 + (1 + x) / 2 = x + 1 by ring, Real.Gamma_add_one hx.ne']
  field_simp

theorem beta5_lo : (52827 / 12500 : ℝ) ≤ realBetaIntegral (2 / 5) (2 / 5) := by
  have hsum : (2788231 / 1000000 : ℝ) ≤ betaHalfPartial (2 / 5) 24 := by
    norm_num [betaHalfPartial, Finset.sum_range_succ, betaHalfTerm, pochhammerCoefficient,
      ascPochhammer_succ_eval, Nat.factorial_succ]
  have hpow : (2 * (1 / 2 : ℝ) ^ (2 / 5 : ℝ)) ^ 5 = 8 := by
    rw [mul_pow, ← Real.rpow_natCast ((1 / 2 : ℝ) ^ (2 / 5 : ℝ)) 5,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    norm_num [Real.rpow_natCast]
  have hpref : (378929 / 250000 : ℝ) ≤ 2 * (1 / 2 : ℝ) ^ (2 / 5 : ℝ) := by
    apply le_of_pow_le_pow_left₀ (n := 5) (by decide) (by positivity)
    rw [hpow]; norm_num
  have hb := (realBetaIntegral_diagonal_bounds (2 / 5) (by norm_num) (by norm_num) 24).1
  have hm := mul_le_mul hpref hsum (by norm_num) (by positivity)
  norm_num at hm; linarith

set_option maxHeartbeats 2000000 in
theorem beta5_hi : realBetaIntegral (3 / 5) (3 / 5) ≤ (48307 / 20000 : ℝ) := by
  have hsum : betaHalfPartial (3 / 5) 24 + 2 * (1 / 2 : ℝ) ^ 24 / (3 / 5) ≤
      (1830489 / 1000000 : ℝ) := by
    norm_num [betaHalfPartial, Finset.sum_range_succ, betaHalfTerm, pochhammerCoefficient,
      ascPochhammer_succ_eval, Nat.factorial_succ]
  have hpow : (2 * (1 / 2 : ℝ) ^ (3 / 5 : ℝ)) ^ 5 = 4 := by
    rw [mul_pow, ← Real.rpow_natCast ((1 / 2 : ℝ) ^ (3 / 5 : ℝ)) 5,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    norm_num [Real.rpow_natCast]
  have hpref : 2 * (1 / 2 : ℝ) ^ (3 / 5 : ℝ) ≤ (329877 / 250000 : ℝ) := by
    apply le_of_pow_le_pow_left₀ (n := 5) (by decide) (by norm_num)
    rw [hpow]; norm_num
  have hb := (realBetaIntegral_diagonal_bounds (3 / 5) (by norm_num) (by norm_num) 24).2
  have hsnonneg : 0 ≤ betaHalfPartial (3 / 5) 24 + 2 * (1 / 2 : ℝ) ^ 24 / (3 / 5) :=
    add_nonneg (Finset.sum_nonneg fun k _ => betaHalfTerm_nonneg _ (by norm_num) (by norm_num) k)
      (by positivity)
  have hm := mul_le_mul hpref hsum hsnonneg (by norm_num)
  norm_num at hm; linarith

set_option maxHeartbeats 2000000 in
theorem beta6_lo : (80201 / 20000 : ℝ) ≤ realBetaIntegral (5 / 12) (5 / 12) := by
  have hsum : (2676391 / 1000000 : ℝ) ≤ betaHalfPartial (5 / 12) 24 := by
    norm_num [betaHalfPartial, Finset.sum_range_succ, betaHalfTerm, pochhammerCoefficient,
      ascPochhammer_succ_eval, Nat.factorial_succ]
  have hpow : (2 * (1 / 2 : ℝ) ^ (5 / 12 : ℝ)) ^ 12 = 128 := by
    rw [mul_pow, ← Real.rpow_natCast ((1 / 2 : ℝ) ^ (5 / 12 : ℝ)) 12,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    norm_num [Real.rpow_natCast]
  have hpref : (1498307 / 1000000 : ℝ) ≤ 2 * (1 / 2 : ℝ) ^ (5 / 12 : ℝ) := by
    apply le_of_pow_le_pow_left₀ (n := 12) (by decide) (by positivity)
    rw [hpow]; norm_num
  have hb := (realBetaIntegral_diagonal_bounds (5 / 12) (by norm_num) (by norm_num) 24).1
  have hm := mul_le_mul hpref hsum (by norm_num) (by positivity)
  norm_num at hm; linarith

set_option maxHeartbeats 2000000 in
theorem beta6_hi : realBetaIntegral (7 / 12) (7 / 12) ≤ (251903 / 100000 : ℝ) := by
  have hsum : betaHalfPartial (7 / 12) 24 + 2 * (1 / 2 : ℝ) ^ 24 / (7 / 12) ≤
      (94357 / 50000 : ℝ) := by
    norm_num [betaHalfPartial, Finset.sum_range_succ, betaHalfTerm, pochhammerCoefficient,
      ascPochhammer_succ_eval, Nat.factorial_succ]
  have hpow : (2 * (1 / 2 : ℝ) ^ (7 / 12 : ℝ)) ^ 12 = 32 := by
    rw [mul_pow, ← Real.rpow_natCast ((1 / 2 : ℝ) ^ (7 / 12 : ℝ)) 12,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    norm_num [Real.rpow_natCast]
  have hpref : 2 * (1 / 2 : ℝ) ^ (7 / 12 : ℝ) ≤ (33371 / 25000 : ℝ) := by
    apply le_of_pow_le_pow_left₀ (n := 12) (by decide) (by norm_num)
    rw [hpow]; norm_num
  have hb := (realBetaIntegral_diagonal_bounds (7 / 12) (by norm_num) (by norm_num) 24).2
  have hsnonneg : 0 ≤ betaHalfPartial (7 / 12) 24 + 2 * (1 / 2 : ℝ) ^ 24 / (7 / 12) :=
    add_nonneg (Finset.sum_nonneg fun k _ => betaHalfTerm_nonneg _ (by norm_num) (by norm_num) k)
      (by positivity)
  have hm := mul_le_mul hpref hsum hsnonneg (by norm_num)
  norm_num at hm; linarith

set_option maxHeartbeats 2000000 in
theorem beta7_lo : (386573 / 100000 : ℝ) ≤ realBetaIntegral (3 / 7) (3 / 7) := by
  have hsum : (325181 / 125000 : ℝ) ≤ betaHalfPartial (3 / 7) 24 := by
    norm_num [betaHalfPartial, Finset.sum_range_succ, betaHalfTerm, pochhammerCoefficient,
      ascPochhammer_succ_eval, Nat.factorial_succ]
  have hpow : (2 * (1 / 2 : ℝ) ^ (3 / 7 : ℝ)) ^ 7 = 16 := by
    rw [mul_pow, ← Real.rpow_natCast ((1 / 2 : ℝ) ^ (3 / 7 : ℝ)) 7,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    norm_num [Real.rpow_natCast]
  have hpref : (742997 / 500000 : ℝ) ≤ 2 * (1 / 2 : ℝ) ^ (3 / 7 : ℝ) := by
    apply le_of_pow_le_pow_left₀ (n := 7) (by decide) (by positivity)
    rw [hpow]; norm_num
  have hb := (realBetaIntegral_diagonal_bounds (3 / 7) (by norm_num) (by norm_num) 24).1
  have hm := mul_le_mul hpref hsum (by norm_num) (by positivity)
  norm_num at hm; linarith

set_option maxHeartbeats 2000000 in
theorem beta7_hi : realBetaIntegral (4 / 7) (4 / 7) ≤ (64921 / 25000 : ℝ) := by
  have hsum : betaHalfPartial (4 / 7) 24 + 2 * (1 / 2 : ℝ) ^ 24 / (4 / 7) ≤
      (12059 / 6250 : ℝ) := by
    norm_num [betaHalfPartial, Finset.sum_range_succ, betaHalfTerm, pochhammerCoefficient,
      ascPochhammer_succ_eval, Nat.factorial_succ]
  have hpow : (2 * (1 / 2 : ℝ) ^ (4 / 7 : ℝ)) ^ 7 = 8 := by
    rw [mul_pow, ← Real.rpow_natCast ((1 / 2 : ℝ) ^ (4 / 7 : ℝ)) 7,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    norm_num [Real.rpow_natCast]
  have hpref : 2 * (1 / 2 : ℝ) ^ (4 / 7 : ℝ) ≤ (1345901 / 1000000 : ℝ) := by
    apply le_of_pow_le_pow_left₀ (n := 7) (by decide) (by norm_num)
    rw [hpow]; norm_num
  have hb := (realBetaIntegral_diagonal_bounds (4 / 7) (by norm_num) (by norm_num) 24).2
  have hsnonneg : 0 ≤ betaHalfPartial (4 / 7) 24 + 2 * (1 / 2 : ℝ) ^ 24 / (4 / 7) :=
    add_nonneg (Finset.sum_nonneg fun k _ => betaHalfTerm_nonneg _ (by norm_num) (by norm_num) k)
      (by positivity)
  have hm := mul_le_mul hpref hsum hsnonneg (by norm_num)
  norm_num at hm; linarith

end


theorem Un_and_Hsq_bounds_567 (n : ℕ) (hn5 : 5 ≤ n) (hn7 : n ≤ 7) :
    let U : ℝ := 2 * Real.pi - 2 * Real.pi * Real.Gamma (-(1 / (n : ℝ))) /
      Real.Gamma ((1 - 1 / (n : ℝ)) / 2) ^ 2
    U ≤ (if n = 5 then (14 : ℝ) else if n = 6 then 16 else 18) ∧
    -(Real.Gamma (-(1 / (n : ℝ))) / Real.Gamma ((1 - 1 / (n : ℝ)) / 2) ^ 2) ≤
      (if n = 5 then (109 / 100 : ℝ) ^ 2 else if n = 6 then (49 / 40 : ℝ) ^ 2 else (27 / 20 : ℝ) ^ 2) := by
  intro U
  have hUeq : U = 2 * Real.pi + 2 * Real.pi * (n : ℝ) /
      realBetaIntegral (((n : ℝ) - 1) / (2 * (n : ℝ))) (((n : ℝ) - 1) / (2 * (n : ℝ))) := by
    have hn0 : (0 : ℝ) < n := by positivity
    have hneg := negative_gamma_ratio_beta (1 / (n : ℝ)) (by positivity)
      (by rw [div_lt_one hn0]; exact_mod_cast (by omega : 1 < n))
    have h1 : (1 - 1 / (n : ℝ)) / 2 = ((n : ℝ) - 1) / (2 * (n : ℝ)) := by field_simp
    rw [h1] at hneg
    dsimp only [U]
    calc 2 * Real.pi - 2 * Real.pi * Real.Gamma (-(1 / (n : ℝ))) / Real.Gamma ((1 - 1 / (n : ℝ)) / 2) ^ 2
        = 2 * Real.pi + 2 * Real.pi * (-Real.Gamma (-(1 / (n : ℝ))) / Real.Gamma ((1 - 1 / (n : ℝ)) / 2) ^ 2) := by ring
      _ = 2 * Real.pi + 2 * Real.pi * (1 / (1 / (n : ℝ) * realBetaIntegral (((n : ℝ) - 1) / (2 * (n : ℝ))) (((n : ℝ) - 1) / (2 * (n : ℝ))))) := by rw [h1, hneg]
      _ = _ := by field_simp
  have hHsq : -(Real.Gamma (-(1 / (n : ℝ))) / Real.Gamma ((1 - 1 / (n : ℝ)) / 2) ^ 2) =
      (n : ℝ) / realBetaIntegral (((n : ℝ) - 1) / (2 * (n : ℝ))) (((n : ℝ) - 1) / (2 * (n : ℝ))) := by
    have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    have h1 : 2 * Real.pi * (-(Real.Gamma (-(1 / (n : ℝ))) / Real.Gamma ((1 - 1 / (n : ℝ)) / 2) ^ 2)) =
        2 * Real.pi * ((n : ℝ) / realBetaIntegral (((n : ℝ) - 1) / (2 * (n : ℝ))) (((n : ℝ) - 1) / (2 * (n : ℝ)))) := by
      dsimp only [U] at hUeq
      have e1 : 2 * Real.pi * (-(Real.Gamma (-(1 / (n : ℝ))) / Real.Gamma ((1 - 1 / (n : ℝ)) / 2) ^ 2)) =
          -(2 * Real.pi * Real.Gamma (-(1 / (n : ℝ))) / Real.Gamma ((1 - 1 / (n : ℝ)) / 2) ^ 2) := by ring
      have e2 : 2 * Real.pi * ((n : ℝ) / realBetaIntegral (((n : ℝ) - 1) / (2 * (n : ℝ))) (((n : ℝ) - 1) / (2 * (n : ℝ)))) =
          2 * Real.pi * (n : ℝ) / realBetaIntegral (((n : ℝ) - 1) / (2 * (n : ℝ))) (((n : ℝ) - 1) / (2 * (n : ℝ))) := by ring
      linarith
    exact mul_left_cancel₀ hpi h1
  have hp := Real.pi_lt_d4
  rw [hUeq, hHsq]
  interval_cases n
  · have hb : (5 : ℝ) / realBetaIntegral (2 / 5) (2 / 5) ≤ 5 / (52827 / 12500) :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) beta5_lo
    have h1 : (((5 : ℕ) : ℝ) - 1) / (2 * ((5 : ℕ) : ℝ)) = 2 / 5 := by norm_num
    rw [h1]
    constructor
    · simp only [Nat.cast_ofNat, ite_true]
      have : 2 * Real.pi * 5 / realBetaIntegral (2 / 5) (2 / 5) = 2 * Real.pi * (5 / realBetaIntegral (2 / 5) (2 / 5)) := by ring
      rw [this]; nlinarith [Real.pi_pos]
    · simp only [Nat.cast_ofNat, ite_true]; norm_num at hb ⊢; linarith
  · have hb : (6 : ℝ) / realBetaIntegral (5 / 12) (5 / 12) ≤ 6 / (80201 / 20000) :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) beta6_lo
    have h1 : (((6 : ℕ) : ℝ) - 1) / (2 * ((6 : ℕ) : ℝ)) = 5 / 12 := by norm_num
    rw [h1]
    constructor
    · simp only [Nat.cast_ofNat, show (6 : ℕ) ≠ 5 by decide, ite_false, ite_true]
      have : 2 * Real.pi * 6 / realBetaIntegral (5 / 12) (5 / 12) = 2 * Real.pi * (6 / realBetaIntegral (5 / 12) (5 / 12)) := by ring
      rw [this]; nlinarith [Real.pi_pos]
    · simp only [Nat.cast_ofNat, show (6 : ℕ) ≠ 5 by decide, ite_false, ite_true]; norm_num at hb ⊢; linarith
  · have hb : (7 : ℝ) / realBetaIntegral (3 / 7) (3 / 7) ≤ 7 / (386573 / 100000) :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) beta7_lo
    have h1 : (((7 : ℕ) : ℝ) - 1) / (2 * ((7 : ℕ) : ℝ)) = 3 / 7 := by norm_num
    rw [h1]
    constructor
    · simp only [Nat.cast_ofNat, show (7 : ℕ) ≠ 5 by decide, show (7 : ℕ) ≠ 6 by decide, ite_false]
      have : 2 * Real.pi * 7 / realBetaIntegral (3 / 7) (3 / 7) = 2 * Real.pi * (7 / realBetaIntegral (3 / 7) (3 / 7)) := by ring
      rw [this]; nlinarith [Real.pi_pos]
    · simp only [Nat.cast_ofNat, show (7 : ℕ) ≠ 5 by decide, show (7 : ℕ) ≠ 6 by decide, ite_false]; norm_num at hb ⊢; linarith

end UniversalBounds567


end OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H1_R1_H2_R1
