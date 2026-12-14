import OMAStatements.S_mo_481899
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

namespace OMA.S_mo_481899_Proof

open OMA.S_mo_481899 MeasureTheory

private lemma continuous_reluRidge (t : ℝ) : Continuous (reluRidge t) := by
  unfold reluRidge
  exact ((continuous_const.mul continuous_id).add continuous_const).max continuous_const

private lemma nonneg_reluRidge (t x : ℝ) : 0 ≤ reluRidge t x :=
  le_max_right _ _

private lemma reluRidge_zero {t : ℝ} (ht : 0 ≤ t) : reluRidge t 0 = t := by
  unfold reluRidge
  simp [ht]

private lemma integral_reluRidge_sq {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    (∫ x in Set.Icc (0 : ℝ) 1, (reluRidge t x) ^ 2) = t ^ 3 / 3 := by
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  have hcont : Continuous (fun x : ℝ => (reluRidge t x) ^ 2) :=
    (continuous_reluRidge t).pow 2
  have hsplit := (intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (μ := volume) 0 t)
    (hcont.intervalIntegrable (μ := volume) t 1)).symm
  rw [hsplit]
  have hright : (∫ x in t..1, (reluRidge t x) ^ 2) = 0 := by
    have hcongr : (∫ x in t..1, (reluRidge t x) ^ 2) = ∫ _x in t..1, (0 : ℝ) := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [Set.uIcc_of_le ht1] at hx
      unfold reluRidge
      have hle : (-1 : ℝ) * x + t ≤ 0 := by linarith [hx.1]
      rw [max_eq_right hle]
      norm_num
    rw [hcongr]
    simp
  have hleft : (∫ x in (0 : ℝ)..t, (reluRidge t x) ^ 2) = t ^ 3 / 3 := by
    have hcongr : (∫ x in (0 : ℝ)..t, (reluRidge t x) ^ 2) = ∫ x in (0 : ℝ)..t, (t - x) ^ 2 := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [Set.uIcc_of_le (le_of_lt ht0)] at hx
      unfold reluRidge
      have hge : (0 : ℝ) ≤ (-1 : ℝ) * x + t := by linarith [hx.2]
      rw [max_eq_left hge]
      ring
    rw [hcongr]
    have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) t,
        HasDerivAt (fun y : ℝ => -((t - y) ^ 3 / 3)) ((t - x) ^ 2) x := by
      intro x _
      have h1 : HasDerivAt (fun y : ℝ => t - y) (0 - 1) x :=
        (hasDerivAt_const x t).sub (hasDerivAt_id x)
      have h2 : HasDerivAt (fun y : ℝ => (t - y) ^ 3) (3 * (t - x) ^ 2 * (0 - 1)) x := by
        have hcb : HasDerivAt (fun y : ℝ => (t - y) * (t - y) * (t - y))
            (((0 - 1) * (t - x) + (t - x) * (0 - 1)) * (t - x) + (t - x) * (t - x) * (0 - 1)) x :=
          (h1.mul h1).mul h1
        have hfun : (fun y : ℝ => (t - y) ^ 3) = fun y : ℝ => (t - y) * (t - y) * (t - y) := by
          funext y; ring
        rw [hfun]
        convert hcb using 1
        ring
      have h3 : HasDerivAt (fun y : ℝ => -((t - y) ^ 3 / 3))
          (-(3 * (t - x) ^ 2 * (0 - 1) / 3)) x := (h2.div_const 3).neg
      convert h3 using 1
      ring
    have hint : IntervalIntegrable (fun x : ℝ => (t - x) ^ 2) volume 0 t :=
      ((continuous_const.sub continuous_id).pow 2).intervalIntegrable 0 t
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    ring
  rw [hleft, hright, add_zero]

private lemma cauchy_schwarz_Icc {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    (∫ x in Set.Icc (0 : ℝ) 1, f x * g x) ^ 2 ≤
      (∫ x in Set.Icc (0 : ℝ) 1, (f x) ^ 2) * (∫ x in Set.Icc (0 : ℝ) 1, (g x) ^ 2) := by
  set A : ℝ := ∫ x in Set.Icc (0 : ℝ) 1, (f x) ^ 2
  set B : ℝ := ∫ x in Set.Icc (0 : ℝ) 1, f x * g x
  set D : ℝ := ∫ x in Set.Icc (0 : ℝ) 1, (g x) ^ 2
  have hA_int : IntegrableOn (fun x => (f x) ^ 2) (Set.Icc (0 : ℝ) 1) volume :=
    (hf.pow 2).continuousOn.integrableOn_Icc
  have hB_int : IntegrableOn (fun x => f x * g x) (Set.Icc (0 : ℝ) 1) volume :=
    (hf.mul hg).continuousOn.integrableOn_Icc
  have hD_int : IntegrableOn (fun x => (g x) ^ 2) (Set.Icc (0 : ℝ) 1) volume :=
    (hg.pow 2).continuousOn.integrableOn_Icc
  have hquad : ∀ lam : ℝ, 0 ≤ A - 2 * lam * B + lam ^ 2 * D := by
    intro lam
    have hnonneg : 0 ≤ ∫ x in Set.Icc (0 : ℝ) 1, (f x - lam * g x) ^ 2 :=
      setIntegral_nonneg measurableSet_Icc fun x _ => sq_nonneg _
    have hexpand : (fun x : ℝ => (f x - lam * g x) ^ 2) =
        fun x => ((f x) ^ 2 - (2 * lam) * (f x * g x)) + (lam ^ 2) * (g x) ^ 2 := by
      funext x
      ring
    have hsub_int : IntegrableOn (fun x => (f x) ^ 2 - (2 * lam) * (f x * g x))
        (Set.Icc (0 : ℝ) 1) volume :=
      hA_int.sub (hB_int.const_mul (2 * lam))
    rw [hexpand,
      integral_add hsub_int (hD_int.const_mul (lam ^ 2)),
      integral_sub hA_int (hB_int.const_mul (2 * lam)),
      integral_const_mul, integral_const_mul] at hnonneg
    dsimp [A, B, D]
    linarith
  have hD_nonneg : 0 ≤ D :=
    setIntegral_nonneg measurableSet_Icc fun x _ => sq_nonneg _
  rcases eq_or_lt_of_le hD_nonneg with hD0 | hDpos
  · have hB0 : B = 0 := by
      by_contra hBne
      have h := hquad ((A + 1) / (2 * B))
      rw [← hD0, mul_zero, add_zero] at h
      have hmul : 2 * ((A + 1) / (2 * B)) * B = A + 1 := by
        field_simp [hBne]
      linarith
    rw [hB0, ← hD0]
    norm_num
  · have h := hquad (B / D)
    have hmul : A - 2 * (B / D) * B + (B / D) ^ 2 * D = A - B ^ 2 / D := by
      have hDne : D ≠ 0 := ne_of_gt hDpos
      field_simp [hDne]
      ring
    rw [hmul] at h
    have hle : B ^ 2 / D ≤ A := by linarith
    exact (div_le_iff₀ hDpos).mp hle

private lemma part1 (C : ℝ) :
    ∃ (t : ℝ) (w : ℝ → ℝ),
      0 < t ∧ t < 1 ∧
      Continuous (reluRidge t) ∧
      (∀ x : ℝ, 0 ≤ reluRidge t x) ∧
      reluRidge t ≠ 0 ∧
      w ∈ Submodule.span ℝ ({reluRidge t} : Set (ℝ → ℝ)) ∧
      (∫ x in Set.Icc (0 : ℝ) 1, reluRidge t x * w x) = reluRidge t 0 ∧
      C < ∫ x in Set.Icc (0 : ℝ) 1, (w x) ^ 2 := by
  set t : ℝ := min (1 / 2 : ℝ) (1 / (max C 0 + 1))
  have ht0 : 0 < t := lt_min (by norm_num) (by positivity)
  have ht1 : t < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have ht_le : t ≤ 1 / (max C 0 + 1) := min_le_right _ _
  let w : ℝ → ℝ := (3 / t ^ 2) • reluRidge t
  refine ⟨t, w, ht0, ht1, continuous_reluRidge t, nonneg_reluRidge t, ?_, ?_, ?_, ?_⟩
  · intro h0
    have hval := congrFun h0 0
    rw [reluRidge_zero (le_of_lt ht0)] at hval
    simp at hval
    linarith
  · exact Submodule.smul_mem _ (3 / t ^ 2) (Submodule.subset_span (Set.mem_singleton _))
  · have hmul : (fun x : ℝ => reluRidge t x * w x) =
        fun x => (3 / t ^ 2) * (reluRidge t x) ^ 2 := by
      funext x
      simp [w, Pi.smul_apply, smul_eq_mul]
      ring
    rw [hmul, integral_const_mul, integral_reluRidge_sq ht0 (le_of_lt ht1),
      reluRidge_zero (le_of_lt ht0)]
    have htne : t ≠ 0 := ne_of_gt ht0
    field_simp [htne]
  · have hsq : (fun x : ℝ => (w x) ^ 2) =
        fun x => (3 / t ^ 2) ^ 2 * (reluRidge t x) ^ 2 := by
      funext x
      simp [w, Pi.smul_apply, smul_eq_mul]
      ring
    rw [hsq, integral_const_mul, integral_reluRidge_sq ht0 (le_of_lt ht1)]
    have hval : (3 / t ^ 2) ^ 2 * (t ^ 3 / 3) = 3 / t := by
      have htne : t ≠ 0 := ne_of_gt ht0
      field_simp [htne]
    rw [hval]
    have hden_pos : 0 < max C 0 + 1 := by positivity
    have h3 : max C 0 + 1 ≤ 1 / t := by
      rw [le_div_iff₀ ht0]
      have h1 := (le_div_iff₀ hden_pos).mp ht_le
      linarith
    have hC_le : C ≤ max C 0 := le_max_left C 0
    have h3t : 3 / t = 3 * (1 / t) := by ring
    linarith

private lemma linearIndependent_reluRidge {n : ℕ} {t : Fin n → ℝ}
    (ht_mono : StrictMono t) (ht_pos : ∀ i : Fin n, 0 < t i) (ht_le : ∀ i : Fin n, t i ≤ 1) :
    LinearIndependent ℝ (fun i : Fin n => fun x : Set.Icc (0 : ℝ) 1 => reluRidge (t i) x.1) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hdown : ∀ k : ℕ, ∀ i : Fin n, n - k ≤ i.1 → c i = 0 := by
    intro k
    induction k with
    | zero =>
      intro i hi
      omega
    | succ k ih =>
      intro i hi
      by_cases hprev : n - k ≤ i.1
      · exact ih i hprev
      · have hi_eq : i.1 = n - (k + 1) := by omega
        have hx0_exists : ∃ x0 : Set.Icc (0 : ℝ) 1,
            x0.1 < t i ∧ ∀ j : Fin n, j.1 < i.1 → t j ≤ x0.1 := by
          rcases Nat.eq_zero_or_pos i.1 with hi0 | hipos
          · refine ⟨⟨0, by norm_num, by norm_num⟩, ht_pos i, ?_⟩
            intro j hj
            omega
          · let iprev : Fin n := ⟨i.1 - 1, by omega⟩
            refine ⟨⟨t iprev, le_of_lt (ht_pos iprev), ht_le iprev⟩, ?_, ?_⟩
            · exact ht_mono (show iprev < i by change i.1 - 1 < i.1; omega)
            · intro j hj
              have hjle : j ≤ iprev := show j.1 ≤ i.1 - 1 by omega
              exact ht_mono.monotone hjle
        obtain ⟨x0, hx0_lt, hx0_ge⟩ := hx0_exists
        have heval := congrFun hc x0
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at heval
        have hsingle : (∑ j : Fin n, c j * reluRidge (t j) x0.1) = c i * reluRidge (t i) x0.1 := by
          rw [Finset.sum_eq_single i]
          · intro j _ hji
            rcases lt_or_gt_of_ne (fun h => hji (Fin.ext h)) with hlt | hgt
            · unfold reluRidge
              have hle : (-1 : ℝ) * x0.1 + t j ≤ 0 := by linarith [hx0_ge j hlt]
              rw [max_eq_right hle, mul_zero]
            · have hcj : c j = 0 := ih j (by omega)
              rw [hcj, zero_mul]
          · intro h; exact False.elim (h (Finset.mem_univ i))
        rw [hsingle] at heval
        have hpos : 0 < reluRidge (t i) x0.1 := by
          unfold reluRidge
          have h1 : 0 < (-1 : ℝ) * x0.1 + t i := by linarith
          exact lt_of_lt_of_le h1 (le_max_left _ _)
        rcases mul_eq_zero.mp heval with hci | hzero
        · exact hci
        · linarith
  intro i
  exact hdown n i (by omega)

private lemma part2 (C : ℝ) (n : ℕ) (hn : 1 ≤ n) :
    ∃ t : Fin n → ℝ,
      Function.Injective t ∧
      (∀ i : Fin n, Continuous (reluRidge (t i)) ∧ ∀ x : ℝ, 0 ≤ reluRidge (t i) x) ∧
      LinearIndependent ℝ (fun i : Fin n => fun x : Set.Icc (0 : ℝ) 1 => reluRidge (t i) x.1) ∧
      ∀ w : ℝ → ℝ, Continuous w →
        (∀ i : Fin n, (∫ x in Set.Icc (0 : ℝ) 1, reluRidge (t i) x * w x) = reluRidge (t i) 0) →
        C * (n : ℝ) < ∫ x in Set.Icc (0 : ℝ) 1, (w x) ^ 2 := by
  set t0 : ℝ := min (1 / 2 : ℝ) (1 / (max C 0 * (n : ℝ) + 1))
  have ht0_pos : 0 < t0 := lt_min (by norm_num) (by positivity)
  have ht0_half : t0 ≤ 1 / 2 := min_le_left _ _
  have ht0_ub : t0 ≤ 1 / (max C 0 * (n : ℝ) + 1) := min_le_right _ _
  let t : Fin n → ℝ := fun i => t0 + (i.1 : ℝ) * (1 - t0) / (n : ℝ)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have ht_mono : StrictMono t := by
    intro i j hij
    dsimp [t]
    have hijR : (i.1 : ℝ) < (j.1 : ℝ) := Nat.cast_lt.mpr hij
    have hstep : 0 < (1 - t0) / (n : ℝ) := div_pos (by linarith) hn_pos
    have hmul : (i.1 : ℝ) * ((1 - t0) / (n : ℝ)) < (j.1 : ℝ) * ((1 - t0) / (n : ℝ)) :=
      mul_lt_mul_of_pos_right hijR hstep
    have heq1 : (i.1 : ℝ) * (1 - t0) / (n : ℝ) = (i.1 : ℝ) * ((1 - t0) / (n : ℝ)) := by ring
    have heq2 : (j.1 : ℝ) * (1 - t0) / (n : ℝ) = (j.1 : ℝ) * ((1 - t0) / (n : ℝ)) := by ring
    linarith
  have ht_pos : ∀ i : Fin n, 0 < t i := by
    intro i
    dsimp [t]
    have hnonneg : 0 ≤ (i.1 : ℝ) * (1 - t0) / (n : ℝ) := by
      exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (by linarith)) (le_of_lt hn_pos)
    linarith
  have ht_le : ∀ i : Fin n, t i ≤ 1 := by
    intro i
    dsimp [t]
    have hi_le : (i.1 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (le_of_lt i.2)
    have hdiv : (i.1 : ℝ) * (1 - t0) / (n : ℝ) ≤ 1 - t0 := by
      rw [div_le_iff₀ hn_pos]
      nlinarith
    linarith
  refine ⟨t, ht_mono.injective, fun i => ⟨continuous_reluRidge (t i), nonneg_reluRidge (t i)⟩,
    linearIndependent_reluRidge ht_mono ht_pos ht_le, ?_⟩
  intro w hw hdirac
  let i0 : Fin n := ⟨0, by omega⟩
  have ht_i0 : t i0 = t0 := by
    dsimp [t, i0]
    simp
  have hcs := cauchy_schwarz_Icc (continuous_reluRidge t0) hw
  have hd0 : (∫ x in Set.Icc (0 : ℝ) 1, reluRidge t0 x * w x) = t0 := by
    have h := hdirac i0
    rw [ht_i0, reluRidge_zero (le_of_lt ht0_pos)] at h
    exact h
  rw [hd0, integral_reluRidge_sq ht0_pos (by linarith)] at hcs
  have hlb : 3 / t0 ≤ ∫ x in Set.Icc (0 : ℝ) 1, (w x) ^ 2 := by
    have ht3_pos : 0 < t0 ^ 3 / 3 := by positivity
    have hdiv := (div_le_iff₀ ht3_pos).mpr (by linarith : t0 ^ 2 ≤ (∫ x in Set.Icc (0 : ℝ) 1, (w x) ^ 2) * (t0 ^ 3 / 3))
    have heq : t0 ^ 2 / (t0 ^ 3 / 3) = 3 / t0 := by
      have htne : t0 ≠ 0 := ne_of_gt ht0_pos
      field_simp [htne]
    linarith
  have hden_pos : 0 < max C 0 * (n : ℝ) + 1 := by positivity
  have hinv : max C 0 * (n : ℝ) + 1 ≤ 1 / t0 := by
    rw [le_div_iff₀ ht0_pos]
    have h1 := (le_div_iff₀ hden_pos).mp ht0_ub
    linarith
  have hCn_le : C * (n : ℝ) ≤ max C 0 * (n : ℝ) :=
    mul_le_mul_of_nonneg_right (le_max_left C 0) (le_of_lt hn_pos)
  have h3t : 3 / t0 = 3 * (1 / t0) := by ring
  linarith

end OMA.S_mo_481899_Proof

theorem OMA.solution : type_of% @OMA.S_mo_481899.main :=
  ⟨OMA.S_mo_481899_Proof.part1, OMA.S_mo_481899_Proof.part2⟩
