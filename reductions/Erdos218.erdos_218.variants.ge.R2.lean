import FormalConjectures.ErdosProblems.«218»
import Mathlib.Data.Nat.Prime.Nth

-- Reduction Erdos218.erdos_218.variants.ge.R2
-- Credit: @aptimass

namespace OMA.R_Erdos218_erdos_218_variants_ge_R2

open Finset Filter
open scoped Topology

-- The cutoff T is held fixed across the first N comparisons.
-- A weak descent scores +1, a strict ascent scores -1.
def H1 : Prop :=
  Tendsto (fun N : ℕ =>
    let T := (N + 1).nth Nat.Prime / N + 1
    (∑ i ∈ range N, if max (primeGap i) (primeGap (i + 1)) ≤ T then
      (if primeGap (i + 1) ≤ primeGap i then (1 : ℝ) else -1) else 0) / N)
    atTop (𝓝 0)

-- Both gaps lie above T, but at most a fixed multiple of T.
def H2 : Prop :=
  ∀ K : ℕ, 1 < K → Tendsto (fun N : ℕ =>
    let T := (N + 1).nth Nat.Prime / N + 1
    (∑ i ∈ range N, if T < min (primeGap i) (primeGap (i + 1)) ∧
        max (primeGap i) (primeGap (i + 1)) ≤ K * T then
      (if primeGap (i + 1) ≤ primeGap i then (1 : ℝ) else -1) else 0) / N)
    atTop (𝓝 0)

-- A crossing contributes exactly the change of the indicator of the lower interval.
-- Any remaining uncounted pair has a gap larger than K*T.
lemma step_bound (a b T K : ℕ) :
    let w : ℝ := if b ≤ a then 1 else -1
    let s := if max a b ≤ T then w else 0
    let m := if T < min a b ∧ max a b ≤ K * T then w else 0
    let c := (if b ≤ T then (1 : ℝ) else 0) - (if a ≤ T then 1 else 0)
    |w - s - m - c| * ((K * T : ℕ) : ℝ) ≤ (a : ℝ) + b := by
  by_cases ha : a ≤ T
  · by_cases hb : b ≤ T
    · simp [max_le ha hb, not_lt.mpr ha, lt_min_iff, ha, hb]
      positivity
    · have hab : ¬b ≤ a := by omega
      simp [max_le_iff, lt_min_iff, ha, hb, hab, not_lt.mpr ha]
      positivity
  · by_cases hb : b ≤ T
    · have hba : b ≤ a := by omega
      simp [max_le_iff, lt_min_iff, ha, hb, hba, not_lt.mpr hb]
      positivity
    · have hmin : T < min a b := lt_min (by omega) (by omega)
      by_cases hm : max a b ≤ K * T
      · simp [max_le_iff, ha, hb, hmin, hm, (max_le_iff.mp hm).1, (max_le_iff.mp hm).2]
        positivity
      · have hcost : K * T ≤ a + b := by simp only [max_le_iff] at hm; omega
        have hr : ((K * T : ℕ) : ℝ) ≤ (a : ℝ) + b := by exact_mod_cast hcost
        simp only [show ¬max a b ≤ T by simp [max_le_iff, ha], if_false, hmin, hm,
          and_false, ha, hb, sub_zero, sub_self]
        split_ifs <;> simpa using hr

lemma prefix_bound (g : ℕ → ℕ) (N T K : ℕ) :
    let w := fun i => if g (i + 1) ≤ g i then (1 : ℝ) else -1
    let s := fun i => if max (g i) (g (i + 1)) ≤ T then w i else 0
    let m := fun i => if T < min (g i) (g (i + 1)) ∧ max (g i) (g (i + 1)) ≤ K * T
      then w i else 0
    let c := fun i => if g i ≤ T then (1 : ℝ) else 0
    |(∑ i ∈ range N, w i) - (∑ i ∈ range N, s i) - (∑ i ∈ range N, m i) -
      (c N - c 0)| * ((K * T : ℕ) : ℝ) ≤ ∑ i ∈ range N, ((g i : ℝ) + g (i + 1)) := by
  intro w s m c
  have tel : (∑ i ∈ range N, (c (i+1) - c i)) = c N - c 0 := by
    induction N with
    | zero => simp
    | succ n ih => rw [sum_range_succ, ih]; ring
  rw [← tel, ← sum_sub_distrib, ← sum_sub_distrib, ← sum_sub_distrib]
  refine (mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs _ _) (by positivity)).trans ?_
  rw [sum_mul]
  exact sum_le_sum fun i _ => step_bound (g i) (g (i+1)) T K

lemma gap_budget (N : ℕ) :
    ∑ i ∈ range N, ((primeGap i : ℝ) + primeGap (i + 1)) ≤
      2 * ((N+1).nth Nat.Prime : ℝ) := by
  have hp (n : ℕ) : (primeGap n : ℝ) =
      ((n+1).nth Nat.Prime : ℝ) - (n.nth Nat.Prime : ℝ) := by
    unfold primeGap
    rw [Nat.cast_sub ((Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone (Nat.le_succ n))]
  have eqn : (∑ i ∈ range N, ((primeGap i : ℝ) + primeGap (i+1))) =
      (N.nth Nat.Prime : ℝ) + ((N+1).nth Nat.Prime : ℝ) -
        ((0 : ℕ).nth Nat.Prime : ℝ) - ((1 : ℕ).nth Nat.Prime : ℝ) := by
    induction N with
    | zero => simp
    | succ n ih => rw [sum_range_succ, ih, hp n, hp (n+1)]; ring
  rw [eqn]
  have h := (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone (Nat.le_succ N)
  have hh : (N.nth Nat.Prime : ℝ) ≤ ((N+1).nth Nat.Prime : ℝ) := by exact_mod_cast h
  linarith [Nat.cast_nonneg (α := ℝ) ((0 : ℕ).nth Nat.Prime),
    Nat.cast_nonneg (α := ℝ) ((1 : ℕ).nth Nat.Prime)]

theorem main : H1 → H2 → type_of% @Erdos218.erdos_218.variants.ge := by
  intro h1 h2
  let T := fun N : ℕ => (N + 1).nth Nat.Prime / N + 1
  let w := fun i : ℕ => if primeGap (i+1) ≤ primeGap i then (1 : ℝ) else -1
  let S := fun N => ∑ i ∈ range N,
    if max (primeGap i) (primeGap (i+1)) ≤ T N then w i else 0
  let M := fun K N => ∑ i ∈ range N,
    if T N < min (primeGap i) (primeGap (i+1)) ∧ max (primeGap i) (primeGap (i+1)) ≤ K * T N
    then w i else 0
  change Tendsto (fun N => S N / N) atTop (𝓝 0) at h1
  change ∀ K : ℕ, 1 < K → Tendsto (fun N => M K N / N) atTop (𝓝 0) at h2
  have hsum : Tendsto (fun N : ℕ => (∑ i ∈ range N, w i) / N) atTop (𝓝 0) := by
    apply Metric.tendsto_atTop.mpr
    intro ε he
    obtain ⟨K, hk⟩ := exists_nat_gt (max (1 : ℝ) (8 / ε))
    have hk1 : 1 < K := by exact_mod_cast lt_of_le_of_lt (le_max_left _ _) hk
    have hkε : 8 < (K : ℝ) * ε :=
      (div_lt_iff₀ he).mp ((le_max_right _ _).trans_lt hk)
    obtain ⟨A, hA⟩ := Metric.tendsto_atTop.mp h1 (ε / 4) (by positivity)
    obtain ⟨B, hB⟩ := Metric.tendsto_atTop.mp (h2 K hk1) (ε / 4) (by positivity)
    refine ⟨max K (max A B), fun N hN => ?_⟩
    have hKN : K ≤ N := by omega
    have hN0 : 0 < N := by omega
    have hNR : (0 : ℝ) < N := by exact_mod_cast hN0
    have hKR : (0 : ℝ) < K := by exact_mod_cast (show 0 < K by omega)
    have hTR : (0 : ℝ) < T N := by exact_mod_cast Nat.succ_pos _
    have hsmall := hA N (by omega)
    have hmid := hB N (by omega)
    simp only [Real.dist_eq, sub_zero, abs_div, abs_of_nonneg hNR.le] at hsmall hmid ⊢
    rw [div_lt_iff₀ hNR] at hsmall hmid ⊢
    let c := fun i => if primeGap i ≤ T N then (1 : ℝ) else 0
    let W := ∑ i ∈ range N, w i
    have hb := (prefix_bound primeGap N (T N) K).trans (gap_budget N)
    change |W - S N - M K N - (c N - c 0)| * ((K * T N : ℕ) : ℝ) ≤ _ at hb
    rw [Nat.cast_mul] at hb
    have hceil : (N+1).nth Nat.Prime ≤ N * T N := by
      have h := Nat.lt_div_mul_add (a := (N+1).nth Nat.Prime) hN0
      dsimp [T]
      rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm N]
      omega
    have hp : ((N+1).nth Nat.Prime : ℝ) ≤ (N : ℝ) * (T N : ℝ) := by exact_mod_cast hceil
    have hb' : |W - S N - M K N - (c N - c 0)| * (K : ℝ) ≤ 2 * N := by
      apply (le_of_mul_le_mul_right ?_ hTR)
      nlinarith only [hb, hp]
    have herr : |W - S N - M K N - (c N - c 0)| < ε / 4 * N := by
      apply lt_of_mul_lt_mul_right (a := (K : ℝ)) _ hKR.le
      refine hb'.trans_lt ?_
      nlinarith only [mul_pos hNR (sub_pos.mpr hkε)]
    have hC : |c N - c 0| ≤ 1 := by dsimp [c]; split_ifs <;> norm_num
    have hnε : (1 : ℝ) < ε / 4 * N := by
      have hr : (K : ℝ) ≤ N := by exact_mod_cast hKN
      nlinarith [mul_nonneg (sub_nonneg.mpr hr) he.le]
    change |W| < _
    rw [abs_lt] at hsmall hmid herr ⊢
    rw [abs_le] at hC
    constructor <;> linarith
  have hhalf := (hsum.add (tendsto_const_nhds (x := (1 : ℝ)) (f := atTop))).div_const 2
  norm_num only [zero_add] at hhalf
  apply hhalf.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
  let D := (range N).filter (fun i => primeGap (i+1) ≤ primeGap i)
  have hcast : (({i | primeGap (i+1) ≤ primeGap i} ∩ Set.univ) ∩ Set.Iio N : Set ℕ) =
      (D : Set ℕ) := by ext i; simp [D, and_comm]
  have hW : (∑ i ∈ range N, w i) = 2 * (D.card : ℝ) - N := by
    calc
      _ = ∑ i ∈ range N, (2 * (if primeGap (i+1) ≤ primeGap i then (1 : ℝ) else 0) - 1) := by
        apply sum_congr rfl
        intro i _
        dsimp [w]
        split_ifs <;> norm_num
      _ = _ := by simp [sum_sub_distrib, ← mul_sum, ← sum_filter, D, mul_comm]
  change ((∑ i ∈ range N, w i) / N + 1) / 2 = _
  simp only [Set.partialDensity, hcast, Set.ncard_coe_finset, Set.univ_inter, Nat.ncard_Iio, hW]
  have hn : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  field_simp [hn] <;> ring

end OMA.R_Erdos218_erdos_218_variants_ge_R2
