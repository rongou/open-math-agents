import OMAReductions.R_Erdos142_erdos_142_variants_lower_R30_H1_R3
import Mathlib

/-! Averaging interval translates transfers extremal cardinality to logarithmic mass. -/

open Erdos142 Filter Real Finset
open scoped BigOperators

namespace WeightedTransfer

lemma no_positive_step {A : Set ℕ} {k : ℕ} (hk : 1 < k) (hfree : A.IsAPOfLengthFree k) :
    ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ A := by
  rintro ⟨a, d, hd, hmem⟩
  have hk' : (1 : ℕ∞) < (k : ℕ∞) := by exact_mod_cast hk
  have hinj : Function.Injective (fun i : ℕ => a + i * d) := fun i j hij =>
    Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel hij)
  obtain ⟨P, hP⟩ : ∃ P : Finset ℕ, P = (Finset.range k).image (fun i : ℕ => a + i * d) :=
    ⟨_, rfl⟩
  have hcard : P.card = k := by
    rw [hP, Finset.card_image_of_injective _ hinj, Finset.card_range]
  have hsub : (P : Set ℕ) ⊆ A := by
    intro x hx
    rw [hP] at hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
    exact hmem i (Finset.mem_range.mp hi)
  have hap : (P : Set ℕ).IsAPOfLength k := by
    refine ⟨a, d, ?_, ?_⟩
    · simpa using congrArg (fun n : ℕ => (n : ℕ∞)) hcard
    · ext x
      simp [hP]
  exact hk'.not_ge (hfree _ hsub hap)

/-- The supremum defining the extremal function is attained. -/
lemma extremizer {k : ℕ} (hk : 1 < k) (N : ℕ) :
    ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 N ∧ (S : Set ℕ).IsAPOfLengthFree k ∧
      S.card = r k N := by
  have hnon : ({Finset.card S | (S) (_ : S ⊆ Finset.Icc 1 N)
      (_ : (S : Set ℕ).IsAPOfLengthFree k)} : Set ℕ).Nonempty := by
    refine ⟨0, ∅, by simp, ?_, by simp⟩
    intro t ht hprogression
    have ht' : t = ∅ := Set.subset_empty_iff.mp (by simpa using ht)
    have hpos : 0 < (k : ℕ∞) := by exact_mod_cast (show 0 < k by omega)
    exact (Set.not_isAPOfLength_empty hpos (ht' ▸ hprogression)).elim
  have hbound : BddAbove ({Finset.card S | (S) (_ : S ⊆ Finset.Icc 1 N)
      (_ : (S : Set ℕ).IsAPOfLengthFree k)} : Set ℕ) := by
    refine ⟨N, ?_⟩
    rintro _ ⟨S, hs, _, rfl⟩
    exact (Finset.card_mono hs).trans_eq (Nat.card_Icc 1 N)
  obtain ⟨S, hS, hfree, hcard⟩ := Nat.sSup_mem hnon hbound
  exact ⟨S, hS, hfree, hcard⟩

private lemma averaging {k N : ℕ} (hk : 1 < k) (hN : 0 < N) (w : ℕ → ℝ) :
    ∃ A : Finset ℕ, A ⊆ Icc 1 N ∧ (A : Set ℕ).IsAPOfLengthFree k ∧
      (r k N : ℝ) * ∑ x ∈ Icc 1 N, w x ≤ 2 * N * ∑ x ∈ A, w x := by
  classical
  obtain ⟨S, hS, hf, hcard⟩ := extremizer hk N
  let I := Icc 1 N
  let T := range (2*N)
  let P := fun t x : ℕ => ∃ b ∈ S, x + t = N + b
  let A := fun t => I.filter (P t)
  have count (x : ℕ) (hx : x ∈ I) : (T.filter (fun t => P t x)).card = S.card := by
    have hx' := mem_Icc.mp hx
    have eqn : T.filter (fun t => P t x) = S.image (fun b => N+b-x) := by
      ext t
      simp only [mem_filter, mem_image, T, mem_range, P]
      constructor
      · rintro ⟨_, b, hb, he⟩
        exact ⟨b, hb, by omega⟩
      · rintro ⟨b, hb, rfl⟩
        have := mem_Icc.mp (hS hb)
        exact ⟨by omega, b, hb, by omega⟩
    rw [eqn, card_image_of_injective]
    intro a b he
    dsimp at he
    omega
  have total : ∑ t ∈ T, ∑ x ∈ A t, w x = (r k N : ℝ) * ∑ x ∈ I, w x := by
    simp only [A, sum_filter]
    rw [sum_comm, mul_sum]
    apply sum_congr rfl
    intro x hx
    rw [← sum_filter, sum_const, nsmul_eq_mul, count x hx, hcard]
  obtain ⟨t, ht, hmax⟩ := T.exists_max_image (fun t => ∑ x ∈ A t, w x)
    (show T.Nonempty from ⟨0, mem_range.mpr (by omega)⟩)
  refine ⟨A t, filter_subset _ _, ?_, ?_⟩
  · rintro U hU ⟨a, d, hc, he⟩
    have hm (i : ℕ) (hi : i < k) : P t (a + i * d) := by
      apply (mem_filter.mp (hU ?_)).2
      rw [he]
      exact ⟨i, by exact_mod_cast hi, by simp⟩
    obtain ⟨b, hb, eb⟩ := hm 0 (by omega)
    simp at eb
    by_cases hd : d = 0
    · subst d
      have eu : U = {a} := by
        rw [he]
        ext x
        simp only [smul_zero, add_zero, Set.mem_ofPred_eq, Set.mem_singleton_iff]
        constructor
        · rintro ⟨i, hi, rfl⟩
          rfl
        · rintro rfl
          exact ⟨0, by exact_mod_cast (show 0 < k by omega), rfl⟩
      simpa [eu] using hc.ge
    · apply False.elim
      apply no_positive_step hk hf
      refine ⟨b, d, Nat.pos_of_ne_zero hd, ?_⟩
      intro i hi
      obtain ⟨c, hcS, ec⟩ := hm i hi
      rwa [show b + i*d = c by omega]
  · calc
      _ = ∑ u ∈ T, ∑ x ∈ A u, w x := total.symm
      _ ≤ ∑ _u ∈ T, ∑ x ∈ A t, w x := sum_le_sum hmax
      _ = _ := by simp [T]

private lemma mass {s : ℝ} (hs : 0 < s) {N : ℕ} (hN : 1 ≤ N)
    (hl : 4 ≤ log (N : ℝ)) :
    log (N : ℝ) ^ (1+s) ≤ (4 * (2:ℝ)^s) *
      ∑ x ∈ Icc 1 N, log (x : ℝ)^s / x := by
  classical
  let L := log (N : ℝ)
  let M := ⌊√(N : ℝ)⌋₊
  have hn : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hr : 1 ≤ √(N : ℝ) := by simpa using Real.sqrt_le_sqrt hn
  have hmn : M ≤ N := Nat.floor_le_of_le (by nlinarith [Real.sq_sqrt (show 0 ≤ (N:ℝ) by positivity)])
  have hlow := harmonic_floor_le_one_add_log _ hr
  rw [log_sqrt (by positivity)] at hlow
  have hu := log_add_one_le_harmonic N
  have hlog : log (N : ℝ) ≤ log (↑(N+1) : ℝ) := by gcongr <;> norm_cast <;> omega
  let J := Ioc M N
  have split : Icc 1 M ∪ J = Icc 1 N := by
    ext x
    simp only [J, mem_union, mem_Icc, mem_Ioc]
    omega
  have dis : Disjoint (Icc 1 M) J := by
    apply disjoint_left.mpr
    intro x hx hy
    exact (mem_Ioc.mp hy).1.not_ge (mem_Icc.mp hx).2
  have tail : L / 4 ≤ ∑ x ∈ J, (x : ℝ)⁻¹ := by
    simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] at hlow hu
    rw [← split, sum_union dis] at hu
    dsimp [L, M] at *
    linarith
  have point (x : ℕ) (hx : x ∈ J) : L/2 ≤ log (x:ℝ) := by
    rw [show L/2 = log (√(N:ℝ)) from (log_sqrt (by positivity)).symm]
    apply log_le_log (by positivity)
    exact (Nat.lt_of_floor_lt (mem_Ioc.mp hx).1).le
  have lpos : 0 < L := by dsimp [L]; linarith
  have bound : (L/2)^s * (L/4) ≤ ∑ x ∈ Icc 1 N, log (x:ℝ)^s / x := by
    calc
      _ ≤ (L/2)^s * ∑ x ∈ J, (x:ℝ)⁻¹ := by gcongr
      _ ≤ ∑ x ∈ J, log (x:ℝ)^s / x := by
        rw [mul_sum]
        exact sum_le_sum fun x hx => by
          rw [div_eq_mul_inv (log (x:ℝ)^s)]
          exact mul_le_mul_of_nonneg_right
            (rpow_le_rpow (by positivity) (point x hx) hs.le) (by positivity)
      _ ≤ _ := by
        apply sum_le_sum_of_subset_of_nonneg
        · intro x hx
          have := mem_Ioc.mp hx
          exact mem_Icc.mpr ⟨by omega, this.2⟩
        · intro x hx _
          have hx1 : (1:ℝ) ≤ x := by exact_mod_cast (mem_Icc.mp hx).1
          exact div_nonneg (rpow_nonneg (log_nonneg hx1) _) (by positivity)
  change L ^ (1+s) ≤ _
  calc
    _ = (4 * (2:ℝ)^s) * ((L/2)^s * (L/4)) := by
      rw [rpow_add lpos, rpow_one, div_rpow lpos.le (by norm_num)]
      field_simp
    _ ≤ _ := by gcongr

end WeightedTransfer

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R30_H1_R3.H1 := by
  intro s hs k hk
  refine ⟨2 * (4 * (2:ℝ)^s), by positivity, ?_⟩
  have hl : Tendsto (fun N : ℕ => log (N : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hl.eventually_ge_atTop 4, eventually_ge_atTop 1] with N hlog hN
  obtain ⟨A, ha, hf, hav⟩ := WeightedTransfer.averaging (k := k) (by omega)
    (N := N) (by omega) (fun x => log (x:ℝ)^s / x)
  refine ⟨A, ha, hf, ?_⟩
  calc
    _ ≤ (r k N : ℝ) * ((4 * (2:ℝ)^s) * _) :=
      mul_le_mul_of_nonneg_left (WeightedTransfer.mass hs hN hlog) (by positivity)
    _ = (4 * (2:ℝ)^s) * ((r k N : ℝ) * _) := by ring
    _ ≤ (4 * (2:ℝ)^s) * (2 * N * ∑ x ∈ A, log (x:ℝ)^s / x) :=
      mul_le_mul_of_nonneg_left hav (by positivity)
    _ = _ := by ring
