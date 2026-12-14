import OMAReductions.R_oeis_a181487_R1

/-! Count the multiples of each divisor in `[1,x]` and use the telescoping
bound for the tail of the reciprocal squares. Both exceptional sets are
then bounded by their respective sums of nonnegative weights. -/

namespace OMA.AbundancyTails

open Finset Filter

private noncomputable def divisorTail (y n : ℕ) : ℝ :=
  ∑ d ∈ n.divisors.filter (y < ·), 1 / (d : ℝ)

private theorem divisorTail_nonneg (y n : ℕ) : 0 ≤ divisorTail y n :=
  Finset.sum_nonneg (fun _ _ => by positivity)

private theorem card_multiples (x d : ℕ) :
    ((Ioc 0 x).filter (d ∣ ·)).card = x / d := by
  rw [← Nat.card_multiples' x d]
  congr 1
  ext n
  simp only [mem_filter, mem_Ioc, mem_range]
  omega

private theorem sum_divisorTail (y x : ℕ) :
    ∑ n ∈ Ioc 0 x, divisorTail y n ≤
      (x : ℝ) * ∑ d ∈ Ioc y x, (1 : ℝ) / (d : ℝ)^2 := by
  classical
  have hdiv (n : ℕ) (hn : n ∈ Ioc 0 x) :
      n.divisors.filter (y < ·) = (Ioc y x).filter (· ∣ n) := by
    have ⟨hn0, hnx⟩ := mem_Ioc.mp hn
    ext d
    simp only [mem_filter, Nat.mem_divisors, mem_Ioc]
    constructor
    · rintro ⟨⟨hdn, _⟩, hdy⟩
      exact ⟨⟨hdy, (Nat.le_of_dvd hn0 hdn).trans hnx⟩, hdn⟩
    · rintro ⟨⟨hdy, _⟩, hdn⟩
      exact ⟨⟨hdn, hn0.ne'⟩, hdy⟩
  have hrow (d : ℕ) :
      (∑ n ∈ Ioc 0 x, if d ∣ n then (1 : ℝ) / (d : ℝ) else 0) ≤
        (x : ℝ) * ((1 : ℝ) / (d : ℝ)^2) := by
    rw [← Finset.sum_filter]
    simp only [Finset.sum_const, nsmul_eq_mul, card_multiples]
    calc
      ((x / d : ℕ) : ℝ) * (1 / (d : ℝ)) ≤ (x / (d : ℝ)) * (1 / (d : ℝ)) :=
        mul_le_mul_of_nonneg_right Nat.cast_div_le (by positivity)
      _ = _ := by ring
  calc
    (∑ n ∈ Ioc 0 x, divisorTail y n) =
        ∑ n ∈ Ioc 0 x, ∑ d ∈ Ioc y x, if d ∣ n then (1 : ℝ) / (d : ℝ) else 0 := by
      refine Finset.sum_congr rfl fun n hn => ?_
      rw [divisorTail, hdiv n hn, Finset.sum_filter]
    _ = ∑ d ∈ Ioc y x, ∑ n ∈ Ioc 0 x, if d ∣ n then (1 : ℝ) / (d : ℝ) else 0 :=
      Finset.sum_comm
    _ ≤ ∑ d ∈ Ioc y x, (x : ℝ) * ((1 : ℝ) / (d : ℝ)^2) :=
      Finset.sum_le_sum (fun d _ => hrow d)
    _ = _ := (Finset.mul_sum ..).symm

private theorem reciprocalSquares_sub {y : ℕ} (hy : 0 < y) (x : ℕ) (hx : y ≤ x) :
    ∑ d ∈ Ioc y x, (1 : ℝ) / (d : ℝ)^2 ≤ 1 / (y : ℝ) - 1 / (x : ℝ) := by
  induction x, hx using Nat.le_induction with
  | base => simp
  | succ x hx ih =>
    have I : Ioc y (x + 1) = insert (x + 1) (Ioc y x) := by
      ext d
      simp only [mem_insert, mem_Ioc]
      omega
    have hh : (1 : ℝ) / ((x : ℝ) + 1)^2 ≤ 1 / (x : ℝ) - 1 / ((x : ℝ) + 1) := by
      have hxp : (0 : ℝ) < x := Nat.cast_pos.mpr (hy.trans_le hx)
      field_simp
      nlinarith
    rw [I, sum_insert (by simp), Nat.cast_add, Nat.cast_one]
    linarith

private theorem reciprocalSquares_tail {y : ℕ} (hy : 0 < y) (x : ℕ) :
    ∑ d ∈ Ioc y x, (1 : ℝ) / (d : ℝ)^2 ≤ 1 / (y : ℝ) := by
  by_cases h : y ≤ x
  · have hh := reciprocalSquares_sub hy x h
    linarith [show 0 ≤ (1 : ℝ) / (x : ℝ) by positivity]
  · have he : Ioc y x = ∅ := by
      ext d
      simp only [mem_Ioc, notMem_empty, iff_false]
      omega
    rw [he, sum_empty]
    positivity

private theorem reciprocalSquares_all (x : ℕ) :
    ∑ d ∈ Ioc 0 x, (1 : ℝ) / (d : ℝ)^2 ≤ 2 := by
  by_cases hx : x = 0
  · simp [hx]
  have I : Ioc 0 x = insert 1 (Ioc 1 x) := by
    ext d
    simp only [mem_insert, mem_Ioc]
    omega
  rw [I, sum_insert (by simp)]
  have h := reciprocalSquares_tail (y := 1) (by decide) x
  norm_num at h ⊢
  linarith

private theorem abundancy_eq_tail (n : ℕ) (hn : 0 < n) :
    (∑ d ∈ n.divisors, (d : ℝ)) / (n : ℝ) = divisorTail 0 n := by
  have hf : n.divisors.filter (0 < ·) = n.divisors :=
    Finset.filter_true_of_mem (fun _ hd => Nat.pos_of_mem_divisors hd)
  rw [divisorTail, hf, Finset.sum_div]
  rw [← Nat.sum_div_divisors n (fun d => (d : ℝ) / (n : ℝ))]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have hd' : (d : ℝ) ≠ 0 := by
    have := Nat.pos_of_mem_divisors hd
    positivity
  rw [Nat.cast_div (Nat.dvd_of_mem_divisors hd) hd']
  field_simp

private theorem rough_le_tail (y n : ℕ) :
    ∑ v ∈ n.divisors.filter (fun v => 1 < v ∧ ∀ p ∈ v.primeFactors, y < p),
      (1 : ℝ) / (v : ℝ) ≤ divisorTail y n := by
  classical
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro v hv
    obtain ⟨hv, hv1, hrough⟩ := Finset.mem_filter.mp hv
    obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd (by omega : v ≠ 1)
    have hmem : p ∈ v.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hd, by omega⟩
    exact Finset.mem_filter.mpr ⟨hv, (hrough p hmem).trans_le (Nat.le_of_dvd (by omega) hd)⟩
  · intro _ _ _
    positivity

private theorem density_bound : OMA.R_oeis_a181487_R1.H1 := by
  classical
  intro ε hε
  let B : ℝ := 4 / ε
  have hB : 0 < B := by dsimp [B]; positivity
  refine ⟨B, hB, ?_⟩
  intro δ hδ
  obtain ⟨y, hy⟩ := exists_nat_gt (2 / (δ * ε))
  have hypos : 0 < y := Nat.cast_pos.mp ((by positivity : 0 < 2 / (δ * ε)).trans hy)
  have hyR : (0 : ℝ) < y := Nat.cast_pos.mpr hypos
  refine ⟨y, hypos, Filter.Eventually.of_forall ?_⟩
  intro x
  let bad (n : ℕ) : Prop :=
    B * (n : ℝ) < (∑ d ∈ n.divisors, (d : ℝ)) ∨
      δ ≤ ∑ v ∈ n.divisors.filter (fun v => 1 < v ∧ ∀ p ∈ v.primeFactors, y < p), 1 / (v : ℝ)
  let s := Ioc (0 : ℕ) x
  have hset : {n : ℕ | 1 ≤ n ∧ n ≤ x ∧ bad n} = (s.filter bad : Set ℕ) := by
    ext n
    change (1 ≤ n ∧ n ≤ x ∧ bad n) ↔ n ∈ (Ioc 0 x).filter bad
    rw [Finset.mem_filter, Finset.mem_Ioc]
    exact ⟨fun ⟨hn, hx, hb⟩ => ⟨⟨by omega, hx⟩, hb⟩,
      fun ⟨⟨hn, hx⟩, hb⟩ => ⟨by omega, hx, hb⟩⟩
  have hind (n : ℕ) (hn : n ∈ s) :
      (if bad n then (1 : ℝ) else 0) ≤ divisorTail 0 n / B + divisorTail y n / δ := by
    have h0 : 0 ≤ divisorTail 0 n / B := by positivity [divisorTail_nonneg 0 n]
    have hy0 : 0 ≤ divisorTail y n / δ := by positivity [divisorTail_nonneg y n]
    split
    · rename_i hb
      rcases hb with hab | hrough
      · have hn' := (mem_Ioc.mp hn).1
        have hLt : B ≤ divisorTail 0 n := by
          rw [← abundancy_eq_tail n hn', le_div_iff₀ (Nat.cast_pos.mpr hn')]
          exact hab.le
        have hh : 1 ≤ divisorTail 0 n / B := (le_div_iff₀ hB).mpr (by simpa using hLt)
        linarith
      · have hh : 1 ≤ divisorTail y n / δ :=
          (le_div_iff₀ hδ).mpr (by simpa using hrough.trans (rough_le_tail y n))
        linarith
    · linarith
  have hcap0 : ∑ n ∈ s, divisorTail 0 n ≤ (x : ℝ) * 2 :=
    (sum_divisorTail 0 x).trans (mul_le_mul_of_nonneg_left (reciprocalSquares_all x) (by positivity))
  have hcapy : ∑ n ∈ s, divisorTail y n ≤ (x : ℝ) * (1 / (y : ℝ)) :=
    (sum_divisorTail y x).trans (mul_le_mul_of_nonneg_left (reciprocalSquares_tail hypos x) (by positivity))
  have hsum0 := div_le_div_of_nonneg_right hcap0 hB.le
  have hsumy := div_le_div_of_nonneg_right hcapy hδ.le
  have hconst0 : 2 / B = ε / 2 := by dsimp [B]; field_simp; norm_num
  have hconsty : 1 / (y : ℝ) / δ ≤ ε / 2 := by
    have hh := (div_lt_iff₀ (mul_pos hδ hε)).mp hy
    apply (div_le_iff₀ hδ).mpr
    apply (div_le_iff₀ hyR).mpr
    nlinarith
  change (Set.ncard {n : ℕ | 1 ≤ n ∧ n ≤ x ∧ bad n} : ℝ) ≤ ε * (x : ℝ)
  rw [hset, Set.ncard_coe_finset]
  calc
    (((s.filter bad).card : ℝ)) = ∑ n ∈ s, if bad n then (1 : ℝ) else 0 := by
      rw [← Finset.sum_filter]
      simp
    _ ≤ ∑ n ∈ s, (divisorTail 0 n / B + divisorTail y n / δ) := Finset.sum_le_sum hind
    _ ≤ (x : ℝ) * 2 / B + (x : ℝ) * (1 / (y : ℝ)) / δ := by
      rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_div]
      exact add_le_add hsum0 hsumy
    _ = (x : ℝ) * (2 / B + (1 / (y : ℝ)) / δ) := by ring
    _ ≤ ε * (x : ℝ) := by
      rw [hconst0, mul_comm ε]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

end OMA.AbundancyTails

theorem OMA.solution : OMA.R_oeis_a181487_R1.H1 := OMA.AbundancyTails.density_bound
