import FormalConjectures.ErdosProblems.«125»

-- Credit: @aptimass

/-! Reduction of the zero density question to two estimates for the distribution of the
number of representations at powers of two. -/

namespace OMA.R_Erdos125_erdos_125_variants_zero_density_R2

open Nat Pointwise Filter Finset
open scoped Topology

/-- At each sufficiently large dyadic cutoff, a small set captures most representing pairs. -/
def H1 : Prop :=
  let r := fun n : ℕ => ((range (n + 1)).filter fun a =>
    (digits 3 a).toFinset ⊆ {0, 1} ∧ (digits 4 (n - a)).toFinset ⊆ {0, 1}).card
  ∀ q : ℕ, 0 < q → ∀ᶠ k : ℕ in atTop,
    let N := 2 ^ k
    ∃ E : Finset ℕ, q * E.card ≤ N ∧
      q * (∑ n ∈ range N \ E, r n) ≤ ∑ n ∈ range N, r n

/-- Occupied sites with fewer than the mean number of representations form a small set. -/
def H2 : Prop :=
  let r := fun n : ℕ => ((range (n + 1)).filter fun a =>
    (digits 3 a).toFinset ⊆ {0, 1} ∧ (digits 4 (n - a)).toFinset ⊆ {0, 1}).card
  ∀ q : ℕ, 0 < q → ∀ᶠ k : ℕ in atTop,
    let N := 2 ^ k
    let T := ∑ n ∈ range N, r n
    q * ((range N).filter fun n => 0 < r n ∧ N * r n < T).card ≤ N

lemma count_support (r : ℕ → ℕ) (N q : ℕ) (E : Finset ℕ)
    (hT : 0 < ∑ n ∈ range N, r n)
    (hE : q * E.card ≤ N)
    (hMass : q * (∑ n ∈ range N \ E, r n) ≤ ∑ n ∈ range N, r n)
    (hLight : q * ((range N).filter fun n => 0 < r n ∧
      N * r n < ∑ j ∈ range N, r j).card ≤ N) :
    q * ((range N).filter fun n => 0 < r n).card ≤ 3 * N := by
  classical
  let T := ∑ n ∈ range N, r n
  let L := (range N).filter fun n => 0 < r n ∧ N * r n < T
  let D := (range N \ E).filter fun n => T ≤ N * r n
  have hcost : D.card * T ≤ N * ∑ n ∈ range N \ E, r n := calc
    D.card * T = ∑ _n ∈ D, T := by simp
    _ ≤ ∑ n ∈ D, N * r n := sum_le_sum fun n hn => (mem_filter.mp hn).2
    _ = N * ∑ n ∈ D, r n := (mul_sum ..).symm
    _ ≤ _ := Nat.mul_le_mul_left _ (sum_le_sum_of_subset (filter_subset ..))
  have hD : q * D.card ≤ N := by
    apply Nat.le_of_mul_le_mul_right (c := T) _ hT
    calc
      q * D.card * T = q * (D.card * T) := Nat.mul_assoc _ _ _
      _ ≤ q * (N * ∑ n ∈ range N \ E, r n) := Nat.mul_le_mul_left _ hcost
      _ = N * (q * ∑ n ∈ range N \ E, r n) := by ring
      _ ≤ N * T := Nat.mul_le_mul_left _ hMass
  have hincl : ((range N).filter fun n => 0 < r n) ⊆ (E ∪ L) ∪ D := by
    intro n hn
    obtain ⟨hn, hr⟩ := mem_filter.mp hn
    by_cases he : n ∈ E
    · exact mem_union_left _ (mem_union_left _ he)
    by_cases hl : N * r n < T
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hn, hr, hl⟩))
    exact mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hn, he⟩, le_of_not_gt hl⟩)
  have hc := (card_le_card hincl).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_union_le E L) _))
  have h := Nat.mul_le_mul_left q hc
  simp only [Nat.mul_add] at h
  change q * L.card ≤ N at hLight
  omega

lemma density_from_dyadic (S : Set ℕ) (r : ℕ → ℕ)
    (hr : ∀ n, n ∈ S ↔ 0 < r n)
    (hcount : ∀ q : ℕ, 0 < q → ∀ᶠ k : ℕ in atTop,
      q * ((range (2 ^ k)).filter fun n => 0 < r n).card ≤ 3 * 2 ^ k) :
    S.HasDensity 0 := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨q, hq⟩ := exists_nat_gt (6 / ε)
  have hqpos : 0 < q := by exact_mod_cast lt_trans (by positivity : 0 < 6 / ε) hq
  obtain ⟨K, hK⟩ := eventually_atTop.mp (hcount q hqpos)
  filter_upwards [eventually_ge_atTop (2 ^ K : ℕ)] with n hn
  have hnpos : 0 < n := lt_of_lt_of_le (by positivity) hn
  let k := Nat.log 2 n + 1
  have hk : K ≤ k := (Nat.le_log_of_pow_le (by decide) hn).trans (Nat.le_succ _)
  have hnlt : n < 2 ^ k := Nat.lt_pow_succ_log_self (by decide) _
  have hpow : 2 ^ k ≤ 2 * n := by
    dsimp [k]
    rw [pow_succ, Nat.mul_comm]
    exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 hnpos.ne')
  have hsub : ((range n).filter fun j => 0 < r j) ⊆
      ((range (2 ^ k)).filter fun j => 0 < r j) :=
    filter_subset_filter _ (range_mono hnlt.le)
  have hnat := (Nat.mul_le_mul_left q (card_le_card hsub)).trans
    ((hK k hk).trans (Nat.mul_le_mul_left 3 hpow))
  have heq : S ∩ Set.Iio n = ((range n).filter fun j => 0 < r j : Set ℕ) := by
    ext j
    simp [hr, and_comm]
  have heq' : S.partialDensity Set.univ n =
      (((range n).filter fun j => 0 < r j).card : ℝ) / n := by
    simp only [Set.partialDensity, Set.inter_univ, Set.univ_inter, heq, Set.ncard_coe_finset,
      Nat.ncard_Iio]
  rw [Real.dist_eq, sub_zero, heq', abs_of_nonneg (by positivity)]
  apply (div_lt_iff₀ (by exact_mod_cast hnpos : (0 : ℝ) < n)).mpr
  have hb : (q : ℝ) * (((range n).filter fun j => 0 < r j).card : ℝ) ≤
      3 * (2 * (n : ℝ)) := by exact_mod_cast hnat
  have hεq := (div_lt_iff₀ hε).mp hq
  have hstrict := mul_lt_mul_of_pos_right hεq (by exact_mod_cast hnpos : (0 : ℝ) < n)
  exact lt_of_mul_lt_mul_left (a := (q : ℝ)) (by nlinarith only [hb, hstrict]) (by positivity)

theorem main : H1 → H2 → type_of% @Erdos125.erdos_125.variants.zero_density := by
  intro h1 h2
  let A := {a : ℕ | (digits 3 a).toFinset ⊆ {0, 1}}
  let B := {b : ℕ | (digits 4 b).toFinset ⊆ {0, 1}}
  let r := fun n : ℕ => ((range (n + 1)).filter fun a =>
    (digits 3 a).toFinset ⊆ {0, 1} ∧ (digits 4 (n - a)).toFinset ⊆ {0, 1}).card
  have hr (n : ℕ) : n ∈ A + B ↔ 0 < r n := by
    rw [Set.mem_add]
    change _ ↔ 0 < (filter _ _).card
    rw [card_pos]
    constructor
    · rintro ⟨a, ha, b, hb, rfl⟩
      exact ⟨a, mem_filter.mpr ⟨mem_range.mpr (by omega), ha, by simpa [B] using hb⟩⟩
    · rintro ⟨a, ha⟩
      obtain ⟨han, ha, hb⟩ := mem_filter.mp ha
      have := mem_range.mp han
      exact ⟨a, ha, n - a, hb, by omega⟩
  have hzero : 0 < r 0 := (hr 0).mp (Set.mem_add.mpr ⟨0, by simp [A], 0, by simp [B], rfl⟩)
  have hd := density_from_dyadic (A + B) r hr (by
    intro q hq
    filter_upwards [h1 q hq, h2 q hq] with k hmass hlight
    obtain ⟨E, hE, hm⟩ := hmass
    exact count_support r (2 ^ k) q E (sum_pos' (fun _ _ => Nat.zero_le _)
      ⟨0, mem_range.mpr (by positivity), hzero⟩) hE hm hlight)
  exact ⟨hd.limsup_eq, hd.liminf_eq⟩

end OMA.R_Erdos125_erdos_125_variants_zero_density_R2
