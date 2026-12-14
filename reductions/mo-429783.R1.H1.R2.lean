import OMAReductions.R_mo_429783_R1

/-!
Conditional route for the fiber second moment of `mo-429783.R1.H1`.

* `H1`: the Riemann hypothesis (Mathlib's `RiemannHypothesis`).
* `H2`: Cramér's conditional bound (Cramér 1920, Selberg 1943): under RH the sum of the squares
  of the first `N` prime gaps is `O(N (log N)^4)`. This is the statement
  `Erdos233.erdos_233.variants.upper_bound` of formal-conjectures with `primeGap n` unfolded to
  `p_(n+1) - p_n`.

`main`: the count-zero fiber is `{1}`, and the fiber of prime count `k + 1` lies in
`[p_k, p_(k+1))` (this fiber bound and the first estimate follow the open reduction
`mo-429783.R1.H1.R1` by @Aranduil), so the second moment up to `n` is at most
`1 + ∑_{i < π(n)} (p_(i+1) - p_i)^2 ≤ K + C n (log n)^4` with `π(n) ≤ n`. Dividing by `n √n`,
the bound tends to `0` because `(log n)^4 = o(√n)`.
-/

namespace OMA.R_mo_429783_R1_H1_R2

open Finset Filter Topology Asymptotics

/-- The Riemann hypothesis. -/
def H1 : Prop := RiemannHypothesis

/-- Cramér's conditional bound: under RH, `∑_{n < N} (p_(n+1) - p_n)^2 = O(N (log N)^4)`. -/
def H2 : Prop :=
  RiemannHypothesis →
    (fun N : ℕ => ∑ n ∈ Finset.range N,
      (((Nat.nth Nat.Prime (n + 1) - Nat.nth Nat.Prime n : ℕ) : ℝ)) ^ 2)
      =O[atTop] fun N : ℕ => (N : ℝ) * Real.log N ^ 4

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/91fa9d8f70e48d0473caba1c42ab930133b6fb4f/proofs/mo-429783.R1.H1.R1.H1.lean
-- (open PR #184278, by Aranduil; the moment estimate in `main` follows its reduction mo-429783.R1.H1.R1)
/-- The fiber of prime count `k + 1` lies in `[p_k, p_(k+1))`. -/
lemma fiber_card_le (n k : ℕ) :
    ((Icc 1 n).filter fun x => x.primeCounting = k + 1).card ≤
      Nat.nth Nat.Prime (k + 1) - Nat.nth Nat.Prime k := by
  have inside : (Icc 1 n).filter (fun x => x.primeCounting = k + 1) ⊆
      Ico (Nat.nth Nat.Prime k) (Nat.nth Nat.Prime (k + 1)) := by
    intro x hx
    have hc : Nat.count Nat.Prime (x + 1) = k + 1 := (mem_filter.mp hx).2
    have lower := (Nat.lt_nth_iff_count_lt Nat.infinite_setOfPred_prime).mp
      (show k < Nat.count Nat.Prime (x + 1) by omega)
    have upper := (Nat.count_le_iff_le_nth Nat.infinite_setOfPred_prime).mp hc.le
    exact mem_Ico.mpr ⟨Nat.lt_succ_iff.mp lower, upper⟩
  simpa only [Nat.card_Ico] using card_le_card inside

lemma primeCounting_le_self (n : ℕ) : n.primeCounting ≤ n := by
  change Nat.count Nat.Prime (n + 1) ≤ n
  rw [Nat.count_succ']
  simp only [Nat.not_prime_zero, if_false, add_zero]
  exact Nat.count_le _

/-- `(log n)^4 / √n → 0` along the naturals. -/
lemma tendsto_log_pow_div_sqrt :
    Tendsto (fun n : ℕ => Real.log n ^ 4 / Real.sqrt n) atTop (𝓝 0) := by
  have h := (isLittleO_log_rpow_rpow_atTop (4 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero
  have h' := h.comp tendsto_natCast_atTop_atTop
  refine h'.congr fun n => ?_
  simp only [Function.comp_apply, Real.sqrt_eq_rpow]
  congr 1
  exact_mod_cast Real.rpow_natCast (Real.log n) 4

theorem main : H1 → H2 → OMA.R_mo_429783_R1.H1 := by
  classical
  intro hRH cramer
  obtain ⟨C, hC⟩ := (cramer hRH).bound
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hC
  let gap (i : ℕ) := Nat.nth Nat.Prime (i + 1) - Nat.nth Nat.Prime i
  let F (N : ℕ) : ℝ := ∑ i ∈ range N, (gap i : ℝ) ^ 2
  let K : ℝ := F N₀
  let size (n k : ℕ) := (((Icc 1 n).filter fun x => x.primeCounting = k).card : ℝ)
  let moment (n : ℕ) := ∑ k ∈ (Icc 1 n).image Nat.primeCounting, size n k ^ 2
  have F_mono {a b : ℕ} (h : a ≤ b) : F a ≤ F b :=
    sum_le_sum_of_subset_of_nonneg (range_mono h) fun _ _ _ => sq_nonneg _
  have F_bound (N : ℕ) : F N ≤ K + |C| * ((N : ℝ) * Real.log N ^ 4) := by
    have hg : 0 ≤ (N : ℝ) * Real.log N ^ 4 := by positivity
    have hK : 0 ≤ K := sum_nonneg fun _ _ => sq_nonneg _
    rcases lt_or_ge N N₀ with h | h
    · have := F_mono h.le
      nlinarith [abs_nonneg C]
    · have hb := hN₀ N h
      have hF : 0 ≤ F N := sum_nonneg fun _ _ => sq_nonneg _
      rw [Real.norm_of_nonneg hF, Real.norm_of_nonneg hg] at hb
      nlinarith [le_abs_self C]
  have bound (n : ℕ) : moment n ≤ 1 + F n.primeCounting := by
    have sub : (Icc 1 n).image Nat.primeCounting ⊆ range (n.primeCounting + 1) := by
      intro k hk
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hk
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.monotone_primeCounting (mem_Icc.mp hx).2))
    have zerof : (Icc 1 n).filter (fun x => x.primeCounting = 0) ⊆ {1} := by
      intro x hx
      obtain ⟨hxI, hx0⟩ := mem_filter.mp hx
      simp only [mem_singleton]
      exact le_antisymm (Nat.primeCounting_eq_zero_iff.mp hx0) (mem_Icc.mp hxI).1
    have hz : size n 0 ≤ 1 := by
      have h := Finset.card_le_card zerof
      simp only [card_singleton] at h
      dsimp only [size]
      exact_mod_cast h
    calc
      moment n ≤ ∑ k ∈ range (n.primeCounting + 1), size n k ^ 2 :=
        sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => sq_nonneg _
      _ = (∑ i ∈ range n.primeCounting, size n (i + 1) ^ 2) + size n 0 ^ 2 := sum_range_succ' _ _
      _ ≤ (∑ i ∈ range n.primeCounting, (gap i : ℝ) ^ 2) + 1 := by
        apply add_le_add
        · apply sum_le_sum
          intro i _
          have hi : size n (i + 1) ≤ (gap i : ℝ) := by
            dsimp only [size]
            exact_mod_cast fiber_card_le n i
          exact pow_le_pow_left₀ (Nat.cast_nonneg _) hi 2
        · have hz' : 0 ≤ size n 0 := Nat.cast_nonneg _
          nlinarith
      _ = _ := add_comm _ _
  have log_mono (n : ℕ) :
      ((n.primeCounting : ℕ) : ℝ) * Real.log (n.primeCounting : ℕ) ^ 4 ≤
        (n : ℝ) * Real.log n ^ 4 := by
    have hle : n.primeCounting ≤ n := primeCounting_le_self n
    rcases Nat.eq_zero_or_pos n.primeCounting with h0 | hpos
    · rw [h0]; simp only [Nat.cast_zero, zero_mul]; positivity
    · have hp : (0 : ℝ) < (n.primeCounting : ℕ) := by exact_mod_cast hpos
      have hle' : ((n.primeCounting : ℕ) : ℝ) ≤ n := by exact_mod_cast hle
      have hl0 : 0 ≤ Real.log (n.primeCounting : ℕ) :=
        Real.log_nonneg (by exact_mod_cast hpos)
      have hl : Real.log (n.primeCounting : ℕ) ≤ Real.log n := Real.log_le_log hp hle'
      have h4 : Real.log (n.primeCounting : ℕ) ^ 4 ≤ Real.log n ^ 4 :=
        pow_le_pow_left₀ hl0 hl 4
      exact mul_le_mul hle' h4 (by positivity) (by positivity)
  have hinv : Tendsto (fun n : ℕ => (1 + K) * (1 / (n : ℝ))) atTop (𝓝 0) := by
    simpa using (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (1 + K)
  have hlog : Tendsto (fun n : ℕ => |C| * (Real.log n ^ 4 / Real.sqrt n)) atTop (𝓝 0) := by
    simpa using tendsto_log_pow_div_sqrt.const_mul |C|
  have both := hinv.add hlog
  rw [add_zero] at both
  change Tendsto (fun n : ℕ => moment n / ((n : ℝ) * Real.sqrt n)) atTop (𝓝 0)
  apply squeeze_zero' _ _ both
  · exact Eventually.of_forall fun n => div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
  · filter_upwards [eventually_ge_atTop 1] with n hn1
    have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hs : 1 ≤ Real.sqrt n := (Real.one_le_sqrt).mpr (by exact_mod_cast hn1)
    have hspos : 0 < Real.sqrt n := by linarith
    have divide : 0 < (n : ℝ) * Real.sqrt n := mul_pos hn' hspos
    have hK : 0 ≤ K := sum_nonneg fun _ _ => sq_nonneg _
    have hnum : moment n ≤ (1 + K) + |C| * ((n : ℝ) * Real.log n ^ 4) := by
      have h1 := bound n
      have h2 := F_bound n.primeCounting
      have hm := mul_le_mul_of_nonneg_left (log_mono n) (abs_nonneg C)
      linarith
    calc
      moment n / ((n : ℝ) * Real.sqrt n)
          ≤ ((1 + K) + |C| * ((n : ℝ) * Real.log n ^ 4)) / ((n : ℝ) * Real.sqrt n) :=
        div_le_div_of_nonneg_right hnum divide.le
      _ = (1 + K) / ((n : ℝ) * Real.sqrt n) + |C| * (Real.log n ^ 4 / Real.sqrt n) := by
        field_simp
      _ ≤ (1 + K) * (1 / (n : ℝ)) + |C| * (Real.log n ^ 4 / Real.sqrt n) := by
        gcongr
        rw [div_eq_mul_one_div]
        gcongr
        exact le_mul_of_one_le_right hn'.le hs

end OMA.R_mo_429783_R1_H1_R2
