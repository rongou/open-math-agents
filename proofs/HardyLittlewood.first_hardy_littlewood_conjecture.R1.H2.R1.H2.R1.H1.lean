import OMAReductions.R_HardyLittlewood_first_hardy_littlewood_conjecture_R1_H2_R1_H2_R1

-- Step HardyLittlewood.first_hardy_littlewood_conjecture.R1.H2.R1.H2.R1.H1
-- Credit: @Oceanswave

/-!
# Proof of `HardyLittlewood.first_hardy_littlewood_conjecture.R1.H2.R1.H2.R1.H1`

Proves absolute convergence and strict positivity of the Hardy–Littlewood singular series for
every strictly-increasing admissible tuple `m : Fin k.succ → ℕ`:
1. **Large-prime residue count**: for any prime `q > m (Fin.last k)`, `i ↦ (m i : ZMod q)` is
   injective, so `Nat.numResidues q m = k + 1` via `Set.ncard_range_of_injective`.
2. **Bernoulli & quadratic power bounds**: for `0 ≤ x ≤ 1` and all `r : ℕ`,
   `1 - r * x ≤ (1 - x) ^ r ≤ 1 - r * x + r ^ 2 * x ^ 2`.
3. **Logarithmic comparison**: for `q ≥ max (m (Fin.last k) + 1) (4 * (k + 1) ^ 2 + 1)`, each
   Euler factor `f q = (1 - (k + 1) / q) / (1 - 1 / q) ^ (k + 1)` lies in `[1 / 2, 1]` with
   `0 ≤ -Real.log (f q) ≤ 4 * (k + 1) ^ 2 / q ^ 2`.
4. **Summability & exponentiation**: comparison with `Real.summable_one_div_nat_pow` (`p = 2`)
   yields `Summable (fun q => Real.log (f q))`; composing `HasSum` with `Real.exp` and using
   `Real.exp_sum` gives `Tendsto (fun s => 2 ^ k * ∏ q ∈ s, f q) atTop (𝓝 (2 ^ k * Real.exp L))`
   with `0 < 2 ^ k * Real.exp L`.
-/

namespace OMA.HardyLittlewoodSingularSeriesH1

open HardyLittlewood Filter Real
open scoped Topology

private lemma bernoulli_sub_lower {x : ℝ} (_hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ∀ r : ℕ, 1 - (r : ℝ) * x ≤ (1 - x) ^ r := by
  intro r
  induction r with
  | zero => simp
  | succ r ih =>
    have h1x : 0 ≤ 1 - x := by linarith
    have hmul : (1 - x) * (1 - (r : ℝ) * x) ≤ (1 - x) * (1 - x) ^ r :=
      mul_le_mul_of_nonneg_left ih h1x
    have hsq : 0 ≤ (r : ℝ) * x ^ 2 := by positivity
    rw [pow_succ']
    push_cast
    nlinarith

private lemma sub_pow_quad_upper {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ∀ r : ℕ, (1 - x) ^ r ≤ 1 - (r : ℝ) * x + (r : ℝ) ^ 2 * x ^ 2 := by
  intro r
  induction r with
  | zero => simp
  | succ r ih =>
    have h1x : 0 ≤ 1 - x := by linarith
    have hmul : (1 - x) * (1 - x) ^ r ≤ (1 - x) * (1 - (r : ℝ) * x + (r : ℝ) ^ 2 * x ^ 2) :=
      mul_le_mul_of_nonneg_left ih h1x
    have hr_nonneg : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
    have hrx3 : 0 ≤ (r : ℝ) ^ 2 * x ^ 3 := by positivity
    have hx2 : 0 ≤ x ^ 2 := sq_nonneg x
    have hdiff : (1 - x) * (1 - (r : ℝ) * x + (r : ℝ) ^ 2 * x ^ 2) ≤
        1 - ((r : ℝ) + 1) * x + ((r : ℝ) + 1) ^ 2 * x ^ 2 := by
      have hid : (1 - ((r : ℝ) + 1) * x + ((r : ℝ) + 1) ^ 2 * x ^ 2) -
          (1 - x) * (1 - (r : ℝ) * x + (r : ℝ) ^ 2 * x ^ 2) =
          ((r : ℝ) + 1) * x ^ 2 + (r : ℝ) ^ 2 * x ^ 3 := by ring
      nlinarith
    rw [pow_succ']
    push_cast
    linarith

private lemma neg_log_le_two_mul_one_sub {u : ℝ} (hu1 : (1 : ℝ) / 2 ≤ u) (hu2 : u ≤ 1) :
    0 ≤ -Real.log u ∧ -Real.log u ≤ 2 * (1 - u) := by
  have hupos : 0 < u := by linarith
  constructor
  · have hle : Real.log u ≤ 0 := Real.log_nonpos (le_of_lt hupos) hu2
    linarith
  · have h1 : -Real.log u = Real.log (1 / u) := by rw [one_div, Real.log_inv]
    have h2 : Real.log (1 / u) ≤ 1 / u - 1 :=
      Real.log_le_sub_one_of_pos (div_pos one_pos hupos)
    have h3 : 1 / u - 1 ≤ 2 * (1 - u) := by
      have hne : u ≠ 0 := ne_of_gt hupos
      have heq : 1 / u - 1 = (1 - u) / u := by field_simp [hne]
      rw [heq, div_le_iff₀ hupos]
      nlinarith
    linarith

private lemma numResidues_eq_of_gt_last {k q : ℕ} {m : Fin k.succ → ℕ}
    (hmono : StrictMono m) (hq : m (Fin.last k) < q) :
    Nat.numResidues q m = k.succ := by
  have hinj : Function.Injective (fun i : Fin k.succ => (m i : ZMod q)) := by
    intro i j hij
    have hmi : m i < q := lt_of_le_of_lt (hmono.monotone (Fin.le_last i)) hq
    have hmj : m j < q := lt_of_le_of_lt (hmono.monotone (Fin.le_last j)) hq
    have hqpos : 0 < q := by omega
    have _ : NeZero q := ⟨by omega⟩
    have hval := congrArg ZMod.val hij
    rw [ZMod.val_natCast_of_lt hmi, ZMod.val_natCast_of_lt hmj] at hval
    exact hmono.injective hval
  unfold Nat.numResidues
  rw [Set.ncard_range_of_injective hinj, Nat.card_fin]

end OMA.HardyLittlewoodSingularSeriesH1

open HardyLittlewood Filter Real OMA.HardyLittlewoodSingularSeriesH1 in
open scoped Topology in
theorem OMA.solution :
    OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R1_H2_R1_H2_R1.H1 := by
  intro k m _ hmono hres
  let P := {q : ℕ // q.Prime ∧ 3 ≤ q}
  let f : P → ℝ := fun q =>
    (1 - (Nat.numResidues q.1 m : ℝ) / (q.1 : ℝ)) / (1 - 1 / (q.1 : ℝ)) ^ k.succ
  have hf_pos : ∀ q : P, 0 < f q := by
    intro q
    have hq_pos : (0 : ℝ) < (q.1 : ℝ) := by exact_mod_cast (by omega : 0 < q.1)
    have hq_gt1 : (1 : ℝ) < (q.1 : ℝ) := by exact_mod_cast (by omega : 1 < q.1)
    have hnum_lt : (Nat.numResidues q.1 m : ℝ) < (q.1 : ℝ) := Nat.cast_lt.mpr (hres q)
    have hnum_pos : 0 < 1 - (Nat.numResidues q.1 m : ℝ) / (q.1 : ℝ) := by
      have : (Nat.numResidues q.1 m : ℝ) / (q.1 : ℝ) < 1 := (div_lt_one hq_pos).mpr hnum_lt
      linarith
    have hden_pos : 0 < 1 - 1 / (q.1 : ℝ) := by
      have : 1 / (q.1 : ℝ) < 1 := (div_lt_one hq_pos).mpr hq_gt1
      linarith
    exact div_pos hnum_pos (pow_pos hden_pos k.succ)
  let Q₀ : ℕ := max (m (Fin.last k) + 1) (4 * (k + 1) ^ 2 + 1)
  have hlog_bound : ∀ q : P, Q₀ ≤ q.1 →
      ‖Real.log (f q)‖ ≤ 4 * ((k + 1 : ℕ) : ℝ) ^ 2 * (1 / (q.1 : ℝ) ^ 2) := by
    intro q hqQ
    have hq_last : m (Fin.last k) < q.1 := by
      have : m (Fin.last k) + 1 ≤ Q₀ := le_max_left _ _
      omega
    have hq_big : 4 * (k + 1) ^ 2 < q.1 := by
      have : 4 * (k + 1) ^ 2 + 1 ≤ Q₀ := le_max_right _ _
      omega
    have hnr : Nat.numResidues q.1 m = k.succ := numResidues_eq_of_gt_last hmono hq_last
    have hq_pos : (0 : ℝ) < (q.1 : ℝ) := by exact_mod_cast (by omega : 0 < q.1)
    have hx0 : (0 : ℝ) ≤ 1 / (q.1 : ℝ) := by positivity
    have hx1 : (1 : ℝ) / (q.1 : ℝ) ≤ 1 := by
      rw [div_le_one hq_pos]
      exact_mod_cast (by omega : 1 ≤ q.1)
    have hbern : 1 - ((k + 1 : ℕ) : ℝ) / (q.1 : ℝ) ≤ (1 - 1 / (q.1 : ℝ)) ^ k.succ := by
      have h := bernoulli_sub_lower hx0 hx1 k.succ
      simpa only [mul_one_div] using h
    have hquad : (1 - 1 / (q.1 : ℝ)) ^ k.succ ≤
        1 - ((k + 1 : ℕ) : ℝ) / (q.1 : ℝ) + ((k + 1 : ℕ) : ℝ) ^ 2 / (q.1 : ℝ) ^ 2 := by
      have h := sub_pow_quad_upper hx0 hx1 k.succ
      simpa only [mul_one_div, div_pow, one_pow] using h
    have hkq : 2 * ((k + 1 : ℕ) : ℝ) ≤ (q.1 : ℝ) := by
      have hnat : 2 * (k + 1) ≤ q.1 := by
        have h1 : k + 1 ≤ (k + 1) ^ 2 := by rw [sq]; exact Nat.le_mul_self (k + 1)
        omega
      exact_mod_cast hnat
    have hnum_half : (1 : ℝ) / 2 ≤ 1 - ((k + 1 : ℕ) : ℝ) / (q.1 : ℝ) := by
      have : ((k + 1 : ℕ) : ℝ) / (q.1 : ℝ) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ hq_pos (by norm_num : (0 : ℝ) < 2)]
        linarith
      linarith
    have hden_half : (1 : ℝ) / 2 ≤ (1 - 1 / (q.1 : ℝ)) ^ k.succ := hnum_half.trans hbern
    have hden_pos : 0 < (1 - 1 / (q.1 : ℝ)) ^ k.succ := by linarith
    have hf_eq : f q = (1 - ((k + 1 : ℕ) : ℝ) / (q.1 : ℝ)) / (1 - 1 / (q.1 : ℝ)) ^ k.succ := by
      dsimp only [f]
      rw [hnr]
    have hf_le1 : f q ≤ 1 := by
      rw [hf_eq, div_le_one hden_pos]
      exact hbern
    have h1sub : 1 - f q ≤ 2 * ((k + 1 : ℕ) : ℝ) ^ 2 * (1 / (q.1 : ℝ) ^ 2) := by
      have hne : (1 - 1 / (q.1 : ℝ)) ^ k.succ ≠ 0 := ne_of_gt hden_pos
      have heq : 1 - f q =
          ((1 - 1 / (q.1 : ℝ)) ^ k.succ - (1 - ((k + 1 : ℕ) : ℝ) / (q.1 : ℝ))) /
            (1 - 1 / (q.1 : ℝ)) ^ k.succ := by
        rw [hf_eq, one_sub_div hne]
      rw [heq, div_le_iff₀ hden_pos]
      have htop : (1 - 1 / (q.1 : ℝ)) ^ k.succ - (1 - ((k + 1 : ℕ) : ℝ) / (q.1 : ℝ)) ≤
          ((k + 1 : ℕ) : ℝ) ^ 2 / (q.1 : ℝ) ^ 2 := by linarith
      have hmul : ((k + 1 : ℕ) : ℝ) ^ 2 / (q.1 : ℝ) ^ 2 ≤
          2 * ((k + 1 : ℕ) : ℝ) ^ 2 * (1 / (q.1 : ℝ) ^ 2) * (1 - 1 / (q.1 : ℝ)) ^ k.succ := by
        have hpos_rhs : 0 ≤ ((k + 1 : ℕ) : ℝ) ^ 2 / (q.1 : ℝ) ^ 2 := by positivity
        have h1 : 1 ≤ 2 * (1 - 1 / (q.1 : ℝ)) ^ k.succ := by linarith
        calc ((k + 1 : ℕ) : ℝ) ^ 2 / (q.1 : ℝ) ^ 2
            = ((k + 1 : ℕ) : ℝ) ^ 2 / (q.1 : ℝ) ^ 2 * 1 := (mul_one _).symm
          _ ≤ ((k + 1 : ℕ) : ℝ) ^ 2 / (q.1 : ℝ) ^ 2 * (2 * (1 - 1 / (q.1 : ℝ)) ^ k.succ) :=
              mul_le_mul_of_nonneg_left h1 hpos_rhs
          _ = 2 * ((k + 1 : ℕ) : ℝ) ^ 2 * (1 / (q.1 : ℝ) ^ 2) * (1 - 1 / (q.1 : ℝ)) ^ k.succ := by
              ring
      linarith
    have hf_half : (1 : ℝ) / 2 ≤ f q := by
      have hq2_big : 4 * ((k + 1 : ℕ) : ℝ) ^ 2 ≤ (q.1 : ℝ) ^ 2 := by
        have hnat : 4 * (k + 1) ^ 2 ≤ q.1 ^ 2 := by
          have : q.1 ≤ q.1 ^ 2 := by rw [sq]; exact Nat.le_mul_self q.1
          omega
        exact_mod_cast hnat
      have hsmall : 2 * ((k + 1 : ℕ) : ℝ) ^ 2 * (1 / (q.1 : ℝ) ^ 2) ≤ 1 / 2 := by
        have hq2_pos : (0 : ℝ) < (q.1 : ℝ) ^ 2 := pow_pos hq_pos 2
        have hrew : 2 * ((k + 1 : ℕ) : ℝ) ^ 2 * (1 / (q.1 : ℝ) ^ 2) =
            (2 * ((k + 1 : ℕ) : ℝ) ^ 2) / (q.1 : ℝ) ^ 2 := by ring
        rw [hrew, div_le_div_iff₀ hq2_pos (by norm_num : (0 : ℝ) < 2)]
        linarith
      linarith
    obtain ⟨hneg0, hneg_le⟩ := neg_log_le_two_mul_one_sub hf_half hf_le1
    rw [Real.norm_eq_abs, abs_of_nonpos (by linarith)]
    linarith
  have hg_sum : Summable (fun q : P => 4 * ((k + 1 : ℕ) : ℝ) ^ 2 * (1 / (q.1 : ℝ) ^ 2)) :=
    ((Real.summable_one_div_nat_pow.mpr one_lt_two).comp_injective Subtype.val_injective).mul_left _
  have hlog_sum : Summable (fun q : P => Real.log (f q)) := by
    refine Summable.of_norm_bounded_eventually hg_sum ?_
    rw [Filter.eventually_cofinite]
    let bad : Finset P := (Finset.range Q₀).preimage Subtype.val Subtype.val_injective.injOn
    refine bad.finite_toSet.subset ?_
    intro q hq
    rw [Set.mem_ofPred_eq] at hq
    rw [Finset.mem_coe, Finset.mem_preimage, Finset.mem_range]
    by_contra hge
    exact hq (hlog_bound q (by omega))
  obtain ⟨L, hL⟩ := hlog_sum
  refine ⟨2 ^ k * Real.exp L, by positivity, ?_⟩
  have hexp : Tendsto (fun s : Finset P => 2 ^ k * Real.exp (∑ q ∈ s, Real.log (f q)))
      atTop (𝓝 (2 ^ k * Real.exp L)) :=
    (Real.continuous_exp.continuousAt.tendsto.comp hL).const_mul (2 ^ k : ℝ)
  refine hexp.congr fun s => ?_
  rw [Real.exp_sum]
  congr 1
  refine Finset.prod_congr rfl fun q _ => Real.exp_log (hf_pos q)
