import OMAStatements.S_mo_243757

/-! MO #243757. Refutation of logarithmic optimal sparsity.
Original Lean statement: @masmt555.
The proof is elementary and does not use the exact k=3 limiting value. -/

namespace OMA.S_mo_243757
open Filter
open scoped Asymptotics ENNReal

def OfficialGoal : Prop :=
    (∀ n k : ℕ, 0 < n → 0 < k → mean n k = ENNReal.ofReal (subsetSum n k)) ∧
    (∀ k : ℕ → ℕ, (fun n => (k n : ℝ)) =Θ[atTop] (fun n : ℕ => Real.log n) →
      (fun n => (mean n (k n)).toReal) =Θ[atTop] (fun n : ℕ => (n : ℝ))) ∧
    (∃ k : ℕ → ℕ,
      (∀ n : ℕ, 0 < n → 1 ≤ k n ∧ k n ≤ n ∧
        ∀ j : ℕ, 1 ≤ j → j ≤ n → mean n (k n) ≤ mean n j) ∧
      (fun n => (k n : ℝ)) =Θ[atTop] (fun n : ℕ => Real.log n) ∧
      (fun n => (mean n (k n)).toReal) =Θ[atTop] (fun n : ℕ => (n : ℝ)))

/- MO #243757: checked algebraic and logical interface for the proposed refutation.
No asymptotic estimate is asserted here. -/

def HasLogarithmicMinimizer : Prop :=
  ∃ k : ℕ → ℕ,
    (∀ n : ℕ, 0 < n → 1 ≤ k n ∧ k n ≤ n ∧
      ∀ j : ℕ, 1 ≤ j → j ≤ n → mean n (k n) ≤ mean n j) ∧
    (fun n => (k n : ℝ)) =Θ[atTop] (fun n : ℕ => Real.log n)

/-- An eventual strict gap at k=3 excludes the official third clause. -/
theorem no_log_minimizer_of_eventual_gap
    (hgap : ∀ k : ℕ → ℕ,
      (fun n => (k n : ℝ)) =Θ[atTop] (fun n : ℕ => Real.log n) →
      ∀ᶠ n : ℕ in atTop, mean n 3 < mean n (k n)) :
    ¬ HasLogarithmicMinimizer := by
  rintro ⟨k, hmin, hlog⟩
  have hn : ∀ᶠ n : ℕ in atTop, 2 < n := Filter.eventually_gt_atTop 2
  obtain ⟨n, hg, hn⟩ := ((hgap k hlog).and hn).exists
  exact (not_lt_of_ge ((hmin n (by omega)).2.2 3 (by omega) (by omega))) hg

/-- The decimal margins used in the proof, as exact rationals in ℝ. -/
theorem no_official_goal_of_bounds
    (hfinite : ∀ᶠ n : ℕ in atTop, mean n 3 ≠ ⊤)
    (hthree : ∀ᶠ n : ℕ in atTop, (mean n 3).toReal ≤ (997 / 1000 : ℝ) * n)
    (hloglower : ∀ k : ℕ → ℕ,
      (fun n => (k n : ℝ)) =Θ[atTop] (fun n : ℕ => Real.log n) →
      ∀ᶠ n : ℕ in atTop, (999 / 1000 : ℝ) * n ≤ (mean n (k n)).toReal) :
    ¬ OfficialGoal := by
  intro hgoal
  apply no_log_minimizer_of_eventual_gap
  · intro k hk
    filter_upwards [hfinite, hthree, hloglower k hk,
      Filter.eventually_gt_atTop (0 : ℕ)] with n hfin ht hl hn
    by_contra! hnot
    have hreal := ENNReal.toReal_mono hfin hnot
    have hpos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
    linarith
  · rcases hgoal.2.2 with ⟨k, hm, hl, _⟩
    exact ⟨k, hm, hl⟩

private theorem xor_self {n : ℕ} (x : Vec n) : x + x = 0 := by
  ext i
  change x i + x i = 0
  have h : (2 : ZMod 2) = 0 := by decide
  rw [← two_mul, h, zero_mul]

/-- If three vectors occupy the same quotient class modulo W, adding their
sum to W recovers that entire class. -/
theorem same_class_triple_frozen
    {n : ℕ} (W U : Submodule (ZMod 2) (Vec n)) (hle : W ≤ U)
    {a b c x : Vec n} (hab : a + b ∈ W) (hac : a + c ∈ W)
    (hax : a + x ∈ W) (hrow : a + b + c ∈ U) : x ∈ U := by
  have hbc : b + c ∈ W := by
    have h := W.add_mem hab hac
    have he : (a + b) + (a + c) = b + c := by
      calc
        _ = (a + a) + (b + c) := by abel
        _ = _ := by rw [xor_self, zero_add]
    rwa [he] at h
  have ha : a ∈ U := by
    have h := U.add_mem hrow (hle hbc)
    have he : (a + b + c) + (b + c) = a := by
      calc
        _ = a + ((b + c) + (b + c)) := by abel
        _ = _ := by rw [xor_self, add_zero]
    rwa [he] at h
  have h := U.add_mem ha (hle hax)
  have he : a + (a + x) = x := by rw [← add_assoc, xor_self, zero_add]
  rwa [he] at h

/-- The official Hamming ball includes the target for every permitted k. -/
theorem target_mem_ball {n k : ℕ} (hn : 0 < n) (hk : 0 < k) :
    target n ∈ ball n k := by
  classical
  have hs : (Finset.univ.filter fun i : Fin n => target n i ≠ 0) ⊆
      {⟨0, hn⟩} := by
    intro i hi
    have hp := (Finset.mem_filter.mp hi).2
    have hz : i.val = 0 := by
      by_contra hh
      exact hp (by simp [target, hh])
    simp only [Finset.mem_singleton]
    exact Fin.ext hz
  have hc := Finset.card_le_card hs
  simp only [Finset.card_singleton] at hc
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc.trans hk⟩

/-- Every failed sequence avoids drawing e₁ directly. -/
theorem failure_le_avoid_target {n k : ℕ} (_hn : 0 < n) (_hk : 0 < k) (t : ℕ) :
    failure n k t ≤
      ((((ball n k).erase (target n)).card : ℝ≥0∞) / ((ball n k).card : ℝ≥0∞)) ^ t := by
  classical
  let B := ball n k
  let C := B.erase (target n)
  let D := (Finset.univ : Finset (Fin t → B)).filter fun f =>
    target n ∉ Submodule.span (ZMod 2) (Set.range fun j => (f j : Vec n))
  let g : D → (Fin t → C) := fun w j =>
    ⟨(w.val j).val, Finset.mem_erase.mpr
      ⟨fun he => (Finset.mem_filter.mp w.property).2
        (he ▸ Submodule.subset_span ⟨j, rfl⟩), (w.val j).property⟩⟩
  have h : Function.Injective g := by
    intro a b hab
    apply Subtype.ext
    funext j
    apply Subtype.ext
    exact congrArg (fun u : C => (u : Vec n)) (congrFun hab j)
  have hc := Fintype.card_le_of_injective g h
  rw [Fintype.card_coe, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe] at hc
  change (D.card : ℝ≥0∞) / (B.card : ℝ≥0∞) ^ t ≤
    ((C.card : ℝ≥0∞) / (B.card : ℝ≥0∞)) ^ t
  have hd : ((C.card : ℝ≥0∞) / (B.card : ℝ≥0∞)) ^ t =
      ((C.card ^ t : ℕ) : ℝ≥0∞) / (B.card : ℝ≥0∞) ^ t := by
    simp only [div_eq_mul_inv, mul_pow, ENNReal.inv_pow, Nat.cast_pow]
  rw [hd]
  exact ENNReal.div_le_div_right (Nat.cast_le.mpr hc) _

/-- Geometric domination makes the official expected waiting time finite. -/
theorem mean_ne_top {n k : ℕ} (hn : 0 < n) (hk : 0 < k) : mean n k ≠ ⊤ := by
  classical
  let a : ℝ≥0∞ := ((ball n k).erase (target n)).card
  let b : ℝ≥0∞ := (ball n k).card
  have hm := target_mem_ball hn hk
  have hh : a < b := Nat.cast_lt.mpr (Finset.card_erase_lt_of_mem hm)
  have hb : b ≠ 0 := ((show (0 : ℝ≥0∞) ≤ a from zero_le).trans_lt hh).ne'
  have hbt : b ≠ ⊤ := ENNReal.natCast_ne_top _
  have hr : a / b < 1 := (ENNReal.div_lt_iff (Or.inl hb) (Or.inl hbt)).mpr
    (by simpa only [one_mul] using hh)
  have hbound : mean n k ≤ (1 - a / b)⁻¹ := by
    unfold mean
    rw [← ENNReal.tsum_geometric]
    exact ENNReal.tsum_le_tsum (failure_le_avoid_target hn hk)
  exact ne_top_of_le_ne_top (ENNReal.inv_ne_top.mpr (by
    intro h; exact (not_le_of_gt hr) (tsub_eq_zero_iff_le.mp h))) hbound

/-- In characteristic two the only coefficients are 0 and 1. -/
theorem mem_span_range_iff_subset_xor {ι : Type*} [Fintype ι]
    {n : ℕ} (v : ι → Vec n) (x : Vec n) :
    x ∈ Submodule.span (ZMod 2) (Set.range v) ↔
      ∃ s : Finset ι, (∑ j ∈ s, v j) = x := by
  classical
  constructor
  · intro h
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun (ZMod 2)).mp h
    refine ⟨Finset.univ.filter fun j => c j = 1, ?_⟩
    rw [Finset.sum_filter, ← hc]
    apply Finset.sum_congr rfl
    intro j _
    have h01 : c j = 0 ∨ c j = 1 := by
      have hlt := ZMod.val_lt (c j)
      have hv : (c j).val = 0 ∨ (c j).val = 1 := by omega
      rcases hv with h | h
      · exact Or.inl ((ZMod.val_eq_zero (a := c j)).mp h)
      · exact Or.inr (by simpa [h] using (ZMod.natCast_zmod_val (c j)).symm)
    rcases h01 with h0 | h1
    · simp [h0]
    · simp [h1]
  · rintro ⟨s, rfl⟩
    exact Submodule.sum_mem _ fun j _ => Submodule.subset_span ⟨j, rfl⟩


/-- Refutation still awaits proofs of the two explicit asymptotic estimates. -/
theorem no_official_goal_of_numeric_estimates
    (hthree : ∀ᶠ n : ℕ in atTop, (mean n 3).toReal ≤ (997 / 1000 : ℝ) * n)
    (hloglower : ∀ k : ℕ → ℕ,
      (fun n => (k n : ℝ)) =Θ[atTop] (fun n : ℕ => Real.log n) →
      ∀ᶠ n : ℕ in atTop, (999 / 1000 : ℝ) * n ≤ (mean n (k n)).toReal) :
    ¬ OfficialGoal := by
  apply no_official_goal_of_bounds _ hthree hloglower
  filter_upwards [Filter.eventually_gt_atTop (0 : ℕ)] with n hn
  exact mean_ne_top hn (by decide)


end OMA.S_mo_243757

namespace OMA.S_mo_243757

open Filter
open scoped Asymptotics ENNReal

noncomputable def failedSeq (n k t : ℕ) : Finset (Fin t → ball n k) := by
  classical
  exact Finset.univ.filter fun f =>
    target n ∉ Submodule.span (ZMod 2) (Set.range fun j => (f j : Vec n))

theorem failure_eq_failedSeq (n k t : ℕ) :
    failure n k t = ((failedSeq n k t).card : ℝ≥0∞) / ((ball n k).card : ℝ≥0∞) ^ t := rfl

theorem failure_le_one (n k t : ℕ) : failure n k t ≤ 1 := by
  classical
  rw [failure_eq_failedSeq]
  have hc : (failedSeq n k t).card ≤ (ball n k).card ^ t := by
    calc
      _ ≤ Fintype.card (Fin t → ball n k) := Finset.card_le_univ _
      _ = _ := by rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
  rw [← Nat.cast_pow]
  exact ENNReal.div_le_of_le_mul (by simpa only [one_mul] using (Nat.cast_le.mpr hc : (↑(failedSeq n k t).card : ℝ≥0∞) ≤ ↑((ball n k).card ^ t)))

/-- If the concatenated sample fails, then each disjoint block fails. -/
theorem failure_add_le_mul (n k t s : ℕ) :
    failure n k (t + s) ≤ failure n k t * failure n k s := by
  classical
  let A := failedSeq n k (t+s)
  let B := failedSeq n k t
  let C := failedSeq n k s
  let g : A → (B × C) := fun a =>
    (⟨fun j => a.val (Fin.castAdd s j), by
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_univ _, ?_⟩
        intro hw
        have hs : Set.range (fun j : Fin t => (a.val (Fin.castAdd s j) : Vec n)) ⊆
            Set.range (fun j : Fin (t+s) => (a.val j : Vec n)) := by
          rintro _ ⟨j, rfl⟩
          exact ⟨Fin.castAdd s j, rfl⟩
        exact (Finset.mem_filter.mp a.property).2 (Submodule.span_mono hs hw)⟩,
     ⟨fun j => a.val (Fin.natAdd t j), by
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_univ _, ?_⟩
        intro hw
        have hs : Set.range (fun j : Fin s => (a.val (Fin.natAdd t j) : Vec n)) ⊆
            Set.range (fun j : Fin (t+s) => (a.val j : Vec n)) := by
          rintro _ ⟨j, rfl⟩
          exact ⟨Fin.natAdd t j, rfl⟩
        exact (Finset.mem_filter.mp a.property).2 (Submodule.span_mono hs hw)⟩)
  have hg : Function.Injective g := by
    intro a b hab
    apply Subtype.ext
    funext i
    refine Fin.addCases ?_ ?_ i
    · intro j
      exact congrFun (congrArg (fun z : B × C => z.1.val) hab) j
    · intro j
      exact congrFun (congrArg (fun z : B × C => z.2.val) hab) j
  have hc := Fintype.card_le_of_injective g hg
  rw [Fintype.card_coe, Fintype.card_prod, Fintype.card_coe, Fintype.card_coe] at hc
  repeat rw [failure_eq_failedSeq]
  change ((A.card : ℝ≥0∞) / ((ball n k).card : ℝ≥0∞) ^ (t+s)) ≤
     ((B.card : ℝ≥0∞) / ((ball n k).card : ℝ≥0∞) ^ t) *
     ((C.card : ℝ≥0∞) / ((ball n k).card : ℝ≥0∞) ^ s)
  calc
    _ ≤ (↑(B.card * C.card) : ℝ≥0∞) / ((ball n k).card : ℝ≥0∞) ^ (t+s) :=
      ENNReal.div_le_div_right (Nat.cast_le.mpr hc) _
    _ = _ := by
      simp only [Nat.cast_mul, div_eq_mul_inv, ENNReal.inv_pow]
      rw [pow_add]
      ac_rfl

theorem failure_antitone (n k : ℕ) : Antitone (failure n k) := by
  apply antitone_nat_of_succ_le
  intro t
  exact (failure_add_le_mul n k t 1).trans
    (by calc
      failure n k t * failure n k 1 ≤ failure n k t * 1 := by
        gcongr
        exact failure_le_one n k 1
      _ = _ := mul_one _)

/-- A single survival estimate yields a lower bound for the official mean. -/
theorem cutoff_mul_failure_le_mean (n k t : ℕ) :
    (t : ℝ≥0∞) * failure n k t ≤ mean n k := by
  classical
  unfold mean
  calc
    _ = ∑ j ∈ Finset.range t, failure n k t := by simp
    _ ≤ ∑ j ∈ Finset.range t, failure n k j :=
      Finset.sum_le_sum fun j hj => failure_antitone n k (Nat.le_of_lt (Finset.mem_range.mp hj))
    _ ≤ _ := ENNReal.sum_le_tsum _

/-- One-block success propagates to any number of independent blocks. -/
theorem failure_blocks (n k t r : ℕ) :
    failure n k (r*t) ≤ (failure n k t)^r := by
  induction r with
  | zero => simpa using failure_le_one n k 0
  | succ r ih =>
    rw [Nat.succ_mul, pow_succ]
    exact (failure_add_le_mul n k (r*t) t).trans (by gcongr)


/-- Survival at one block length controls the tail at every time. -/
theorem failure_le_block_tail (n k t u : ℕ) :
    failure n k u ≤ (failure n k t) ^ (u/t) := by
  have h : u/t*t ≤ u := by simpa only [Nat.mul_comm] using Nat.mul_div_le u t
  exact (failure_antitone n k h).trans (failure_blocks n k t (u/t))

private def consecutiveBlocks (t : ℕ) (ht : 0 < t) : (ℕ × Fin t) ≃ ℕ where
  toFun p := t * p.1 + p.2
  invFun a := (a/t, ⟨a%t, Nat.mod_lt a ht⟩)
  left_inv := by
    rintro ⟨a, b⟩
    have hb : (b : ℕ) < t := b.isLt
    apply Prod.ext
    · change (t * a + (b : ℕ)) / t = a
      rw [Nat.mul_add_div ht, Nat.div_eq_of_lt hb, add_zero]
    · apply Fin.ext
      change (t * a + (b : ℕ)) % t = b
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hb]
  right_inv a := Nat.div_add_mod a t

/-- Uniform integrability bridge: constant success per block gives a
geometric bound on the whole expectation. -/
theorem mean_le_block_geometric (n k t : ℕ) (ht : 0 < t) :
    mean n k ≤ (t : ℝ≥0∞) * (1 - failure n k t)⁻¹ := by
  let e := consecutiveBlocks t ht
  unfold mean
  rw [← e.tsum_eq (failure n k), ENNReal.tsum_prod']
  have hp (r : ℕ) (s : Fin t) :
      failure n k (e (r,s)) ≤ failure n k t ^ r := by
    have h : r*t ≤ e (r,s) := by
      change r*t ≤ t*r+(s : ℕ)
      rw [Nat.mul_comm r t]
      exact Nat.le_add_right _ _
    exact (failure_antitone n k h).trans (failure_blocks n k t r)
  calc
    _ ≤ ∑' r : ℕ, ∑' _s : Fin t, failure n k t ^ r :=
      ENNReal.tsum_le_tsum fun r => ENNReal.tsum_le_tsum (hp r)
    _ = _ := by
      simp only [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]

/-- Floor rounding and ENNReal conversion for the lower side of the gap. -/
theorem numeric_lower_of_cutoff_survival (k : ℕ → ℕ)
    (hk : ∀ᶠ n : ℕ in atTop, 0 < k n)
    (hlim : Tendsto
      (fun n : ℕ => (failure n (k n) (1999*n/2000)).toReal) atTop (nhds 1)) :
    ∀ᶠ n : ℕ in atTop, (999 / 1000 : ℝ) * n ≤ (mean n (k n)).toReal := by
  have he := (tendsto_order.mp hlim).1 (2499 / 2500 : ℝ) (by norm_num)
  filter_upwards [he, hk, Filter.eventually_ge_atTop (20000 : ℕ)] with n hs hkn hn
  let t := 1999*n/2000
  have hn0 : 0 < n := by omega
  have hh := ENNReal.toReal_mono (mean_ne_top hn0 hkn) (cutoff_mul_failure_le_mean n (k n) t)
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast] at hh
  have ht : 1999*n ≤ 2000*t + 1999 := by
    dsimp [t]
    omega
  have htr : 1999 * (n : ℝ) ≤ 2000 * (t : ℝ) + 1999 := by exact_mod_cast ht
  have hnr : (20000 : ℝ) ≤ n := by exact_mod_cast hn
  have hmul : (t : ℝ) * (2499/2500 : ℝ) ≤
      (t : ℝ) * (failure n (k n) t).toReal :=
    mul_le_mul_of_nonneg_left hs.le (Nat.cast_nonneg _)
  linarith


/-- Minimal targets for the two remaining asymptotic proofs. -/
theorem no_official_goal_of_cutoff_and_upper
    (hthree : ∀ᶠ n : ℕ in atTop, (mean n 3).toReal ≤ (997 / 1000 : ℝ) * n)
    (hcutoff : ∀ k : ℕ → ℕ,
      (fun n => (k n : ℝ)) =Θ[atTop] (fun n : ℕ => Real.log n) →
      Tendsto (fun n : ℕ => (failure n (k n) (1999*n/2000)).toReal) atTop (nhds 1)) :
    ¬ OfficialGoal := by
  intro ho
  rcases ho.2.2 with ⟨k, hmin, hlog, _⟩
  have hk : ∀ᶠ n : ℕ in atTop, 0 < k n := by
    filter_upwards [Filter.eventually_gt_atTop (0 : ℕ)] with n hn
    exact (hmin n hn).1
  have hl := numeric_lower_of_cutoff_survival k hk (hcutoff k hlog)
  obtain ⟨n, ⟨hL, hU⟩, hn⟩ := ((hl.and hthree).and (Filter.eventually_gt_atTop (2 : ℕ))).exists
  have hM := ENNReal.toReal_mono (mean_ne_top (by omega) (by decide))
      ((hmin n (by omega)).2.2 3 (by decide) (by omega))
  have hpos : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  linarith


end OMA.S_mo_243757


namespace SparseVector.Upper
open Finset
open scoped Classical
noncomputable section

variable {I G : Type*} [Fintype I] [AddCommGroup G]

private def fiber (f : I → G) (g : G) [DecidableEq G] : Finset I :=
  Finset.univ.filter fun i => f i = g

private def zeroTriples (f : I → G) [DecidableEq G] : Finset (I × I × I) :=
  Finset.univ.filter fun x => f x.1 + f x.2.1 + f x.2.2 = 0

/-- Among ordered triples of coordinates whose classes sum to zero,
those having nonzero third class number at most N² times the largest nonzero class. -/
theorem card_zeroTriples_last_nonzero_le (f : I → G) [DecidableEq G] (q : ℕ)
    (hq : ∀ g, g ≠ 0 → (fiber f g).card ≤ q) :
    ((zeroTriples f).filter fun x => f x.2.2 ≠ 0).card ≤ Fintype.card I ^ 2 * q := by
  classical
  let S := (zeroTriples f).filter fun x => f x.2.2 ≠ 0
  let p : I × I × I → I × I := fun x => (x.1,x.2.1)
  have hs := Finset.card_eq_sum_card_fiberwise (f := p) (s := S)
    (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
  change S.card ≤ _
  rw [hs]
  calc
    _ ≤ ∑ _ : I × I, q := by
      apply Finset.sum_le_sum
      intro a _
      by_cases h0 : -(f a.1 + f a.2) = 0
      · have hempty : (S.filter fun x => p x = a) = ∅ := by
          apply Finset.eq_empty_iff_forall_notMem.mpr
          intro x hx
          have hx1 := Finset.mem_filter.mp hx
          have hx2 := Finset.mem_filter.mp hx1.1
          have hsum := (Finset.mem_filter.mp hx2.1).2
          have h₁ : x.1 = a.1 := congrArg Prod.fst hx1.2
          have h₂ : x.2.1 = a.2 := congrArg Prod.snd hx1.2
          rw [h₁, h₂] at hsum
          exact hx2.2 ((eq_neg_of_add_eq_zero_right hsum).trans h0)
        simp [hempty]
      · apply le_trans (Finset.card_le_card_of_injOn
          (s := S.filter fun x => p x = a) (t := fiber f (-(f a.1 + f a.2)))
          (fun x => x.2.2) ?_ ?_) (hq _ h0)
        · intro x hx
          have hx1 := Finset.mem_filter.mp hx
          have hsum := (Finset.mem_filter.mp (Finset.mem_filter.mp hx1.1).1).2
          have h₁ : x.1 = a.1 := congrArg Prod.fst hx1.2
          have h₂ : x.2.1 = a.2 := congrArg Prod.snd hx1.2
          rw [h₁, h₂] at hsum
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, eq_neg_of_add_eq_zero_right hsum⟩
        · rintro ⟨x₁,x₂,x₃⟩ hx ⟨y₁,y₂,y₃⟩ hy h3
          have h := (Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm
          change (x₁,x₂) = (y₁,y₂) at h
          have h1 : x₁ = y₁ := congrArg (fun z : I × I => z.1) h
          have h2 : x₂ = y₂ := congrArg (fun z : I × I => z.2) h
          change x₃ = y₃ at h3
          simp only [h1,h2,h3]
    _ = _ := by simp [Fintype.card_prod, pow_two, Nat.mul_comm]

/-- A quotient-class count underlying the elementary fixed-weight upper estimate.
This statement counts ordered triples with repetition; shell comparison is separate. -/
theorem card_zeroTriples_le (f : I → G) [DecidableEq G] (q : ℕ)
    (hq : ∀ g, g ≠ 0 → (fiber f g).card ≤ q) :
    (zeroTriples f).card ≤ (fiber f 0).card ^ 3 + 2 * (Fintype.card I ^ 2 * q) := by
  classical
  let Z := (fiber f 0) ×ˢ ((fiber f 0) ×ˢ (fiber f 0))
  let S := (zeroTriples f).filter fun x => f x.2.2 ≠ 0
  let T := (zeroTriples f).filter fun x => f x.2.1 ≠ 0
  have hu : zeroTriples f ⊆ Z ∪ (S ∪ T) := by
    intro x hx
    by_cases h3 : f x.2.2 = 0
    · by_cases h2 : f x.2.1 = 0
      · have h1 := (Finset.mem_filter.mp hx).2
        rw [h2,h3,add_zero,add_zero] at h1
        apply Finset.mem_union_left
        simp [Z,fiber,h1,h2,h3]
      · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx,h2⟩))
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx,h3⟩))
  have ht : T.card ≤ S.card := by
    apply Finset.card_le_card_of_injOn (fun (x : I × I × I) => (x.1,x.2.2,x.2.1))
    · intro x hx
      have hx1 := Finset.mem_filter.mp hx
      have hh := (Finset.mem_filter.mp hx1.1).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, by simpa only [add_right_comm] using hh⟩,hx1.2⟩
    · rintro ⟨x₁,x₂,x₃⟩ _ ⟨y₁,y₂,y₃⟩ _ h
      change (x₁,x₃,x₂) = (y₁,y₃,y₂) at h
      have h1 : x₁ = y₁ := congrArg (fun z : I × I × I => z.1) h
      have h2 : x₂ = y₂ := congrArg (fun z : I × I × I => z.2.2) h
      have h3 : x₃ = y₃ := congrArg (fun z : I × I × I => z.2.1) h
      simp only [h1,h2,h3]
  have hs : S.card ≤ Fintype.card I ^ 2 * q := card_zeroTriples_last_nonzero_le f q hq
  have hz : Z.card = (fiber f 0).card ^ 3 := by simp [Z,pow_succ,Nat.mul_assoc]
  have h := (Finset.card_le_card hu).trans (Finset.card_union_le _ _)
  have h' := Finset.card_union_le S T
  omega


/-- A large quotient class cannot persist for many steps in expectation. This finite
version turns a fourth-moment-type budget into a first-moment bound by truncation. -/
theorem sum_nonzero_class_le (J : Finset ι) (q : ι → ℝ) (δ ε C : ℝ)
    (hδ : 0 ≤ δ) (hε : 0 < ε)
    (hbudget : ∑ j ∈ J, q j * max 0 (q j - δ) ^ 3 ≤ C) :
    ∑ j ∈ J, q j ≤ J.card * (δ + ε) + C / ε ^ 3 := by
  classical
  have hpow : 0 < ε ^ 3 := pow_pos hε _
  have hpoint (j : ι) : q j ≤ δ + ε + q j * max 0 (q j - δ) ^ 3 / ε ^ 3 := by
    by_cases hq : q j ≤ δ + ε
    · by_cases hnon : 0 ≤ q j
      · have hnon' : 0 ≤ q j * max 0 (q j - δ) ^ 3 / ε ^ 3 :=
          div_nonneg (mul_nonneg hnon (pow_nonneg (le_max_left _ _) _)) hpow.le
        linarith
      · have hz : max 0 (q j - δ) = 0 := max_eq_left (by linarith)
        rw [hz]
        simp only [zero_pow (by decide : (3 : ℕ) ≠ 0), mul_zero, zero_div, add_zero]
        exact hq
    · have hqpos : 0 ≤ q j := by linarith
      have hmax : ε ≤ max 0 (q j - δ) := le_trans (by linarith)
        (le_max_right 0 (q j - δ))
      have hle : ε ^ 3 ≤ max 0 (q j - δ) ^ 3 := pow_le_pow_left₀ hε.le hmax _
      have hmain : q j ≤ q j * max 0 (q j - δ) ^ 3 / ε ^ 3 :=
        (le_div_iff₀ hpow).2 (mul_le_mul_of_nonneg_left hle hqpos)
      linarith
  calc
    _ ≤ ∑ j ∈ J, (δ + ε + q j * max 0 (q j - δ) ^ 3 / ε ^ 3) :=
      Finset.sum_le_sum fun j _ => hpoint j
    _ = J.card * (δ + ε) + (∑ j ∈ J, q j * max 0 (q j - δ) ^ 3) / ε ^ 3 := by
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.sum_div]
    _ ≤ _ := add_le_add_right (div_le_div_of_nonneg_right hbudget hpow.le) _

/-- With rank gains 1-s, dependence probability is at least 1-N/m once
an attempt at time m is made, because dependence probabilities are monotone. -/
theorem rank_budget_dependence_lower (s r : ℕ → ℝ) (N : ℝ) (m : ℕ)
    (hm : 0 < m) (hzero : r 0 = 0) (hr : r m ≤ N)
    (hgrowth : ∀ t, r (t + 1) - r t = 1 - s t)
    (hmono : Monotone s) :
    1 - N / m ≤ s m := by
  have heq : (∑ t ∈ Finset.range m, (1 - s t)) = r m := by
    calc
      _ = ∑ t ∈ Finset.range m, (-r t - (-r (t + 1))) := by
        apply Finset.sum_congr rfl
        intro t _
        linarith [hgrowth t]
      _ = r m := by rw [Finset.sum_range_sub', hzero]; ring
  have hsum : (m : ℝ) * (1 - s m) ≤ ∑ t ∈ Finset.range m, (1 - s t) := by
    have hconst : (∑ _ ∈ Finset.range m, (1 - s m)) = (m : ℝ) * (1 - s m) := by
      simp [nsmul_eq_mul, mul_sub]
    rw [← hconst]
    exact Finset.sum_le_sum fun t ht => sub_le_sub_left
      (hmono (Nat.le_of_lt (Finset.mem_range.mp ht))) 1
  rw [heq] at hsum
  have hpos : (0 : ℝ) < m := by exact_mod_cast hm
  have hdiv : 1 - s m ≤ N / m := (le_div_iff₀ hpos).2
    (by simpa only [mul_comm] using hsum.trans hr)
  linarith

/-- The saving p-p^3 includes the product of the recovered and untouched fractions. -/
theorem isolated_fraction_contribution (p z : ℝ) (hp : 0 ≤ p) (hz : 0 ≤ z)
    (hcompat : p + z ≤ 1) :
    p * z ≤ p - p ^ 3 := by
  have hp1 : p ≤ 1 := by linarith
  have ha := mul_le_mul_of_nonneg_left (show z ≤ 1-p by linarith) hp
  have hb := mul_nonneg (sq_nonneg p) (sub_nonneg.mpr hp1)
  nlinarith


/-- Exact rank budget for a uniformly chosen next row: summing all rank
increments counts those rows lying outside the current span. -/
theorem sum_rank_gain_eq_outside {K M : Type*} [Field K] [AddCommGroup M]
    [Module K M] [Module.Finite K M] (W : Submodule K M) (B : Finset M) :
    (∑ a ∈ B, (Module.finrank K (W ⊔ Submodule.span K {a} : Submodule K M) -
      Module.finrank K W)) = (B.filter fun a => a ∉ W).card := by
  classical
  rw [Finset.card_filter]
  apply Finset.sum_congr rfl
  intro a _
  by_cases ha : a ∈ W
  · have hspan : Submodule.span K {a} ≤ W :=
      Submodule.span_le.mpr (by simpa using ha)
    rw [sup_eq_left.mpr hspan]
    simp [ha]
  · simp [Submodule.finrank_sup_span_singleton ha, ha]

private def coord [DecidableEq I] (i : I) : I → ZMod 2 := Pi.single i 1

/-- A vector supported on recovered coordinates is already in the span. -/
theorem mem_of_recovered_support (W : Submodule (ZMod 2) (I → ZMod 2))
    [DecidableEq I] (x : I → ZMod 2)
    (h : ∀ i, x i ≠ 0 → coord i ∈ W) : x ∈ W := by
  classical
  have hx : (∑ i : I, x i • coord i) = x := by
    ext j
    rw [Finset.sum_apply, Finset.sum_eq_single j]
    · simp [coord]
    · intro b _ hbj
      simp [coord, Pi.single_eq_of_ne hbj.symm]
    · simp
  rw [← hx]
  apply Submodule.sum_mem
  intro i _
  by_cases hi : x i = 0
  · rw [hi, zero_smul]
    exact W.zero_mem
  · exact W.smul_mem _ (h _ hi)

/-- A next row can increase rank only by using an unrecovered coordinate.
The bound is a direct finite union bound, prior to dividing by the sample size. -/
theorem card_outside_le_unrecovered_mul (W : Submodule (ZMod 2) (I → ZMod 2))
    [DecidableEq I] (B : Finset (I → ZMod 2)) (L : ℕ)
    (hL : ∀ i, (B.filter fun x => x i ≠ 0).card ≤ L) :
    (B.filter fun x => x ∉ W).card ≤
      (Finset.univ.filter fun i => coord i ∉ W).card * L := by
  let U := Finset.univ.filter fun i => coord i ∉ W
  have hs : B.filter (fun x => x ∉ W) ⊆ U.biUnion (fun i => B.filter fun x => x i ≠ 0) := by
    intro x hx
    have h₀ := Finset.mem_filter.mp hx
    have h₁ : ∃ i, x i ≠ 0 ∧ coord i ∉ W := by
      by_contra hh
      push Not at hh
      exact h₀.2 (mem_of_recovered_support W x hh)
    obtain ⟨i,hi,h'i⟩ := h₁
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _,h'i⟩,
      Finset.mem_filter.mpr ⟨h₀.1,hi⟩⟩
  calc
    _ ≤ (U.biUnion fun i => B.filter fun x => x i ≠ 0).card := Finset.card_le_card hs
    _ ≤ ∑ i ∈ U, (B.filter fun x => x i ≠ 0).card := Finset.card_biUnion_le
    _ ≤ ∑ _i ∈ U, L := Finset.sum_le_sum fun i _ => hL i
    _ = _ := by simp [U]


private def supportFinset (x : I → ZMod 2) : Finset I :=
  Finset.univ.filter fun i => x i ≠ 0

private def ballOn [DecidableEq I] (k : ℕ) : Finset (I → ZMod 2) :=
  Finset.univ.filter fun x => (supportFinset x).card ≤ k

private theorem incident_swap_le [DecidableEq I] (k : ℕ) (i j : I) :
    ((ballOn (I := I) k).filter fun x => x i ≠ 0).card ≤
    ((ballOn (I := I) k).filter fun x => x j ≠ 0).card := by
  let e := Equiv.swap i j
  apply Finset.card_le_card_of_injOn (fun x => x ∘ e)
  · intro x hx
    have h₁ := Finset.mem_filter.mp hx
    have h₂ := (Finset.mem_filter.mp h₁.1).2
    have hpres : (supportFinset (x ∘ e)).card = (supportFinset x).card := by
      simp only [supportFinset, Finset.card_filter, Function.comp_apply]
      exact Equiv.sum_comp e (fun y => if x y ≠ 0 then 1 else 0)
    have hs : (x ∘ e) j ≠ 0 := by simpa [e, Function.comp_def] using h₁.2
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hpres.trans_le h₂⟩, hs⟩
  · intro a _ b _ hab
    funext y
    have hx := congrFun hab (e.symm y)
    simpa [Function.comp_apply] using hx

/-- The actual uniformly sampled binary Hamming ball has matching coordinate
incidence counts. Double-counting yields the exact support escape bound
without a separate ball cardinality formula. -/
theorem hamming_ball_outside_mul_card_le [DecidableEq I]
    (W : Submodule (ZMod 2) (I → ZMod 2)) (k : ℕ) :
    ((ballOn (I := I) k).filter fun x => x ∉ W).card * Fintype.card I ≤
      (Finset.univ.filter fun i => coord i ∉ W).card * ((ballOn (I := I) k).card * k) := by
  let B : Finset (I → ZMod 2) := ballOn k
  let L (i : I) := (B.filter fun x => x i ≠ 0).card
  cases isEmpty_or_nonempty I with
  | inl h =>
    have hd : Fintype.card I = 0 := Fintype.card_eq_zero_iff.mpr h
    simp
  | inr h =>
    let i₀ : I := Classical.choice h
    have hL (i : I) : L i = L i₀ :=
      le_antisymm (incident_swap_le k i i₀) (incident_swap_le k i₀ i)
    have hdouble : Fintype.card I * L i₀ = ∑ x ∈ B, (supportFinset x).card := by
      calc
        _ = ∑ i : I, L i := by simp [hL]
        _ = ∑ x ∈ B, (supportFinset x).card := by
          simp only [L, supportFinset, Finset.card_filter]
          exact Finset.sum_comm
    have hcap : Fintype.card I * L i₀ ≤ B.card * k := by
      rw [hdouble]
      calc
        _ ≤ ∑ _x ∈ B, k := Finset.sum_le_sum fun x hx => (Finset.mem_filter.mp hx).2
        _ = _ := by simp
    have hout := card_outside_le_unrecovered_mul W B (L i₀) (fun i => (hL i).le)
    calc
      _ ≤ ((Finset.univ.filter fun i => coord i ∉ W).card * L i₀) * Fintype.card I :=
        Nat.mul_le_mul_right _ hout
      _ = (Finset.univ.filter fun i => coord i ∉ W).card * (Fintype.card I * L i₀) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hcap


/-- Each zero-sum three-element support contributes its six orderings. -/
theorem six_mul_card_supports_le_zeroTriples (f : I → G) [DecidableEq G]
    (A : Finset (Finset I)) (hs : ∀ s ∈ A, s.card = 3)
    (hz : ∀ s ∈ A, ∑ i ∈ s, f i = 0) :
    6 * A.card ≤ (zeroTriples f).card := by
  classical
  let e (s : ↥A) : Fin 3 ≃ ↥(s.val) :=
    (Fintype.equivFinOfCardEq ((Fintype.card_coe _).trans (hs _ s.property))).symm
  let v (s : ↥A) (p : Equiv.Perm (Fin 3)) (j : Fin 3) : I :=
    ((e s) (p j)).val
  let tri (sp : ↥A × Equiv.Perm (Fin 3)) : I × I × I :=
    (v sp.1 sp.2 0, v sp.1 sp.2 1, v sp.1 sp.2 2)
  have hm (sp : ↥A × Equiv.Perm (Fin 3)) : tri sp ∈ zeroTriples f := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    change f (v sp.1 sp.2 0) + f (v sp.1 sp.2 1) + f (v sp.1 sp.2 2) = 0
    rw [← Fin.sum_univ_three (fun j => f (v sp.1 sp.2 j))]
    calc
      (∑ j, f (v sp.1 sp.2 j)) = ∑ j : ↥(sp.1.val), f j.val :=
        Equiv.sum_comp (sp.2.trans (e sp.1)) (fun j => f j.val)
      _ = _ := (Finset.sum_coe_sort _ f).trans (hz _ sp.1.property)
  let lift : ↥A × Equiv.Perm (Fin 3) → ↥(zeroTriples f) :=
    fun sp => ⟨tri sp, hm sp⟩
  have hinj : Function.Injective lift := by
    rintro ⟨s,a⟩ ⟨t,b⟩ hh
    have ht : tri (s,a) = tri (t,b) := congrArg Subtype.val hh
    have hall (j : Fin 3) : v s a j = v t b j := by
      fin_cases j
      · exact congrArg (fun x : I × I × I => x.1) ht
      · exact congrArg (fun x : I × I × I => x.2.1) ht
      · exact congrArg (fun x : I × I × I => x.2.2) ht
    have hmem (s : ↥A) (a : Equiv.Perm (Fin 3)) (i : I) :
        i ∈ s.val ↔ ∃ j, v s a j = i := by
      constructor
      · intro hi
        obtain ⟨j,hj⟩ := (a.trans (e s)).surjective ⟨i,hi⟩
        exact ⟨j,congrArg Subtype.val hj⟩
      · rintro ⟨j,rfl⟩
        exact ((e s) (a j)).property
    have hst : s = t := by
      apply Subtype.ext
      ext i
      rw [hmem s a, hmem t b]
      simp only [hall]
    subst t
    have hab : a = b := by
      apply Equiv.ext
      intro j
      apply (e s).injective
      exact Subtype.ext (hall j)
    subst b
    rfl
  have hc := Fintype.card_le_of_injective lift hinj
  rw [Fintype.card_prod, Fintype.card_perm, Fintype.card_fin, Fintype.card_coe,
    Fintype.card_coe] at hc
  norm_num [Nat.factorial, Nat.mul_comm] at hc ⊢
  exact hc


private theorem zmod_two_cases (x : ZMod 2) : x = 0 ∨ x = 1 :=
  (show ∀ a : ZMod 2, a = 0 ∨ a = 1 by decide) x

private theorem supportFinset_injective : Function.Injective (supportFinset (I := I)) := by
  intro x y h
  funext i
  have he : x i ≠ 0 ↔ y i ≠ 0 := by
    simpa [supportFinset] using (show i ∈ supportFinset x ↔ i ∈ supportFinset y from h ▸ Iff.rfl)
  rcases zmod_two_cases (x i) with hx | hx <;>
    rcases zmod_two_cases (y i) with hy | hy <;> simp_all

private theorem sum_support_coord [DecidableEq I] (x : I → ZMod 2) :
    ∑ i ∈ supportFinset x, coord i = x := by
  funext j
  rw [Finset.sum_apply]
  simp only [supportFinset, Finset.sum_filter]
  rw [Finset.sum_eq_single j]
  · rcases zmod_two_cases (x j) with hj | hj <;> simp [hj, coord]
  · intro b _ hb
    simp [coord, Pi.single_eq_of_ne hb.symm]
  · simp

/-- Numerator bound for the actual uniformly sampled weight-at-most-three ball.
Each weight-three member is counted through six different ordered triples.
Lower weights are bounded by the three small binomial shells. -/
theorem hamming_ball_three_dependence_numerator [DecidableEq I]
    (W : Submodule (ZMod 2) (I → ZMod 2)) (q : ℕ)
    (hq : ∀ g, g ≠ 0 → (fiber (fun i => W.mkQ (coord i)) g).card ≤ q) :
    6 * ((ballOn (I := I) 3).filter fun x => x ∈ W).card ≤
      (fiber (fun i => W.mkQ (coord i)) 0).card ^ 3 +
        2 * (Fintype.card I ^ 2 * q) +
        6 * (1 + Fintype.card I + (Fintype.card I).choose 2) := by
  let f : I → ((I → ZMod 2) ⧸ W) := fun i => W.mkQ (coord i)
  let D := (ballOn (I := I) 3).filter fun x => x ∈ W
  let V₃ := D.filter fun x => (supportFinset x).card = 3
  let V₂ := D.filter fun x => ¬ (supportFinset x).card = 3
  let A := V₃.image supportFinset
  have hthree : 6 * V₃.card ≤ (zeroTriples f).card := by
    have hcard : A.card = V₃.card := Finset.card_image_of_injective _ supportFinset_injective
    rw [← hcard]
    apply six_mul_card_supports_le_zeroTriples f A
    · intro s h
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp h
      exact (Finset.mem_filter.mp hx).2
    · intro s h
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp h
      have hxW : x ∈ W := (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2
      change ∑ i ∈ supportFinset x, W.mkQ (coord i) = 0
      rw [← map_sum, sum_support_coord]
      exact (Submodule.Quotient.mk_eq_zero W).mpr hxW
  let S₀ := (Finset.univ : Finset I).powersetCard 0
  let S₁ := (Finset.univ : Finset I).powersetCard 1
  let S₂ := (Finset.univ : Finset I).powersetCard 2
  have hlo : V₂.card ≤ 1 + Fintype.card I + (Fintype.card I).choose 2 := by
    have hsub : V₂.image supportFinset ⊆ S₀ ∪ (S₁ ∪ S₂) := by
      intro s hs
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hs
      have hxm := Finset.mem_filter.mp hx
      have hxle : (supportFinset x).card ≤ 3 :=
        (Finset.mem_filter.mp (Finset.mem_filter.mp hxm.1).1).2
      have hc : (supportFinset x).card = 0 ∨
          (supportFinset x).card = 1 ∨ (supportFinset x).card = 2 := by omega
      rcases hc with h | h | h
      · exact Finset.mem_union_left _ (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,h⟩)
      · exact Finset.mem_union_right _ (Finset.mem_union_left _
          (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,h⟩))
      · exact Finset.mem_union_right _ (Finset.mem_union_right _
          (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,h⟩))
    have ha := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ supportFinset_injective] at ha
    have hb := Finset.card_union_le S₀ (S₁ ∪ S₂)
    have hc := Finset.card_union_le S₁ S₂
    have h₀ : S₀.card = 1 := by simp [S₀]
    have h₁ : S₁.card = Fintype.card I := by simp [S₁, Finset.card_powersetCard]
    have h₂ : S₂.card = (Fintype.card I).choose 2 := by simp [S₂, Finset.card_powersetCard]
    omega
  have hs : V₃.card + V₂.card = D.card := Finset.card_filter_add_card_filter_not _
  have hzt := card_zeroTriples_le f q hq
  change 6 * D.card ≤
    (fiber f 0).card ^ 3 + 2 * (Fintype.card I ^ 2 * q) +
        6 * (1 + Fintype.card I + (Fintype.card I).choose 2)
  omega


private def ofSupport [DecidableEq I] (S : Finset I) (i : I) : ZMod 2 :=
  if i ∈ S then 1 else 0

private theorem support_ofSupport [DecidableEq I] (S : Finset I) :
    supportFinset (ofSupport S) = S := by
  ext i
  by_cases hi : i ∈ S <;> simp [supportFinset, ofSupport, hi]

/-- The size of the full weight-at-most-three ball, including zero. -/
theorem card_hamming_ball_three [DecidableEq I] :
    (ballOn (I := I) 3).card =
      1 + Fintype.card I + (Fintype.card I).choose 2 + (Fintype.card I).choose 3 := by
  let n := Fintype.card I
  let B := ballOn (I := I) 3
  let sz (x : I → ZMod 2) := (supportFinset x).card
  have hmap : Set.MapsTo sz ↑B ↑(Finset.range 4) := by
    intro x hx
    have hx' : sz x ≤ 3 := (Finset.mem_filter.mp hx).2
    exact Finset.mem_range.mpr (by omega)
  have hall := Finset.card_eq_sum_card_fiberwise hmap
  have he (j : ℕ) (hj : j ∈ Finset.range 4) :
      (B.filter fun x => sz x = j).card = n.choose j := by
    have hu : (B.filter fun x => sz x = j).image supportFinset =
        (Finset.univ : Finset I).powersetCard j := by
      ext S
      constructor
      · intro hm
        obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hm
        exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,(Finset.mem_filter.mp hx).2⟩
      · intro hm
        have hc := (Finset.mem_powersetCard.mp hm).2
        apply Finset.mem_image.mpr
        refine ⟨ofSupport S, Finset.mem_filter.mpr ⟨?_,?_⟩, support_ofSupport S⟩
        · apply Finset.mem_filter.mpr
          refine ⟨Finset.mem_univ _, ?_⟩
          rw [support_ofSupport, hc]
          have hj' := Finset.mem_range.mp hj
          omega
        · simp [sz, support_ofSupport, hc]
    have hx := congrArg Finset.card hu
    rw [Finset.card_image_of_injective _ supportFinset_injective,
      Finset.card_powersetCard, Finset.card_univ] at hx
    exact hx
  rw [hall, Finset.sum_congr rfl he]
  simp [n, Finset.sum_range_succ]

private theorem six_mul_choose123 (n : ℕ) :
    6 * (1 + n + n.choose 2 + n.choose 3) = n ^ 3 + 5*n + 6 := by
  rcases n with _ | n
  · norm_num [Nat.choose]
  rcases n with _ | n
  · norm_num [Nat.choose]
  change 6 * (1 + (n+2) + (n+2).choose 2 + (n+2).choose 3) =
      (n+2) ^ 3 + 5*(n+2) + 6
  have h2 := Nat.descFactorial_eq_factorial_mul_choose (n+2) 2
  have h3 := Nat.descFactorial_eq_factorial_mul_choose (n+2) 3
  have h₁ : n+2-1 = n+1 := by omega
  norm_num [Nat.descFactorial_succ, Nat.factorial, h₁] at h2 h3
  nlinarith [h2,h3]

/-- Exact cubic denominator for the uniform weight-at-most-three model. -/
theorem six_mul_card_hamming_ball_three [DecidableEq I] :
    6 * (ballOn (I := I) 3).card = Fintype.card I ^ 3 + 5 * Fintype.card I + 6 := by
  rw [card_hamming_ball_three, six_mul_choose123]


/-- Normalized conditional-dependence estimate for the full weight≤3 ball.
The error term is the size of the lower-weight shells, divided by n³/6. -/
theorem hamming_ball_three_dependence_le [DecidableEq I]
    (W : Submodule (ZMod 2) (I → ZMod 2)) (q : ℕ)
    (hn : 0 < Fintype.card I)
    (hq : ∀ g, g ≠ 0 → (fiber (fun i => W.mkQ (coord i)) g).card ≤ q) :
    let n : ℝ := Fintype.card I
    let N : ℝ := (ballOn (I := I) 3).card
    let D : ℝ := ((ballOn (I := I) 3).filter fun x => x ∈ W).card
    let F : ℝ := (fiber (fun i => W.mkQ (coord i)) 0).card
    D / N ≤ (F / n) ^ 3 + 2 * (q / n) +
      (6 * ((1 + Fintype.card I + (Fintype.card I).choose 2 : ℕ) : ℝ)) / n ^ 3 := by
  dsimp only
  let n : ℝ := Fintype.card I
  let N : ℝ := (ballOn (I := I) 3).card
  let D : ℝ := ((ballOn (I := I) 3).filter fun x => x ∈ W).card
  let F : ℝ := (fiber (fun i => W.mkQ (coord i)) 0).card
  let E : ℝ := 6 * ((1 + Fintype.card I + (Fintype.card I).choose 2 : ℕ) : ℝ)
  have hn' : 0 < n := Nat.cast_pos.mpr hn
  have hden : 6 * N = n^3 + 5*n + 6 := by
    dsimp only [N,n]
    exact_mod_cast six_mul_card_hamming_ball_three (I := I)
  have hd : n^3 ≤ 6*N := by nlinarith
  have hN : 0 < N := by nlinarith [pow_pos hn' (3:ℕ)]
  have hb : 6*D ≤ F^3 + 2*(n^2 * q) + E := by
    dsimp only [D,F,E,n]
    exact_mod_cast hamming_ball_three_dependence_numerator W q hq
  change D / N ≤ (F/n)^3 + 2*(q/n) + E/n^3
  calc
    _ = (6*D)/(6*N) := by ring
    _ ≤ (F^3 + 2*(n^2*q) + E)/(6*N) :=
      div_le_div_of_nonneg_right hb (by positivity)
    _ ≤ (F^3 + 2*(n^2*q) + E)/n^3 := by
      apply div_le_div_of_nonneg_left _ (pow_pos hn' _) hd
      dsimp only [F,E,n]
      positivity
    _ = _ := by field_simp


omit [Fintype I] in
private theorem add_self_bin (x : I → ZMod 2) : x + x = 0 := by
  funext i
  change x i + x i = 0
  rw [← two_mul, show (2 : ZMod 2) = 0 by decide, zero_mul]

omit [Fintype I] in
private theorem in_span_after_triple {W U : Submodule (ZMod 2) (I → ZMod 2)}
    (hWU : W ≤ U) {a b c x : I → ZMod 2}
    (hab : a+b ∈ W) (hac : a+c ∈ W) (hax : a+x ∈ W)
    (hRow : a+b+c ∈ U) : x ∈ U := by
  have hbc : b+c ∈ W := by
    have hh := W.add_mem hab hac
    have he : (a+b)+(a+c) = b+c := by
      calc
        _ = (a+a)+(b+c) := by abel
        _ = _ := by rw [add_self_bin, zero_add]
    rwa [he] at hh
  have ha : a ∈ U := by
    have hh := U.add_mem hRow (hWU hbc)
    have he : (a+b+c)+(b+c) = a := by
      calc
        _ = a+((b+c)+(b+c)) := by abel
        _ = _ := by rw [add_self_bin, add_zero]
    rwa [he] at hh
  have hh := U.add_mem ha (hWU hax)
  have he : a+(a+x)=x := by rw [← add_assoc, add_self_bin, zero_add]
  rwa [he] at hh

private def recovered [DecidableEq I] (W : Submodule (ZMod 2) (I → ZMod 2)) :
    Finset I := Finset.univ.filter fun i => coord i ∈ W

/-- Conditional expected recovery growth for a single step counts all
three-element supports taken from the same nonzero quotient class. This is
the exact finite numerator, prior to division by n times the size of the ball. -/
theorem class_capture_growth_numerator [DecidableEq I]
    (W : Submodule (ZMod 2) (I → ZMod 2)) (C : Finset I)
    (hnew : ∀ i ∈ C, coord i ∉ W)
    (hsame : ∀ i ∈ C, ∀ j ∈ C, coord i + coord j ∈ W) :
    C.card * C.card.choose 3 ≤
      ∑ x ∈ ballOn (I := I) 3,
        ((recovered (W ⊔ Submodule.span (ZMod 2) {x})).card - (recovered W).card) := by
  let A := C.powersetCard 3
  let V := A.image ofSupport
  let B := ballOn (I := I) 3
  let U (x : I → ZMod 2) := W ⊔ Submodule.span (ZMod 2) {x}
  let gain (x : I → ZMod 2) := (recovered (U x)).card - (recovered W).card
  have hV : V ⊆ B := by
    intro x hx
    obtain ⟨S,hS,rfl⟩ := Finset.mem_image.mp hx
    have hc := (Finset.mem_powersetCard.mp hS).2
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    rw [support_ofSupport, hc]
  have hgain (x : I → ZMod 2) (hx : x ∈ V) : C.card ≤ gain x := by
    obtain ⟨S,hS,rfl⟩ := Finset.mem_image.mp hx
    have hSC := (Finset.mem_powersetCard.mp hS).1
    obtain ⟨a,b,c,hab,hac,hbc,rfl⟩ :=
      Finset.card_eq_three.mp (Finset.mem_powersetCard.mp hS).2
    have hca : a ∈ C := hSC (by simp)
    have hcb : b ∈ C := hSC (by simp)
    have hcc : c ∈ C := hSC (by simp)
    have hsub : W ≤ U (ofSupport {a,b,c}) := le_sup_left
    have hrow : coord a + coord b + coord c ∈ U (ofSupport {a,b,c}) := by
      have hh := sum_support_coord (ofSupport {a,b,c})
      rw [support_ofSupport, Finset.sum_insert (by simp [hab,hac]),
        Finset.sum_insert (by simp [hbc]), Finset.sum_singleton, ← add_assoc] at hh
      rw [hh]
      exact Submodule.mem_sup_right (Submodule.subset_span (by simp))
    have hrec : C ∪ recovered W ⊆ recovered (U (ofSupport {a,b,c})) := by
      intro i hi
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      rcases Finset.mem_union.mp hi with hCi | hRi
      · exact in_span_after_triple hsub (hsame a hca b hcb) (hsame a hca c hcc)
          (hsame a hca i hCi) hrow
      · exact hsub (Finset.mem_filter.mp hRi).2
    have hdis : Disjoint C (recovered W) := by
      apply Finset.disjoint_left.mpr
      intro i hi hi'
      exact hnew i hi (Finset.mem_filter.mp hi').2
    have hc := Finset.card_le_card hrec
    rw [Finset.card_union_of_disjoint hdis] at hc
    dsimp only [gain]
    omega
  have hVC : V.card = C.card.choose 3 := by
    have hinj : Function.Injective (ofSupport (I := I)) := by
      intro a b h
      simpa only [support_ofSupport] using congrArg supportFinset h
    exact (Finset.card_image_of_injective _ hinj).trans (Finset.card_powersetCard ..)
  change _ ≤ ∑ x ∈ B, gain x
  calc
    _ = ∑ _x ∈ V, C.card := by simp [hVC, Nat.mul_comm]
    _ ≤ ∑ x ∈ V, gain x := Finset.sum_le_sum hgain
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hV (by intros; omega)


/-- The cubic combinatorial factor needed to turn the exact capture count into
a fourth-moment budget. Valid uniformly, including classes of cardinality < 3. -/
theorem cube_tsub_two_le_six_choose_three (m : ℕ) :
    (m - 2)^3 ≤ 6*m.choose 3 := by
  rcases m with _ | m
  · simp
  rcases m with _ | m
  · simp
  change (m+2-2)^3 ≤ 6*(m+2).choose 3
  have hh := Nat.descFactorial_eq_factorial_mul_choose (m+2) 3
  have hx : m+2-1 = m+1 := by omega
  norm_num [Nat.descFactorial_succ, Nat.factorial, hx] at hh
  rw [← hh]
  have h₁ : m ^ 2 ≤ (m+2)*(m+1) :=
    by
      rw [pow_two]
      exact Nat.mul_le_mul (by omega) (by omega)
  simpa [pow_succ, mul_comm] using Nat.mul_le_mul_left m h₁


/-- Unnormalized fourth-moment bound for one step in the actual draw model. -/
theorem class_capture_fourth_numerator [DecidableEq I]
    (W : Submodule (ZMod 2) (I → ZMod 2)) (C : Finset I)
    (hnew : ∀ i ∈ C, coord i ∉ W)
    (hsame : ∀ i ∈ C, ∀ j ∈ C, coord i + coord j ∈ W) :
    C.card * (C.card - 2)^3 ≤
      6 * ∑ x ∈ ballOn (I := I) 3,
        ((recovered (W ⊔ Submodule.span (ZMod 2) {x})).card - (recovered W).card) := by
  calc
    _ ≤ C.card * (6*C.card.choose 3) :=
      Nat.mul_le_mul_left _ (cube_tsub_two_le_six_choose_three _)
    _ = 6*(C.card*C.card.choose 3) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (class_capture_growth_numerator W C hnew hsame)


/-- Choose a largest nonzero quotient class (or the empty set when all
coordinates are already recovered). This same class supplies both one-step
upper-model inequalities. -/
theorem exists_largest_nonzero_class [DecidableEq I]
    (W : Submodule (ZMod 2) (I → ZMod 2)) :
    ∃ C : Finset I,
      (∀ i ∈ C, coord i ∉ W) ∧
      (∀ i ∈ C, ∀ j ∈ C, coord i + coord j ∈ W) ∧
      (∀ g, g ≠ 0 → (fiber (fun i => W.mkQ (coord i)) g).card ≤ C.card) := by
  let f : I → ((I → ZMod 2) ⧸ W) := fun i => W.mkQ (coord i)
  let S := Finset.univ.filter fun i => f i ≠ 0
  by_cases hn : S.Nonempty
  · obtain ⟨a,ha,hmax⟩ := Finset.exists_max_image S (fun i => (fiber f (f i)).card) hn
    have hfa := (Finset.mem_filter.mp ha).2
    refine ⟨fiber f (f a), ?_, ?_, ?_⟩
    · intro i hi hiW
      have hfi := (Finset.mem_filter.mp hi).2
      have hz : f i = 0 := (Submodule.Quotient.mk_eq_zero W).2 hiW
      exact hfa (hfi.symm.trans hz)
    · intro i hi j hj
      have h₁ := (Finset.mem_filter.mp hi).2
      have h₂ := (Finset.mem_filter.mp hj).2
      apply (Submodule.Quotient.mk_eq_zero W).1
      change W.mkQ (coord i + coord j) = 0
      rw [map_add]
      change f i + f j = 0
      rw [h₂.trans h₁.symm]
      change W.mkQ (coord i) + W.mkQ (coord i) = 0
      rw [← map_add, add_self_bin, map_zero]
    · intro g hg
      by_cases hG : (fiber f g).Nonempty
      · obtain ⟨i,hi⟩ := hG
        have hgi := (Finset.mem_filter.mp hi).2
        have hiS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hgi ▸ hg⟩
        simpa only [hgi] using hmax i hiS
      · have hE : fiber f g = ∅ := Finset.nonempty_iff_ne_empty.not.mp hG |> not_not.mp
        change (fiber f g).card ≤ (fiber f (f a)).card
        simp [hE]
  · refine ⟨∅, by simp, by simp, ?_⟩
    intro g hg
    have hE : fiber f g = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro i hi
      have hgi := (Finset.mem_filter.mp hi).2
      have hiS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hgi ▸ hg⟩
      exact hn ⟨i,hiS⟩
    change (fiber f g).card ≤ 0
    simp [hE]


/-! Finite iid trajectory averages for rank and recovery. -/

private def avgRows {V : Type*} (B : Finset V) (t : ℕ)
    (f : (Fin t → ↥B) → ℝ) : ℝ :=
  (∑ x, f x) / (B.card : ℝ)^t

private def avgNext {V : Type*} (B : Finset V) (f : ↥B → ℝ) : ℝ :=
  (∑ x, f x) / B.card

private theorem avgRows_mono {V : Type*} (B : Finset V) (t : ℕ)
    {f g : (Fin t → ↥B) → ℝ} (h : ∀ x, f x ≤ g x) :
    avgRows B t f ≤ avgRows B t g := by
  unfold avgRows
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ => h x) (by positivity)

private theorem avgRows_add {V : Type*} (B : Finset V) (t : ℕ)
    (f g : (Fin t → ↥B) → ℝ) :
    avgRows B t (fun x => f x + g x) = avgRows B t f + avgRows B t g := by
  simp only [avgRows, Finset.sum_add_distrib, add_div]

private theorem avgRows_sub {V : Type*} (B : Finset V) (t : ℕ)
    (f g : (Fin t → ↥B) → ℝ) :
    avgRows B t (fun x => f x - g x) = avgRows B t f - avgRows B t g := by
  simp only [avgRows, Finset.sum_sub_distrib, sub_div]

private theorem avgRows_const {V : Type*} (B : Finset V) (hB : B.Nonempty)
    (t : ℕ) (c : ℝ) : avgRows B t (fun _ => c) = c := by
  have hN : (B.card : ℝ) ≠ 0 := by exact_mod_cast hB.card_pos.ne'
  unfold avgRows
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
  rw [nsmul_eq_mul]
  simp only [Nat.cast_pow]
  field_simp

private theorem avgNext_const {V : Type*} (B : Finset V) (hB : B.Nonempty)
    (c : ℝ) : avgNext B (fun _ => c) = c := by
  have hN : (B.card : ℝ) ≠ 0 := by exact_mod_cast hB.card_pos.ne'
  unfold avgNext
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
  field_simp

private theorem avgNext_add {V : Type*} (B : Finset V) (f g : ↥B → ℝ) :
    avgNext B (fun x => f x + g x) = avgNext B f + avgNext B g := by
  simp only [avgNext, Finset.sum_add_distrib, add_div]

private theorem avgRows_succ {V : Type*} (B : Finset V) (t : ℕ)
    (f : (Fin (t + 1) → ↥B) → ℝ) :
    avgRows B (t+1) f = avgRows B t (fun ys => avgNext B (fun x => f (Fin.cons x ys))) := by
  let e := Fin.consEquiv (fun _ : Fin (t+1) => ↥B)
  have he : (∑ p : ↥B × (Fin t → ↥B), f (Fin.cons p.1 p.2)) =
      ∑ xs : Fin (t+1) → ↥B, f xs := Equiv.sum_comp e f
  rw [Fintype.sum_prod_type, Finset.sum_comm] at he
  unfold avgRows avgNext
  rw [← he, ← Finset.sum_div, pow_succ, div_div]
  ring

private def rowSpan {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {B : Finset V} {t : ℕ} (xs : Fin t → ↥B) : Submodule K V :=
  Submodule.span K (Set.range fun i => (xs i).val)

private theorem rowSpan_cons {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {B : Finset V} {t : ℕ} (x : ↥B) (xs : Fin t → ↥B) :
    rowSpan (K := K) (Fin.cons x xs) = rowSpan (K := K) xs ⊔ Submodule.span K {x.val} := by
  unfold rowSpan
  rw [← Submodule.span_union]
  congr 1
  ext z
  constructor
  · rintro ⟨i,rfl⟩
    refine Fin.cases ?_ (fun j => ?_) i
    · exact Or.inr (by simp)
    · exact Or.inl ⟨j, by simp⟩
  · rintro (⟨j,rfl⟩ | h)
    · exact ⟨j.succ, by simp⟩
    · have hz : z = x.val := h
      exact ⟨0, by simpa using hz.symm⟩

private def rankMean {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (B : Finset V) (t : ℕ) : ℝ :=
  avgRows B t (fun xs => Module.finrank K (rowSpan (K := K) xs))

private def dependence {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (B : Finset V) (W : Submodule K V) : ℝ :=
  ((B.filter fun x => x ∈ W).card : ℝ) / B.card

private def dependenceMean {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (B : Finset V) (t : ℕ) : ℝ :=
  avgRows B t (fun xs => dependence B (rowSpan (K := K) xs))

/-- Exact expected rank gain for one further uniform independent row. -/
theorem rankMean_succ {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [Module.Finite K V] (B : Finset V) (hB : B.Nonempty) (t : ℕ) :
    rankMean (K := K) B (t+1) - rankMean (K := K) B t =
      1 - dependenceMean (K := K) B t := by
  have hN : (0 : ℝ) < B.card := Nat.cast_pos.mpr hB.card_pos
  have hmodel (W : Submodule K V) :
      avgNext B (fun x => (Module.finrank K (W ⊔ Submodule.span K {x.val} : Submodule K V) : ℝ)) =
        Module.finrank K W + (1 - dependence B W) := by
    have hpoint (x : ↥B) :
        (Module.finrank K (W ⊔ Submodule.span K {x.val} : Submodule K V) : ℝ) =
          Module.finrank K W + (if x.val ∈ W then 0 else 1) := by
      by_cases hx : x.val ∈ W
      · have hd : Submodule.span K {x.val} ≤ W :=
          Submodule.span_le.mpr (by simpa using hx)
        rw [sup_eq_left.mpr hd]
        simp [hx]
      · rw [Submodule.finrank_sup_span_singleton hx]
        simp [hx]
    simp_rw [hpoint]
    rw [avgNext_add, avgNext_const B hB]
    congr 1
    unfold avgNext dependence
    rw [Finset.sum_coe_sort B (fun x : V => if x ∈ W then (0 : ℝ) else 1)]
    have hcnt := Finset.card_filter_add_card_filter_not (s := B) (fun x => x ∈ W)
    rw [Finset.card_filter (fun x => x ∉ W)] at hcnt
    have hreal := congrArg (fun n : ℕ => (n : ℝ)) hcnt
    simp only [Nat.cast_add, Nat.cast_sum, Nat.cast_ite, Nat.cast_zero, Nat.cast_one, ite_not] at hreal
    apply (div_eq_iff hN.ne').2
    rw [sub_mul, one_mul, div_mul_cancel₀ _ hN.ne']
    linarith [hreal]
  unfold rankMean
  rw [avgRows_succ]
  have hstep :
      (fun ys : Fin t → ↥B => avgNext B (fun x =>
        (Module.finrank K (rowSpan (K := K) (Fin.cons x ys)) : ℝ))) =
      (fun ys : Fin t → ↥B => (Module.finrank K (rowSpan (K := K) ys) : ℝ) +
        (1 - dependence B (rowSpan (K := K) ys))) := by
    funext ys
    calc
      _ = avgNext B (fun x =>
          (Module.finrank K (rowSpan (K := K) ys ⊔ Submodule.span K {x.val} : Submodule K V) : ℝ)) := by
        congr 1
        funext x
        exact congrArg (fun W : Submodule K V => (Module.finrank K W : ℝ))
          (rowSpan_cons (K := K) x ys)
      _ = _ := hmodel _
  rw [hstep]
  rw [avgRows_add, avgRows_sub, avgRows_const B hB]
  unfold dependenceMean
  ring


private theorem avgNext_mono {V : Type*} (B : Finset V)
    {f g : ↥B → ℝ} (h : ∀ x, f x ≤ g x) :
    avgNext B f ≤ avgNext B g := by
  unfold avgNext
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ => h x) (by positivity)

private theorem avgRows_succ_mono {V : Type*} (B : Finset V) (hB : B.Nonempty)
    (t : ℕ) (f : (Fin t → ↥B) → ℝ) (g : (Fin (t+1) → ↥B) → ℝ)
    (h : ∀ (ys : Fin t → ↥B) (x : ↥B), f ys ≤ g (Fin.cons x ys)) :
    avgRows B t f ≤ avgRows B (t+1) g := by
  rw [avgRows_succ]
  apply avgRows_mono
  intro ys
  rw [← avgNext_const B hB (f ys)]
  exact avgNext_mono B (h ys)

private theorem dependence_mono {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (B : Finset V) : Monotone (dependence (K := K) B) := by
  intro W U h
  unfold dependence
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hsub : (B.filter fun x => x ∈ W) ⊆ (B.filter fun x => x ∈ U) := by
    intro x hx
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1, h (Finset.mem_filter.mp hx).2⟩
  exact_mod_cast Finset.card_le_card hsub

theorem dependenceMean_monotone {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (B : Finset V) (hB : B.Nonempty) :
    Monotone (dependenceMean (K := K) B) := by
  apply monotone_nat_of_le_succ
  intro t
  unfold dependenceMean
  apply avgRows_succ_mono B hB
  intro ys x
  apply dependence_mono
  rw [rowSpan_cons]
  exact le_sup_left

private theorem rankMean_zero {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (B : Finset V) : rankMean (K := K) B 0 = 0 := by
  have hz (xs : Fin 0 → ↥B) : rowSpan (K := K) xs = ⊥ := by
    unfold rowSpan
    rw [show Set.range (fun i => (xs i).val) = ∅ by ext y; simp, Submodule.span_empty]
  have hpoint (xs : Fin 0 → ↥B) : Module.finrank K (rowSpan (K := K) xs) = 0 := by
    rw [hz xs]
    simp
  unfold rankMean avgRows
  simp_rw [hpoint, Nat.cast_zero]
  simp

private theorem rankMean_le {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [Module.Finite K V] (B : Finset V) (hB : B.Nonempty) (t : ℕ) :
    rankMean (K := K) B t ≤ Module.finrank K V := by
  unfold rankMean
  rw [← avgRows_const B hB t (Module.finrank K V : ℝ)]
  apply avgRows_mono
  intro xs
  exact_mod_cast Submodule.finrank_le (rowSpan (K := K) xs)

/-- Exact finite rank budget implies the advertised deterministic lower bound
on expected dependence probability for the actual independent draws. -/
theorem dependenceMean_lower {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [Module.Finite K V] (B : Finset V) (hB : B.Nonempty) (t : ℕ) (ht : 0 < t) :
    1 - (Module.finrank K V : ℝ) / t ≤ dependenceMean (K := K) B t := by
  exact rank_budget_dependence_lower (dependenceMean (K := K) B) (rankMean (K := K) B)
    _ _ ht (rankMean_zero B) (rankMean_le B hB t) (rankMean_succ B hB)
    (dependenceMean_monotone B hB)


/-! Actual iid class-budget recurrence. -/
private def maxClass [DecidableEq I] (W : Submodule (ZMod 2) (I → ZMod 2)) : Finset I :=
  Classical.choose (exists_largest_nonzero_class W)

private theorem maxClass_spec [DecidableEq I] (W : Submodule (ZMod 2) (I → ZMod 2)) :
    let C := maxClass W
    (∀ i ∈ C, coord i ∉ W) ∧
      (∀ i ∈ C, ∀ j ∈ C, coord i + coord j ∈ W) ∧
      (∀ g, g ≠ 0 → (fiber (fun i => W.mkQ (coord i)) g).card ≤ C.card) :=
  Classical.choose_spec (exists_largest_nonzero_class W)

private def classCost [DecidableEq I] (W : Submodule (ZMod 2) (I → ZMod 2)) : ℝ :=
  let M := (maxClass W).card
  (M * (M - 2)^3 : ℕ)

private def classCostMean [DecidableEq I] (t : ℕ) : ℝ :=
  avgRows (ballOn (I := I) 3) t (fun xs => classCost (rowSpan (K := ZMod 2) xs))

private def recoveredMean [DecidableEq I] (B : Finset (I → ZMod 2)) (t : ℕ) : ℝ :=
  avgRows B t (fun xs => (recovered (rowSpan (K := ZMod 2) xs)).card)

private theorem ballOn_nonempty [DecidableEq I] (k : ℕ) :
    (ballOn (I := I) k).Nonempty := by
  refine ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩⟩
  simp [supportFinset]

private theorem card_recovered_mono [DecidableEq I]
    {W U : Submodule (ZMod 2) (I → ZMod 2)} (h : W ≤ U) :
    (recovered W).card ≤ (recovered U).card := by
  apply Finset.card_le_card
  intro i hi
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h (Finset.mem_filter.mp hi).2⟩

private theorem avgNext_sub {V : Type*} (B : Finset V) (f g : ↥B → ℝ) :
    avgNext B (fun x => f x - g x) = avgNext B f - avgNext B g := by
  simp only [avgNext, Finset.sum_sub_distrib, sub_div]

private theorem avgRows_mul {V : Type*} (B : Finset V) (t : ℕ)
    (c : ℝ) (f : (Fin t → ↥B) → ℝ) :
    avgRows B t (fun x => c * f x) = c * avgRows B t f := by
  simp only [avgRows, ← Finset.mul_sum, mul_div_assoc]

/-- Fourth-power class cost is amortized by expected recovery gains in the actual iid model. -/
theorem classCostMean_le_growth [DecidableEq I] (t : ℕ) :
    classCostMean (I := I) t ≤
      (6 * ((ballOn (I := I) 3).card : ℝ)) *
        (recoveredMean (ballOn (I := I) 3) (t+1) - recoveredMean (ballOn (I := I) 3) t) := by
  let B := ballOn (I := I) 3
  have hB : B.Nonempty := ballOn_nonempty 3
  have hN : (0 : ℝ) < B.card := Nat.cast_pos.mpr hB.card_pos
  have hpoint (W : Submodule (ZMod 2) (I → ZMod 2)) :
      classCost W ≤ (6*(B.card : ℝ)) *
        (avgNext B (fun x => (recovered (W ⊔ Submodule.span (ZMod 2) {x.val})).card) -
          (recovered W).card) := by
    obtain ⟨ha,hb,_⟩ := maxClass_spec W
    have hm := class_capture_fourth_numerator W (maxClass W) ha hb
    have hgain :
        (∑ x ∈ B, (((recovered (W ⊔ Submodule.span (ZMod 2) {x})).card -
            (recovered W).card : ℕ) : ℝ)) =
        (∑ x ∈ B, (((recovered (W ⊔ Submodule.span (ZMod 2) {x})).card : ℝ) -
            (recovered W).card)) := by
      apply Finset.sum_congr rfl
      intro x _
      rw [Nat.cast_sub (card_recovered_mono (show W ≤ W ⊔ Submodule.span (ZMod 2) {x} from le_sup_left))]
    have H : classCost W ≤ 6 *
        (∑ x ∈ B, (((recovered (W ⊔ Submodule.span (ZMod 2) {x})).card : ℝ) -
            (recovered W).card)) := by
      rw [← hgain]
      dsimp only [classCost, B]
      exact_mod_cast hm
    calc
      _ ≤ _ := H
      _ = _ := by
        rw [← Finset.sum_coe_sort B (fun x : I → ZMod 2 =>
          ((recovered (W ⊔ Submodule.span (ZMod 2) {x})).card : ℝ) - (recovered W).card)]
        have hs :
            avgNext B (fun x => ((recovered (W ⊔ Submodule.span (ZMod 2) {x.val})).card : ℝ) -
                (recovered W).card) =
              avgNext B (fun x => (recovered (W ⊔ Submodule.span (ZMod 2) {x.val})).card) -
                (recovered W).card := by
          rw [avgNext_sub, avgNext_const B hB]
        rw [← hs]
        unfold avgNext
        field_simp
  change avgRows B t _ ≤ _
  unfold recoveredMean
  rw [avgRows_succ]
  rw [← avgRows_sub, ← avgRows_mul]
  apply avgRows_mono
  intro xs
  have he :
      (fun x : ↥B => ((recovered (rowSpan (K := ZMod 2) (Fin.cons x xs))).card : ℝ)) =
      (fun x : ↥B =>
        ((recovered (rowSpan (K := ZMod 2) xs ⊔ Submodule.span (ZMod 2) {x.val})).card : ℝ)) := by
    funext x
    rw [rowSpan_cons]
  rw [he]
  exact hpoint _


private theorem recoveredMean_bounds [DecidableEq I]
    (B : Finset (I → ZMod 2)) (hB : B.Nonempty) (t : ℕ) :
    0 ≤ recoveredMean B t ∧ recoveredMean B t ≤ Fintype.card I := by
  unfold recoveredMean
  constructor
  · rw [← avgRows_const B hB t (0 : ℝ)]
    exact avgRows_mono B t fun _ => by positivity
  · rw [← avgRows_const B hB t (Fintype.card I : ℝ)]
    apply avgRows_mono
    intro x
    exact_mod_cast Finset.card_le_univ (recovered (rowSpan (K := ZMod 2) x))

/-- The fourth-power quotient-class cost summed over the actual iid trajectory
is bounded uniformly in the horizon. -/
theorem classCostMean_total_budget [DecidableEq I] (T : ℕ) :
    ∑ t ∈ Finset.range T, classCostMean (I := I) t ≤
      6 * ((ballOn (I := I) 3).card : ℝ) * Fintype.card I := by
  let B := ballOn (I := I) 3
  have hB : B.Nonempty := ballOn_nonempty 3
  change _ ≤ 6 * (B.card : ℝ) * Fintype.card I
  calc
    _ ≤ ∑ t ∈ Finset.range T, (6 * (B.card : ℝ)) *
        (recoveredMean B (t+1) - recoveredMean B t) :=
      Finset.sum_le_sum fun t _ => classCostMean_le_growth (I := I) t
    _ = 6 * (B.card : ℝ) * (recoveredMean B T - recoveredMean B 0) := by
      rw [← Finset.mul_sum]
      congr 1
      calc
        _ = ∑ t ∈ Finset.range T, (-recoveredMean B t - (-recoveredMean B (t+1))) := by
          apply Finset.sum_congr rfl
          intro t _
          ring
        _ = _ := by rw [Finset.sum_range_sub']; ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      linarith [(recoveredMean_bounds B hB 0).1, (recoveredMean_bounds B hB T).2]


private def classFrac [DecidableEq I] (W : Submodule (ZMod 2) (I → ZMod 2)) : ℝ :=
  ((maxClass W).card : ℝ) / Fintype.card I

private def classFracMean [DecidableEq I] (t : ℕ) : ℝ :=
  avgRows (ballOn (I := I) 3) t (fun xs => classFrac (rowSpan (K := ZMod 2) xs))

private theorem fraction_class_threshold (M n : ℕ) (hn : 0 < n) {δ : ℝ}
    (hδ : 0 < δ) :
    (M : ℝ)/n ≤ 2/n + δ +
      ((n : ℝ)^4 * δ^3)⁻¹ * ((M*(M-2)^3 : ℕ) : ℝ) := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let q : ℝ := (M : ℝ)/n
  let d : ℝ := 2/n
  have hcut :
      max 0 (q-d) = ((M-2 : ℕ) : ℝ)/n := by
    dsimp only [q,d]
    rw [← sub_div]
    by_cases hm : 2 ≤ M
    · rw [Nat.cast_sub hm, Nat.cast_ofNat, max_eq_right]
      exact div_nonneg (sub_nonneg.mpr (by exact_mod_cast hm)) hn'.le
    · have hm' : M ≤ 2 := by omega
      rw [Nat.sub_eq_zero_of_le hm', Nat.cast_zero, zero_div]
      exact max_eq_left (div_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.mpr (by exact_mod_cast hm')) hn'.le)
  have hpoint :
      q ≤ d + δ + q * max 0 (q-d)^3 / δ^3 := by
    have hp := sum_nonzero_class_le ({()} : Finset Unit) (fun _ => q) d δ
        (q * max 0 (q-d)^3) (by dsimp [d]; positivity) hδ (by simp)
    simpa using hp
  rw [hcut] at hpoint
  have hterm : q * (((M-2 : ℕ) : ℝ)/n)^3 / δ^3 =
      ((n : ℝ)^4 * δ^3)⁻¹ * ((M*(M-2)^3 : ℕ) : ℝ) := by
    dsimp only [q]
    simp only [Nat.cast_mul, Nat.cast_pow]
    field_simp
  rw [hterm] at hpoint
  exact hpoint

/-- Finite first-moment time-average bound for the largest nonzero class.
This is for the actual iid weight-at-most-three draw model. -/
theorem classFracMean_total_le [DecidableEq I] (hn : 0 < Fintype.card I)
    (T : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∑ t ∈ Finset.range T, classFracMean (I := I) t ≤
      T * (2/(Fintype.card I : ℝ) + δ) +
        (((Fintype.card I : ℝ))^4 * δ^3)⁻¹ *
          (6 * ((ballOn (I := I) 3).card : ℝ) * Fintype.card I) := by
  let B := ballOn (I := I) 3
  let n : ℝ := Fintype.card I
  let c : ℝ := (n^4 * δ^3)⁻¹
  have hB : B.Nonempty := ballOn_nonempty 3
  have hc : 0 ≤ c := by dsimp [c,n]; positivity
  have hstep (t : ℕ) : classFracMean (I := I) t ≤
      2/n + δ + c * classCostMean (I := I) t := by
    unfold classFracMean classCostMean
    rw [← avgRows_mul, ← avgRows_const B hB t (2/n+δ), ← avgRows_add]
    apply avgRows_mono
    intro xs
    exact fraction_class_threshold (maxClass (rowSpan (K := ZMod 2) xs)).card _ hn hδ
  change _ ≤ T * (2/n+δ) + c * (6*(B.card : ℝ)*n)
  calc
    _ ≤ ∑ t ∈ Finset.range T, (2/n+δ + c * classCostMean (I := I) t) :=
      Finset.sum_le_sum fun t _ => hstep t
    _ = T * (2/n+δ) + c * ∑ t ∈ Finset.range T, classCostMean (I := I) t := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        ← Finset.mul_sum]
    _ ≤ _ := add_le_add_right (mul_le_mul_of_nonneg_left (classCostMean_total_budget T) hc) _


private def recoveredFrac [DecidableEq I] (W : Submodule (ZMod 2) (I → ZMod 2)) : ℝ :=
  ((recovered W).card : ℝ) / Fintype.card I

private def recoveredFracMean [DecidableEq I] (t : ℕ) : ℝ :=
  avgRows (ballOn (I := I) 3) t (fun xs => recoveredFrac (rowSpan (K := ZMod 2) xs))

private def shellError (n : ℕ) : ℝ :=
  (6 * ((1 + n + n.choose 2 : ℕ) : ℝ)) / (n : ℝ)^3

private theorem zero_fiber_eq_recovered [DecidableEq I]
    (W : Submodule (ZMod 2) (I → ZMod 2)) :
    fiber (fun i => W.mkQ (coord i)) 0 = recovered W := by
  ext i
  simp only [fiber, recovered, Finset.mem_filter, Finset.mem_univ, true_and,
    Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]

private theorem recoveredFrac_bounds [DecidableEq I]
    (W : Submodule (ZMod 2) (I → ZMod 2)) :
    0 ≤ recoveredFrac W ∧ recoveredFrac W ≤ 1 := by
  unfold recoveredFrac
  constructor
  · positivity
  · by_cases hn : 0 < Fintype.card I
    · apply (div_le_iff₀ (Nat.cast_pos.mpr hn)).2
      rw [one_mul]
      exact_mod_cast Finset.card_le_univ (recovered W)
    · have hz : Fintype.card I = 0 := by omega
      simp [hz]

/-- Recovery mean is monotone along actual iid draws. -/
theorem recoveredFracMean_monotone [DecidableEq I] :
    Monotone (recoveredFracMean (I := I)) := by
  apply monotone_nat_of_le_succ
  intro t
  unfold recoveredFracMean
  apply avgRows_succ_mono _ (ballOn_nonempty 3)
  intro xs x
  rw [rowSpan_cons]
  unfold recoveredFrac
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast card_recovered_mono (show rowSpan (K := ZMod 2) xs ≤
    rowSpan (K := ZMod 2) xs ⊔ Submodule.span (ZMod 2) {x.val} from le_sup_left)

/-- Expected dependence is bounded above by expected recovery plus the
averaged nonzero-class and shell errors. -/
theorem dependenceMean_le_recovered_error [DecidableEq I]
    (hn : 0 < Fintype.card I) (t : ℕ) :
    dependenceMean (K := ZMod 2) (ballOn (I := I) 3) t ≤
      recoveredFracMean (I := I) t + 2 * classFracMean (I := I) t +
        shellError (Fintype.card I) := by
  let B := ballOn (I := I) 3
  have hB : B.Nonempty := ballOn_nonempty 3
  unfold dependenceMean recoveredFracMean classFracMean
  rw [← avgRows_mul, ← avgRows_const B hB t (shellError (Fintype.card I)), ← avgRows_add,
    ← avgRows_add]
  apply avgRows_mono
  intro xs
  let W := rowSpan (K := ZMod 2) xs
  have hstep := hamming_ball_three_dependence_le W (maxClass W).card hn (maxClass_spec W).2.2
  dsimp only at hstep
  rw [zero_fiber_eq_recovered W] at hstep
  have hp := recoveredFrac_bounds W
  have hcube : recoveredFrac W ^ 3 ≤ recoveredFrac W := by
    nlinarith [mul_nonneg (sq_nonneg (recoveredFrac W)) (sub_nonneg.mpr hp.2),
      mul_nonneg hp.1 (sub_nonneg.mpr hp.2)]
  change dependence B W ≤ recoveredFrac W + 2*classFrac W + shellError _
  change dependence B W ≤ recoveredFrac W ^ 3 + 2*classFrac W + shellError _ at hstep
  linarith


private theorem classFracMean_nonneg [DecidableEq I] (t : ℕ) :
    0 ≤ classFracMean (I := I) t := by
  unfold classFracMean
  rw [← avgRows_const (ballOn (I := I) 3) (ballOn_nonempty 3) t (0 : ℝ)]
  exact avgRows_mono _ _ (fun xs => by unfold classFrac; positivity)

private theorem finrank_binary_pi :
    Module.finrank (ZMod 2) (I → ZMod 2) = Fintype.card I := by simp

/-- Finite lower bound on the expected number of recovered coordinates at the
end of an independent 8n-row block, expressed in terms of the total class cost. -/
theorem recoveredFracMean_block_raw [DecidableEq I] (hn : 0 < Fintype.card I) :
    let n := Fintype.card I
    (4*(n : ℝ)) * (3/4 - recoveredFracMean (I := I) (8*n) - shellError n) ≤
      2 * ∑ t ∈ Finset.range (8*n), classFracMean (I := I) t := by
  dsimp only
  let n := Fintype.card I
  let B := ballOn (I := I) 3
  let J := Finset.Ico (4*n) (8*n)
  let c := (3/4 : ℝ) - recoveredFracMean (I := I) (8*n) - shellError n
  have hstep (t : ℕ) (ht : t ∈ J) : c ≤ 2*classFracMean (I := I) t := by
    obtain ⟨htl,htu⟩ := Finset.mem_Ico.mp ht
    have ht' : 0 < t := by omega
    have hr := dependenceMean_lower (K := ZMod 2) B (ballOn_nonempty 3) t ht'
    rw [finrank_binary_pi] at hr
    have hratio : (n : ℝ)/t ≤ 1/4 := by
      apply (div_le_iff₀ (Nat.cast_pos.mpr ht')).2
      have htl' : (4 : ℝ)*n ≤ t := by exact_mod_cast htl
      linarith
    have hd := dependenceMean_le_recovered_error (I := I) hn t
    have hp := recoveredFracMean_monotone (I := I) htu.le
    change (3/4 : ℝ) - recoveredFracMean (I := I) (8*n) - shellError n ≤ _
    change 1 - (n : ℝ)/t ≤ dependenceMean (K := ZMod 2) B t at hr
    change dependenceMean (K := ZMod 2) B t ≤ _ + _ + shellError n at hd
    linarith
  have hJ : J.card = 4*n := by
    simp only [J, Nat.card_Ico]
    omega
  have hsub : J ⊆ Finset.range (8*n) := by
    intro t ht
    exact Finset.mem_range.mpr (Finset.mem_Ico.mp ht).2
  change (4*(n : ℝ))*c ≤ _
  calc
    _ = ∑ _ ∈ J, c := by rw [Finset.sum_const, hJ, nsmul_eq_mul]; push_cast; ring
    _ ≤ ∑ t ∈ J, 2*classFracMean (I := I) t := Finset.sum_le_sum hstep
    _ ≤ ∑ t ∈ Finset.range (8*n), 2*classFracMean (I := I) t :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun t _ _ => mul_nonneg (by norm_num) (classFracMean_nonneg t))
    _ = _ := (Finset.mul_sum ..).symm


private theorem shellError_mul_le (n : ℕ) (hn : 0 < n) :
    (n : ℝ) * shellError n ≤ 18 := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have ht : n.choose 2 ≤ n^2 := by
    rw [Nat.choose_two_right, pow_two]
    exact (Nat.div_le_self _ _).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
  have ht' : ((n.choose 2 : ℕ) : ℝ) ≤ (n:ℝ)^2 := by exact_mod_cast ht
  have hu : (n : ℝ) ≤ (n:ℝ)^2 := by nlinarith
  have h1 : (1 : ℝ) ≤ (n:ℝ)^2 := hn1.trans hu
  unfold shellError
  push_cast
  field_simp
  nlinarith

/-- At least 70% expected recovery by 8n draws for all sufficiently large n,
with an explicit (deliberately loose) threshold. This certifies the fixed
block probability needed for a dimension-uniform geometric tail. -/
theorem recoveredFracMean_ge_seven_tenths [DecidableEq I]
    (hn : 1000000000000 ≤ Fintype.card I) :
    (7/10 : ℝ) ≤ recoveredFracMean (I := I) (8 * Fintype.card I) := by
  let n := Fintype.card I
  let B := ballOn (I := I) 3
  let P := recoveredFracMean (I := I) (8*n)
  let S := ∑ t ∈ Finset.range (8*n), classFracMean (I := I) t
  have hpos : 0 < n := by dsimp only [n]; omega
  have hn' : (1000000000000 : ℝ) ≤ n := by exact_mod_cast hn
  have hnr : (0 : ℝ) < n := Nat.cast_pos.mpr hpos
  have hlarge : (1 : ℝ) ≤ n := by linarith
  have hraw := recoveredFracMean_block_raw (I := I) hpos
  change (4*(n:ℝ))*(3/4-P-shellError n) ≤ 2*S at hraw
  have hE := shellError_mul_le n hpos
  have hq := classFracMean_total_le (I := I) hpos (8*n)
      (δ := (1/1000 : ℝ)) (by norm_num)
  change S ≤ ((8*n : ℕ) : ℝ)*(2/(n:ℝ)+1/1000) +
    ((n:ℝ)^4*(1/1000 : ℝ)^3)⁻¹ * (6*(B.card : ℝ)*n) at hq
  push_cast at hq
  have hN : 6 * (B.card : ℝ) = (n:ℝ)^3 + 5*n + 6 := by
    dsimp only [B,n]
    exact_mod_cast six_mul_card_hamming_ball_three (I := I)
  have hN' : 6 * (B.card : ℝ) * n ≤ 12 * (n:ℝ)^4 := by
    rw [hN]
    have h2 : (n:ℝ) ≤ (n:ℝ)^3 := by nlinarith [mul_nonneg (sq_nonneg (n:ℝ)) (sub_nonneg.mpr hlarge)]
    have H : (n:ℝ)^3 + 5*n + 6 ≤ 12*(n:ℝ)^3 := by linarith
    nlinarith [mul_le_mul_of_nonneg_right H hnr.le]
  have hc : 0 ≤ ((n:ℝ)^4*(1/1000 : ℝ)^3)⁻¹ := by positivity
  have hq' : S ≤ 16 + (8*(n:ℝ))/1000 + 12000000000 := by
    calc
      _ ≤ _ := hq
      _ ≤ 8*(n:ℝ)*(2/(n:ℝ)+1/1000) +
          ((n:ℝ)^4*(1/1000 : ℝ)^3)⁻¹ * (12 * (n:ℝ)^4) :=
        add_le_add_right (mul_le_mul_of_nonneg_left hN' hc) _
      _ = _ := by field_simp; ring
  have hh : (4*(n:ℝ))*(3/4-P) ≤ 104 + (16*(n:ℝ))/1000 + 24000000000 := by
    nlinarith [hraw, hE, hq']
  have hh' : 104 + (16*(n:ℝ))/1000 + 24000000000 ≤ (4*(n:ℝ))*(1/20) := by
    linarith
  change (7/10 : ℝ) ≤ P
  have hc' : (0 : ℝ) < 4*(n:ℝ) := by positivity
  have hdiv : 3/4 - P ≤ (1/20 : ℝ) :=
    le_of_mul_le_mul_left (hh.trans hh') hc'
  linarith


private def untouched [DecidableEq I] {B : Finset (I → ZMod 2)} {t : ℕ}
    (xs : Fin t → ↥B) : Finset I :=
  Finset.univ.filter fun i => ∀ j, (xs j).val i = 0

private def untouchedFrac [DecidableEq I] {B : Finset (I → ZMod 2)} {t : ℕ}
    (xs : Fin t → ↥B) : ℝ :=
  ((untouched xs).card : ℝ) / Fintype.card I

private def isoGainMean [DecidableEq I] (t : ℕ) : ℝ :=
  avgRows (ballOn (I := I) 3) t (fun xs =>
    recoveredFrac (rowSpan (K := ZMod 2) xs) * untouchedFrac xs)

private theorem untouched_not_recovered [DecidableEq I] {B : Finset (I → ZMod 2)}
    {t : ℕ} {xs : Fin t → ↥B} {i : I} (hi : i ∈ untouched xs) :
    coord i ∉ rowSpan (K := ZMod 2) xs := by
  let W : Submodule (ZMod 2) (I → ZMod 2) :=
    { carrier := {x | x i = 0}
      zero_mem' := rfl
      add_mem' := by
        intro a b ha hb
        change (a+b) i = 0
        rw [Pi.add_apply]
        exact (congrArg₂ (·+·) ha hb).trans (zero_add 0)
      smul_mem' := by
        intro a b hb
        change (a • b) i = 0
        rw [Pi.smul_apply, show b i = 0 from hb, smul_zero] }
  have hspan : rowSpan (K := ZMod 2) xs ≤ W := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact (Finset.mem_filter.mp hi).2 j
  intro h
  have hz : coord i i = 0 := hspan h
  simp [coord] at hz

private theorem fractions_recovered_plus_untouched_le [DecidableEq I]
    {B : Finset (I → ZMod 2)} {t : ℕ} (xs : Fin t → ↥B) :
    recoveredFrac (rowSpan (K := ZMod 2) xs) + untouchedFrac xs ≤ 1 := by
  have hd : Disjoint (recovered (rowSpan (K := ZMod 2) xs)) (untouched xs) := by
    apply Finset.disjoint_left.mpr
    intro i hi hu
    exact untouched_not_recovered hu (Finset.mem_filter.mp hi).2
  have hc := Finset.card_le_univ (recovered (rowSpan (K := ZMod 2) xs) ∪ untouched xs)
  rw [Finset.card_union_of_disjoint hd] at hc
  unfold recoveredFrac untouchedFrac
  rw [← add_div]
  by_cases h : 0 < Fintype.card I
  · apply (div_le_iff₀ (Nat.cast_pos.mpr h)).2
    rw [one_mul]
    exact_mod_cast hc
  · have hz : Fintype.card I = 0 := by omega
    simp [hz]

private theorem isoGainMean_nonnegative [DecidableEq I] (t : ℕ) :
    0 ≤ isoGainMean (I := I) t := by
  unfold isoGainMean
  rw [← avgRows_const (ballOn (I := I) 3) (ballOn_nonempty 3) t (0 : ℝ)]
  apply avgRows_mono
  intro xs
  exact mul_nonneg (recoveredFrac_bounds _).1 (by unfold untouchedFrac; positivity)

/-- Missing coordinates give positive expected savings in recovery versus
dependence, after charging the finite class and shell errors. -/
theorem recovered_minus_dependence_leading_gain [DecidableEq I]
    (hn : 0 < Fintype.card I) (t : ℕ) :
    isoGainMean (I := I) t - 2*classFracMean (I := I) t - shellError (Fintype.card I) ≤
      recoveredFracMean (I := I) t - dependenceMean (K := ZMod 2) (ballOn (I := I) 3) t := by
  let B := ballOn (I := I) 3
  have hB : B.Nonempty := ballOn_nonempty 3
  unfold isoGainMean classFracMean recoveredFracMean dependenceMean
  rw [← avgRows_mul, ← avgRows_const B hB t (shellError (Fintype.card I)), ← avgRows_sub,
    ← avgRows_sub, ← avgRows_sub]
  apply avgRows_mono
  intro xs
  let W := rowSpan (K := ZMod 2) xs
  have hs := hamming_ball_three_dependence_le W (maxClass W).card hn (maxClass_spec W).2.2
  dsimp only at hs
  rw [zero_fiber_eq_recovered W] at hs
  change dependence B W ≤ recoveredFrac W^3 + 2*classFrac W + shellError _ at hs
  have hi := isolated_fraction_contribution (recoveredFrac W) (untouchedFrac xs)
    (recoveredFrac_bounds W).1 (by unfold untouchedFrac; positivity)
    (fractions_recovered_plus_untouched_le xs)
  change recoveredFrac W * untouchedFrac xs - 2*classFrac W - shellError _ ≤
    recoveredFrac W - dependence B W
  linarith

/-- Finite-horizon gap algebra. A positive isolation-times-recovery gain over
a time interval yields a strict saving against n, after finite errors. -/
theorem partial_failure_sum_le_rank_sub_gain [DecidableEq I]
    (hn : 0 < Fintype.card I) (L a b : ℕ) (hb : b ≤ L) (g : ℝ)
    (hg : ∀ t ∈ Finset.Ico a b, g ≤ isoGainMean (I := I) t) :
    ∑ t ∈ Finset.range L, (1 - recoveredFracMean (I := I) t) ≤
      Fintype.card I - (b-a : ℕ) * g + 2 * ∑ t ∈ Finset.range L, classFracMean (I := I) t +
      L * shellError (Fintype.card I) := by
  let B := ballOn (I := I) 3
  let n := Fintype.card I
  let r := rankMean (K := ZMod 2) B
  let s := dependenceMean (K := ZMod 2) B
  let p := recoveredFracMean (I := I)
  let q := classFracMean (I := I)
  let z := isoGainMean (I := I)
  let J := Finset.Ico a b
  have hrank : ∑ t ∈ Finset.range L, (1 - s t) = r L := by
    have hzero : r 0 = 0 := rankMean_zero B
    calc
      _ = ∑ t ∈ Finset.range L, (-r t - (-r (t+1))) := by
        apply Finset.sum_congr rfl
        intro t _
        have h := rankMean_succ (K := ZMod 2) B (ballOn_nonempty 3) t
        change r (t+1) - r t = 1-s t at h
        linarith
      _ = _ := by rw [Finset.sum_range_sub', hzero]; ring
  have hrank' : r L ≤ n := by
    have h := rankMean_le (K := ZMod 2) B (ballOn_nonempty 3) L
    rw [finrank_binary_pi] at h
    exact h
  have hsum := Finset.sum_le_sum (s := Finset.range L)
    (fun t _ => recovered_minus_dependence_leading_gain (I := I) hn t)
  change (∑ t ∈ Finset.range L, (z t - 2*q t - shellError n)) ≤
      ∑ t ∈ Finset.range L, (p t - s t) at hsum
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul] at hsum
  have hs : J ⊆ Finset.range L := by
    intro t ht
    exact Finset.mem_range.mpr ((Finset.mem_Ico.mp ht).2.trans_le hb)
  have hgain : ((b-a : ℕ) : ℝ) * g ≤ ∑ t ∈ Finset.range L, z t := by
    calc
      _ = ∑ _ ∈ J, g := by
        rw [Finset.sum_const, nsmul_eq_mul]
        simp only [J, Nat.card_Ico]
      _ ≤ ∑ t ∈ J, z t := Finset.sum_le_sum hg
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hs (fun t _ _ => isoGainMean_nonnegative t)
  change (∑ t ∈ Finset.range L, (1-p t)) ≤ _
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hrank ⊢
  change _ ≤ (n : ℝ) - _ + 2*(∑ t ∈ Finset.range L, q t) + L*shellError n
  linarith


/-- Aggregate error at a horizon of at most A·n draws. Taking δ fixed and
small, then n large, makes this error an arbitrarily small multiple of n. -/
theorem finite_class_shell_total_error [DecidableEq I]
    (hn : 0 < Fintype.card I) (L A : ℕ) (hL : L ≤ A*Fintype.card I)
    {δ : ℝ} (hδ : 0 < δ) :
    2 * (∑ t ∈ Finset.range L, classFracMean (I := I) t) +
      L * shellError (Fintype.card I) ≤
      22*(A:ℝ) + 2*(A:ℝ)*Fintype.card I*δ + 24/δ^3 := by
  let n := Fintype.card I
  let B := ballOn (I := I) 3
  have hnr : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hL' : (L : ℝ) ≤ (A:ℝ)*n := by exact_mod_cast hL
  have hq := classFracMean_total_le (I := I) hn L hδ
  have he := shellError_mul_le n hn
  have hN : 6 * (B.card : ℝ) = (n:ℝ)^3 + 5*n + 6 := by
    dsimp only [B,n]
    exact_mod_cast six_mul_card_hamming_ball_three (I := I)
  have hN' : 6 * (B.card : ℝ) * n ≤ 12 * (n:ℝ)^4 := by
    rw [hN]
    have h2 : (n:ℝ) ≤ (n:ℝ)^3 := by nlinarith [mul_nonneg (sq_nonneg (n:ℝ)) (sub_nonneg.mpr hn1)]
    have H : (n:ℝ)^3 + 5*n + 6 ≤ 12*(n:ℝ)^3 := by linarith
    nlinarith [mul_le_mul_of_nonneg_right H hnr.le]
  have hB : ((n:ℝ)^4*δ^3)⁻¹*(6*(B.card : ℝ)*n) ≤ 12/δ^3 := by
    calc
      _ ≤ ((n:ℝ)^4*δ^3)⁻¹*(12*(n:ℝ)^4) := mul_le_mul_of_nonneg_left hN' (by positivity)
      _ = _ := by field_simp
  have hq' : ∑ t ∈ Finset.range L, classFracMean (I := I) t ≤
      2*(A:ℝ) + (A:ℝ)*n*δ + 12/δ^3 := by
    calc
      _ ≤ _ := hq
      _ ≤ ((A:ℝ)*n)*(2/(n:ℝ)+δ) + 12/δ^3 :=
        add_le_add (mul_le_mul_of_nonneg_right hL' (by positivity)) hB
      _ = _ := by field_simp
  have he' : (L : ℝ) * shellError n ≤ 18*(A:ℝ) := by
    calc
      _ ≤ ((A:ℝ)*n)*shellError n :=
        mul_le_mul_of_nonneg_right hL' (by unfold shellError; positivity)
      _ = (A:ℝ)*((n:ℝ)*shellError n) := by ring
      _ ≤ _ := by simpa only [mul_comm (18:ℝ)] using mul_le_mul_of_nonneg_left he (by positivity : (0:ℝ) ≤ A)
  change _ + L*shellError n ≤ 22*(A:ℝ) + 2*(A:ℝ)*n*δ + _
  calc
    _ ≤ 2 * (2*(A:ℝ)+(A:ℝ)*n*δ+12/δ^3) + 18*(A:ℝ) :=
      add_le_add (mul_le_mul_of_nonneg_left hq' (by norm_num)) he'
    _ = _ := by ring


/-- An isolation gain g across the n draws in [8n,9n) proves a g/2 saving
in the partial mean at any later linear horizon An, once n makes the
explicit finite error budget smaller than g/2. -/
theorem partial_gap_after_linear_horizon [DecidableEq I]
    (A : ℕ) (hA : 9 ≤ A) (hn : 0 < Fintype.card I)
    (g : ℝ) (hg : 0 < g)
    (hlarge : 22*(A:ℝ)+24/(g/(8*((A:ℝ)+1)))^3 ≤ (Fintype.card I : ℝ)*g/4)
    (hiso : ∀ t ∈ Finset.Ico (8*Fintype.card I) (9*Fintype.card I),
      g ≤ isoGainMean (I := I) t) :
    ∑ t ∈ Finset.range (A*Fintype.card I), (1 - recoveredFracMean (I := I) t) ≤
      (1-g/2)*Fintype.card I := by
  let n := Fintype.card I
  let L := A*n
  let δ := g/(8*((A:ℝ)+1))
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hδ : 0 < δ := div_pos hg (by positivity)
  have hraw := partial_failure_sum_le_rank_sub_gain (I := I) hn L (8*n) (9*n)
    (Nat.mul_le_mul_right _ hA) g hiso
  have hdiff : 9*n-8*n=n := by omega
  rw [hdiff] at hraw
  have herror := finite_class_shell_total_error (I := I) hn L A (by rfl) hδ
  have hδ' : 2*(A:ℝ)*δ ≤ g/4 := by
    dsimp only [δ]
    have hh : (0 : ℝ) < 8*((A:ℝ)+1) := by positivity
    rw [← mul_div_assoc]
    apply (div_le_iff₀ hh).2
    nlinarith
  have hδ'' : 2*(A:ℝ)*n*δ ≤ (n:ℝ)*g/4 := by
    nlinarith [mul_le_mul_of_nonneg_left hδ' hn'.le]
  change ∑ t ∈ Finset.range L, (1 - recoveredFracMean (I := I) t) ≤ (1-g/2)*n
  change _ ≤ (n:ℝ) - n*g + 2 * (∑ t ∈ Finset.range L, classFracMean (I := I) t) + L*shellError n at hraw
  change _ ≤ 22*(A:ℝ)+2*(A:ℝ)*n*δ+24/δ^3 at herror
  change 22*(A:ℝ)+24/δ^3 ≤ (n:ℝ)*g/4 at hlarge
  nlinarith


private theorem bernoulli_one_sub (x : ℝ) (_hx : 0 ≤ x) (hx1 : x ≤ 1) :
    ∀ m : ℕ, 1-(m:ℝ)*x ≤ (1-x)^m := by
  intro m
  induction m with
  | zero => simp
  | succ m hm =>
    rw [pow_succ, Nat.cast_succ]
    have hmul := mul_le_mul_of_nonneg_right hm (sub_nonneg.mpr hx1)
    have hsq : 0 ≤ (m:ℝ)*x^2 := by positivity
    nlinarith

/-- A dimension-uniform, entirely rational lower bound on the chance that a
fixed coordinate goes untouched for at most 9n draws. -/
theorem avoid_probability_pow_ge
    (n t : ℕ) (hn : 24 ≤ n) (ht : t ≤ 9*n)
    (p : ℝ) (hp : 1-3/(n:ℝ) ≤ p) (hp1 : p ≤ 1) :
    (1/2 : ℝ)^72 ≤ p^t := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  let d := (n+7)/8
  have hd1 : n ≤ 8*d := by dsimp [d]; omega
  have hd2 : 8*d ≤ n+7 := by dsimp [d]; omega
  have ht' : t ≤ 72*d := by omega
  have h3 : 3*(d:ℝ)/(n:ℝ) ≤ 1/2 := by
    have hd2' : 8*(d:ℝ) ≤ (n:ℝ)+7 := by exact_mod_cast hd2
    have hn24 : (24 : ℝ) ≤ n := by exact_mod_cast hn
    apply (div_le_iff₀ hn').2
    linarith
  have hx : 0 ≤ 3/(n:ℝ) := by positivity
  have hx1 : 3/(n:ℝ) ≤ 1 := by
    apply (div_le_iff₀ hn').2
    have hn24 : (24 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have h₁ : (1/2 : ℝ) ≤ p^d := by
    calc
      _ ≤ 1-(d:ℝ)*(3/(n:ℝ)) := by rw [← mul_div_assoc, mul_comm (d:ℝ) 3]; linarith
      _ ≤ (1-3/(n:ℝ))^d := bernoulli_one_sub _ hx hx1 _
      _ ≤ _ := pow_le_pow_left₀ (sub_nonneg.mpr hx1) hp _
  calc
    _ ≤ (p^d)^72 := pow_le_pow_left₀ (by norm_num) h₁ _
    _ = p^(72*d) := by rw [← pow_mul, Nat.mul_comm]
    _ ≤ _ := pow_le_pow_of_le_one ((sub_nonneg.mpr hx1).trans hp) hp1 ht'

private def ballSizePoly (n : ℕ) : ℝ := (n:ℝ)^3 + 5*n + 6

/-- The zero-preserving deletion ratio N(n−1)/N(n) for weight≤3 satisfies
the same simple avoidance lower bound as a support of size three. -/
theorem deletion_ratio_bounds (n : ℕ) (hn : 0 < n) :
    1-3/(n:ℝ) ≤ ballSizePoly (n-1)/ballSizePoly n ∧
      ballSizePoly (n-1)/ballSizePoly n ≤ 1 := by
  have hnr : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hd : 0 < ballSizePoly n := by unfold ballSizePoly; positivity
  constructor
  · apply (le_div_iff₀ hd).2
    unfold ballSizePoly
    rw [Nat.cast_sub hn, Nat.cast_one]
    field_simp
    nlinarith [sq_nonneg (n:ℝ)]
  · apply (div_le_iff₀ hd).2
    rw [one_mul]
    unfold ballSizePoly
    rw [Nat.cast_sub hn,Nat.cast_one]
    have hpow : ((n:ℝ)-1)^3 ≤ (n:ℝ)^3 :=
      pow_le_pow_left₀ (sub_nonneg.mpr hn1) (by linarith) _
    linarith

/-- Numeric component of the finite isolation gain; the preceding identity
from deleting an untouched coordinate only has to supply the three factors. -/
theorem deletion_iso_gain_lower (n t : ℕ) (hn : 24 ≤ n) (ht : t ≤ 9*n)
    (p : ℝ) (hp : (7/10:ℝ) ≤ p) :
    (1/2:ℝ)^74 ≤ ((n-1:ℕ):ℝ)/n * (ballSizePoly (n-1)/ballSizePoly n)^t * p := by
  have hpos : 0 < n := by omega
  have hnr : (0:ℝ) < n := Nat.cast_pos.mpr hpos
  have hn24 : (24:ℝ) ≤ n := by exact_mod_cast hn
  have hr : (1/2:ℝ) ≤ ((n-1:ℕ):ℝ)/n := by
    rw [Nat.cast_sub hpos, Nat.cast_one]
    apply (le_div_iff₀ hnr).2
    linarith
  have hratio := deletion_ratio_bounds n hpos
  have hpow := avoid_probability_pow_ge n t hn ht _ hratio.1 hratio.2
  have hp' : (1/2:ℝ) ≤ p := by linarith
  calc
    _ = (1/2 : ℝ)*(1/2)^72*(1/2) := by norm_num
    _ ≤ _ := by
      have h0 : 0 ≤ ((n-1:ℕ):ℝ)/n := by positivity
      have h1 : 0 ≤ (ballSizePoly (n-1)/ballSizePoly n)^t := by
        exact le_trans (by positivity) hpow
      exact mul_le_mul (mul_le_mul hr hpow (by positivity) h0) hp'
        (by norm_num) (mul_nonneg h0 h1)


/-- Explicit specialization to a cutoff after 100 blocks; the hypothesized
isolation identity is a finite averaging identity, not a limit statement. -/
theorem partial_gap_with_deletion_identity
    (n : ℕ) (hn : 1000000000001 ≤ n)
    (hlarge : 22*(800:ℝ)+24/(((1/2:ℝ)^74)/(8*((800:ℝ)+1)))^3 ≤
      (n:ℝ)*((1/2:ℝ)^74)/4)
    (hdel : ∀ t ∈ Finset.Ico (8*n) (9*n),
      isoGainMean (I := Fin n) t =
      ((n-1:ℕ):ℝ)/n * (ballSizePoly (n-1)/ballSizePoly n)^t *
        recoveredFracMean (I := Fin (n-1)) t) :
    ∑ t ∈ Finset.range (800*n), (1 - recoveredFracMean (I := Fin n) t) ≤
      (1-(1/2:ℝ)^75)*n := by
  have hpos : 0 < Fintype.card (Fin n) := by simp; omega
  have hlarge' : 22*(800:ℝ)+24/(((1/2:ℝ)^74)/(8*((800:ℝ)+1)))^3 ≤
      (Fintype.card (Fin n):ℝ)*((1/2:ℝ)^74)/4 := by simpa using hlarge
  have H := partial_gap_after_linear_horizon (I := Fin n) 800 (by norm_num)
    hpos ((1/2:ℝ)^74) (by positivity) hlarge'
  have H' := H (by
    intro t ht
    have ht' : t ∈ Finset.Ico (8*n) (9*n) := by simpa using ht
    rw [hdel t ht']
    have hdec : 1000000000000 ≤ Fintype.card (Fin (n-1)) := by simp; omega
    have hp := recoveredFracMean_ge_seven_tenths (I := Fin (n-1)) hdec
    have htim : 8*Fintype.card (Fin (n-1)) ≤ t := by
      simp
      have := (Finset.mem_Ico.mp ht').1
      omega
    exact deletion_iso_gain_lower n t (by omega)
      ((Finset.mem_Ico.mp ht').2.le) _
      (hp.trans (recoveredFracMean_monotone (I := Fin (n-1)) htim)))
  have heq : (1/2:ℝ)^74/2 = (1/2:ℝ)^75 := by norm_num
  rw [heq] at H'
  simpa using H'


end
end SparseVector.Upper


namespace OMA.S_mo_243757
namespace GrowingSparseLower

open scoped BigOperators

/-- An individual XOR event indexed by the subset of draws that are used. -/
noncomputable def xorEvent (n k t : ℕ) (s : Finset (Fin t)) :
    Finset (Fin t → ball n k) := by
  classical
  exact Finset.univ.filter fun f => (∑ j ∈ s, (f j : Vec n)) = target n

noncomputable def success (n k t : ℕ) : Finset (Fin t → ball n k) := by
  classical
  exact Finset.univ.filter fun f =>
    target n ∈ Submodule.span (ZMod 2) (Set.range fun j => (f j : Vec n))

theorem success_eq_biUnion (n k t : ℕ) :
    success n k t = (Finset.univ : Finset (Finset (Fin t))).biUnion (xorEvent n k t) := by
  classical
  ext f
  simp only [success, xorEvent, Finset.mem_biUnion, Finset.mem_filter,
    Finset.mem_univ, true_and]
  constructor
  · intro h
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun (ZMod 2)).mp h
    refine ⟨Finset.univ.filter fun j => c j = 1, ?_⟩
    rw [Finset.sum_filter, ← hc]
    apply Finset.sum_congr rfl
    intro j _
    have h01 : c j = 0 ∨ c j = 1 := by
      have hlt := ZMod.val_lt (c j)
      have hv : (c j).val = 0 ∨ (c j).val = 1 := by omega
      rcases hv with h | h
      · exact Or.inl ((ZMod.val_eq_zero (a := c j)).mp h)
      · exact Or.inr (by simpa [h] using (ZMod.natCast_zmod_val (c j)).symm)
    rcases h01 with h0 | h1
    · simp [h0]
    · simp [h1]
  · rintro ⟨s, hs⟩
    rw [← hs]
    exact Submodule.sum_mem _ fun j _ => Submodule.subset_span ⟨j, rfl⟩

/-- Certified union bound grouping XOR witnesses by number of selected rows. -/
theorem success_card_le_grouped (n k t : ℕ) (bound : ℕ → ℕ)
    (hb : ∀ s : Finset (Fin t), (xorEvent n k t s).card ≤ bound s.card) :
    (success n k t).card ≤ ∑ j ∈ Finset.range (t+1), t.choose j * bound j := by
  classical
  rw [success_eq_biUnion]
  refine Finset.card_biUnion_le.trans ((Finset.sum_le_sum fun s _ => hb s).trans ?_)
  rw [show (Finset.univ : Finset (Finset (Fin t))) =
    (Finset.univ : Finset (Fin t)).powerset by ext s; simp]
  rw [Finset.sum_powerset]
  simp only [Finset.card_univ, Fintype.card_fin]
  refine Finset.sum_le_sum fun j _ => le_of_eq ?_
  calc
    ∑ s ∈ (Finset.univ : Finset (Fin t)).powersetCard j, bound s.card =
      ∑ _s ∈ (Finset.univ : Finset (Fin t)).powersetCard j, bound j := by
        apply Finset.sum_congr rfl
        intro s hs
        rw [(Finset.mem_powersetCard.mp hs).2]
    _ = t.choose j * bound j := by simp [Finset.card_powersetCard]

noncomputable def bad (n k t : ℕ) : Finset (Fin t → ball n k) := by
  classical
  exact Finset.univ.filter fun f =>
    target n ∉ Submodule.span (ZMod 2) (Set.range fun j => (f j : Vec n))

/-- Counts of success and failure partition all independent sequences. -/
theorem success_add_failure_count (n k t : ℕ) :
    (success n k t).card + (bad n k t).card = (ball n k).card ^ t := by
  classical
  rw [success, bad, Finset.card_filter_add_card_filter_not]
  simp

/-- A stub is a coordinate vector. -/
def stubVec {n : ℕ} (j : Fin n) : Vec n := fun i => if j = i then 1 else 0

/-- Equality of the XOR to the target prescribes the parity at every coordinate. -/
theorem odd_target_even_other {n L : ℕ} (f : Fin L → Fin n)
    (h : (∑ j, stubVec (f j)) = target n) (i : Fin n) :
    ((Finset.univ.filter fun j : Fin L => f j = i).card % 2) =
      if i.val = 0 then 1 else 0 := by
  classical
  have hh := congrFun h i
  simp only [Finset.sum_apply, stubVec, target] at hh
  rw [Finset.sum_boole] at hh
  by_cases hi : i.val = 0
  · rw [if_pos hi] at hh ⊢
    have hval : ZMod.val (1 : ZMod 2) = 1 := by decide
    simpa [ZMod.val_natCast, hval] using congrArg ZMod.val hh
  · rw [if_neg hi] at hh ⊢
    simpa [ZMod.val_natCast] using congrArg ZMod.val hh

/-- A target-parity configuration of L stubs occupies at most (L+1)/2
coordinates. This can replace explicit enumeration of pairings in the
small-subset probability bound. -/
theorem stub_support_card_le {n L : ℕ} (f : Fin L → Fin n)
    (h : (∑ j, stubVec (f j)) = target n) :
    2 * (Finset.univ.image f).card ≤ L + 1 := by
  classical
  let S : Finset (Fin n) := Finset.univ.image f
  let count : Fin n → ℕ := fun i => (Finset.univ.filter fun j : Fin L => f j = i).card
  have hcount : ∑ i ∈ S, count i = L := by
    have hmap : Set.MapsTo f (↑(Finset.univ : Finset (Fin L))) (↑S) := by
      intro j _
      exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩
    simpa [count] using (Finset.card_eq_sum_card_fiberwise hmap).symm
  have hb : ∀ i ∈ S, 2 ≤ count i + if i.val = 0 then 1 else 0 := by
    intro i hi
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hi
    have hpos : 0 < count i := Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
    have hp := odd_target_even_other f h i
    change count i % 2 = _ at hp
    split_ifs at hp ⊢ <;> omega
  have ha : (∑ i ∈ S, if i.val = 0 then 1 else 0 : ℕ) ≤ 1 := by
    rw [Finset.sum_boole]
    apply Finset.card_le_one.mpr
    intro i hi j hj
    exact Fin.ext (((Finset.mem_filter.mp hi).2).trans ((Finset.mem_filter.mp hj).2).symm)
  have hs := Finset.sum_le_sum (s := S) (fun i hi => hb i hi)
  simp only [Finset.sum_const, nsmul_eq_mul, Finset.sum_add_distrib] at hs
  change 2 * S.card ≤ L + 1
  rw [hcount] at hs
  change S.card * 2 ≤ L + (∑ i ∈ S, if i.val = 0 then 1 else 0 : ℕ) at hs
  omega

/-- A parity-success event for independent uniform coordinate stubs. -/
noncomputable def stubEvent (n L : ℕ) : Finset (Fin L → Fin n) := by
  classical
  exact Finset.univ.filter fun f => (∑ j, stubVec (f j)) = target n

/-- At most |U|^L assignments are supported inside a specified set U. -/
theorem supported_card_le {n L : ℕ} (U : Finset (Fin n)) :
    ((Finset.univ : Finset (Fin L → Fin n)).filter fun f => ∀ j, f j ∈ U).card ≤
      U.card ^ L := by
  classical
  let P := (Finset.univ : Finset (Fin L → Fin n)).filter fun f => ∀ j, f j ∈ U
  let g : P → (Fin L → U) := fun z j => ⟨z.val j, (Finset.mem_filter.mp z.property).2 j⟩
  have h : Function.Injective g := by
    intro a b he
    apply Subtype.ext
    funext j
    exact congrArg (fun u : U => (u : Fin n)) (congrFun he j)
  have hc := Fintype.card_le_of_injective g h
  simpa only [Fintype.card_coe, Fintype.card_fun, Fintype.card_fin] using hc

/-- Unconditional count for the sparse (small-total-stub) case. It is the numerator
of the probability estimate, with denominator n^L. Using the full binomial
n.choose r avoids having to encode pairings. -/
theorem stubEvent_card_le (n L : ℕ) (hr : (L+1)/2 ≤ n) :
    (stubEvent n L).card ≤ n.choose ((L+1)/2) * ((L+1)/2)^L := by
  classical
  let r := (L+1)/2
  let collections := (Finset.univ : Finset (Fin n)).powersetCard r
  let assignments (U : Finset (Fin n)) :=
    (Finset.univ : Finset (Fin L → Fin n)).filter fun f => ∀ j, f j ∈ U
  have hs : stubEvent n L ⊆ collections.biUnion assignments := by
    intro f hf
    have hpar : (∑ j, stubVec (f j)) = target n := (Finset.mem_filter.mp hf).2
    have h := stub_support_card_le f hpar
    have hc : (Finset.univ.image f).card ≤ r :=
      (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr (by omega)
    obtain ⟨U, hU, hcard⟩ := Finset.exists_superset_card_eq hc (by simpa using hr)
    apply Finset.mem_biUnion.mpr
    refine ⟨U, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ U, hcard⟩, ?_⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ f, fun j =>
      hU (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩)⟩
  refine (Finset.card_le_card hs).trans (Finset.card_biUnion_le.trans ?_)
  calc
    ∑ U ∈ collections, (assignments U).card ≤ ∑ _ ∈ collections, r^L := by
      apply Finset.sum_le_sum
      intro U hU
      have hu := (Finset.mem_powersetCard.mp hU).2
      simpa only [hu] using (supported_card_le (L := L) U)
    _ = _ := by simp [collections, r, Finset.card_powersetCard]



end GrowingSparseLower

namespace GrowingSparseLower
namespace Fourier

def sign (x : ZMod 2) : ℤ := if x = 0 then 1 else -1

theorem sign_add (x y : ZMod 2) : sign (x + y) = sign x * sign y := by
  fin_cases x <;> fin_cases y <;> decide

theorem abs_sign (x : ZMod 2) : |sign x| = 1 := by
  fin_cases x <;> decide

def character {n : ℕ} (a x : Vec n) : ℤ := ∏ i, sign (a i * x i)

theorem character_add {n : ℕ} (a x y : Vec n) :
    character a (x + y) = character a x * character a y := by
  simp [character, Pi.add_apply, mul_add, sign_add, Finset.prod_mul_distrib]

theorem character_sum {n : ℕ} {ι : Type*} (a : Vec n) (s : Finset ι) (x : ι → Vec n) :
    character a (∑ j ∈ s, x j) = ∏ j ∈ s, character a (x j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [character, sign]
  | insert b s hb ih => simp [hb, character_add, ih]

theorem abs_character {n : ℕ} (a x : Vec n) : |character a x| = 1 := by
  simp [character, Finset.abs_prod, abs_sign]

theorem character_stubVec {n : ℕ} (a : Vec n) (j : Fin n) :
    character a (stubVec j) = sign (a j) := by
  classical
  unfold character
  have h := Finset.prod_eq_single (s := (Finset.univ : Finset (Fin n)))
    (f := fun i => sign (a i * stubVec j i)) j
    (fun i _ hne => by simp [stubVec, Ne.symm hne, sign])
    (by simp)
  simpa [stubVec] using h

theorem sum_sign_mul (x : ZMod 2) : (∑ a : ZMod 2, sign (a*x)) =
    if x = 0 then 2 else 0 := by
  fin_cases x <;> decide

/-- Character orthogonality, proved by factoring over the independent mask bits. -/
theorem sum_character {n : ℕ} (x : Vec n) : (∑ a : Vec n, character a x) =
    if x = 0 then (2 : ℤ)^n else 0 := by
  classical
  unfold character
  change (∑ a : (Fin n → ZMod 2), ∏ i : Fin n, sign (a i * x i)) = _
  rw [← Fintype.prod_sum (fun (i : Fin n) (b : ZMod 2) => sign (b * x i))]
  simp only [sum_sign_mul]
  by_cases hx : x = 0
  · simp [hx]
  · have h : ∃ i : Fin n, x i ≠ 0 := by
      by_contra! hh
      exact hx (funext hh)
    obtain ⟨i, hi⟩ := h
    rw [if_neg hx]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

/-- Exact finite Fourier formula for the number of successful ordered stubs. -/
theorem stubEvent_card_fourier (n L : ℕ) :
    (2 : ℤ)^n * (stubEvent n L).card =
      ∑ a : Vec n, character a (-target n) * (∑ i : Fin n, sign (a i))^L := by
  classical
  calc
    (2 : ℤ)^n * (stubEvent n L).card =
      ∑ f : Fin L → Fin n, ∑ a : Vec n,
        character a ((∑ j, stubVec (f j)) + -target n) := by
      simp only [sum_character, add_neg_eq_zero]
      have h : (∑ f : Fin L → Fin n,
          if (∑ j, stubVec (f j)) = target n then (2 : ℤ)^n else 0) =
            (2 : ℤ)^n * (stubEvent n L).card := by
        rw [← Finset.sum_filter]
        simp [stubEvent, Finset.sum_const, mul_comm]
      exact h.symm
    _ = ∑ a : Vec n, character a (-target n) *
          ∑ f : Fin L → Fin n, ∏ j, sign (a (f j)) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro f _
      simp only [character_add, character_sum, character_stubVec]
      exact mul_comm _ _
    _ = _ := by
      apply Finset.sum_congr rfl
      intro a _
      rw [← Fintype.prod_sum (fun (_ : Fin L) (i : Fin n) => sign (a i))]
      simp

/-- The absolute-value bound used in both the medium and large subsets. -/
theorem stubEvent_card_le_fourier (n L : ℕ) :
    (2 : ℤ)^n * (stubEvent n L).card ≤
      ∑ a : Vec n, |∑ i : Fin n, sign (a i)|^L := by
  rw [stubEvent_card_fourier]
  refine (le_abs_self _).trans ((Finset.abs_sum_le_sum_abs _ _).trans ?_)
  simp [abs_mul, abs_pow, abs_character]


end Fourier
end GrowingSparseLower

namespace GrowingSparseLower
namespace Fourier

def maskSupport {n : ℕ} (a : Vec n) : Finset (Fin n) :=
  Finset.univ.filter fun i => a i ≠ 0

def supportMask {n : ℕ} (s : Finset (Fin n)) : Vec n :=
  fun i => if i ∈ s then 1 else 0

theorem maskSupport_supportMask {n : ℕ} (s : Finset (Fin n)) :
    maskSupport (supportMask s) = s := by
  ext i
  by_cases h : i ∈ s <;> simp [maskSupport, supportMask, h]

private theorem bit_01 (z : ZMod 2) : z = 0 ∨ z = 1 := by
  have hlt := ZMod.val_lt z
  have hv : z.val = 0 ∨ z.val = 1 := by omega
  rcases hv with h | h
  · exact Or.inl ((ZMod.val_eq_zero (a := z)).mp h)
  · exact Or.inr (by simpa [h] using (ZMod.natCast_zmod_val z).symm)

theorem supportMask_maskSupport {n : ℕ} (a : Vec n) :
    supportMask (maskSupport a) = a := by
  ext i
  rcases bit_01 (a i) with h | h <;> simp [maskSupport, supportMask, h]

def maskSupportEquiv (n : ℕ) : Vec n ≃ Finset (Fin n) where
  toFun := maskSupport
  invFun := supportMask
  left_inv := supportMask_maskSupport
  right_inv := maskSupport_supportMask

theorem sum_sign_eq_weight {n : ℕ} (a : Vec n) :
    (∑ i : Fin n, sign (a i)) = (n : ℤ) - 2*(maskSupport a).card := by
  have h (i : Fin n) :
      sign (a i) = 1 - 2 * (if a i ≠ 0 then 1 else 0 : ℤ) := by
    by_cases hi : a i = 0 <;> simp [sign, hi]
  simp only [h, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole]
  simp [maskSupport]

/-- Explicit binomial sum, now directly available for Chernoff/entropy estimates. -/
theorem stubEvent_card_le_binomial_fourier (n L : ℕ) :
    (2 : ℤ)^n * (stubEvent n L).card ≤
      ∑ w ∈ Finset.range (n+1), (n.choose w : ℤ) * |(n : ℤ) - 2*(w : ℤ)|^L := by
  classical
  apply (stubEvent_card_le_fourier n L).trans
  apply le_of_eq
  simp_rw [sum_sign_eq_weight]
  rw [Fintype.sum_equiv (maskSupportEquiv n)
    (fun a => |(n : ℤ) - 2*((maskSupport a).card : ℤ)|^L)
    (fun s : Finset (Fin n) => |(n : ℤ) - 2*(s.card : ℤ)|^L)
    (fun _ => rfl)]
  rw [show (Finset.univ : Finset (Finset (Fin n))) =
    (Finset.univ : Finset (Fin n)).powerset by ext s; simp]
  rw [Finset.sum_powerset]
  simp only [Finset.card_univ, Fintype.card_fin]
  apply Finset.sum_congr rfl
  intro w _
  calc
    ∑ s ∈ (Finset.univ : Finset (Fin n)).powersetCard w, |(n : ℤ) - 2*(s.card : ℤ)|^L =
      ∑ _s ∈ (Finset.univ : Finset (Fin n)).powersetCard w, |(n : ℤ) - 2*(w : ℤ)|^L := by
        apply Finset.sum_congr rfl
        intro s hs
        rw [(Finset.mem_powersetCard.mp hs).2]
    _ = _ := by simp [Finset.card_powersetCard]


end Fourier
end GrowingSparseLower
end OMA.S_mo_243757

/-! Finite distribution transfer for the growing-sparsity argument of MO #243757. -/
namespace GrowingSparseTransfer

open scoped BigOperators

/-- Unordered support of an injective list of stubs. -/
def stubSupport {n k : ℕ} (f : Fin k ↪ Fin n) : Finset (Fin n) :=
  Finset.univ.image f

theorem stubSupport_card {n k : ℕ} (f : Fin k ↪ Fin n) :
    (stubSupport f).card = k := by
  rw [stubSupport, Finset.card_image_of_injective _ f.injective]
  simp

/-- Orderings of a specified support are injective lists taking values in it. -/
def fiberEquiv {n k : ℕ} (U : Finset (Fin n)) (hU : U.card = k) :
    {f : Fin k ↪ Fin n // stubSupport f = U} ≃ (Fin k ↪ U) where
  toFun f :=
    ⟨fun j => ⟨f.val j, by
      have hm : f.val j ∈ stubSupport f.val :=
        Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩
      simpa only [f.property] using hm⟩,
      fun _ _ h => f.val.injective (congrArg Subtype.val h)⟩
  invFun f :=
    ⟨f.trans (Function.Embedding.subtype (fun x => x ∈ U)), by
      apply Finset.eq_of_subset_of_card_le
      · intro x hx
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
        exact (f j).property
      · rw [stubSupport_card, hU]⟩
  left_inv f := by
    apply Subtype.ext
    ext j
    rfl
  right_inv f := by
    ext j
    rfl

/-- Every k-element support has exactly k! equally likely orderings. -/
theorem fiber_card {n k : ℕ} (U : Finset (Fin n)) (hU : U.card = k) :
    Fintype.card {f : Fin k ↪ Fin n // stubSupport f = U} = k.factorial := by
  classical
  rw [Fintype.card_congr (fiberEquiv U hU), Fintype.card_embedding_eq,
    Fintype.card_fin, Fintype.card_coe, hU, Nat.descFactorial_self]

/-- For fixed lengths, the fiber of a collection of row supports is the product of
its single-row fibers. -/
def rowFibersEquiv {n : ℕ} {ι : Type*} (k : ι → ℕ) (U : ι → Finset (Fin n)) :
    {f : (∀ i, Fin (k i) ↪ Fin n) // ∀ i, stubSupport (f i) = U i} ≃
      (∀ i, {f : Fin (k i) ↪ Fin n // stubSupport f = U i}) where
  toFun f i := ⟨f.val i, f.property i⟩
  invFun f := ⟨fun i => (f i).val, fun i => (f i).property⟩
  left_inv f := by
    apply Subtype.ext
    rfl
  right_inv f := by
    funext i
    apply Subtype.ext
    rfl

/-- Joint fiber cardinality is constant: independent ordered rows become independent
uniform support rows of the specified sizes. -/
theorem row_fiber_card {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (k : ι → ℕ) (U : ι → Finset (Fin n)) (hU : ∀ i, (U i).card = k i) :
    Fintype.card {f : (∀ i, Fin (k i) ↪ Fin n) // ∀ i, stubSupport (f i) = U i} =
      ∏ i, (k i).factorial := by
  classical
  rw [Fintype.card_congr (rowFibersEquiv k U), Fintype.card_pi]
  exact Finset.prod_congr rfl (fun i _ => fiber_card (U i) (hU i))

/-- The support listed by distinct stubs gives exactly the XOR row produced by them. -/
theorem xor_eq_support_indicator {n k : ℕ} (f : Fin k ↪ Fin n) :
    (∑ j : Fin k, (fun i : Fin n => if f j = i then (1 : ZMod 2) else 0)) =
      fun i : Fin n => if i ∈ stubSupport f then 1 else 0 := by
  classical
  ext i
  rw [Finset.sum_apply]
  have hSum :
      (∑ j : Fin k, if f j = i then (1 : ZMod 2) else 0) =
        ∑ x ∈ stubSupport f, if x = i then 1 else 0 := by
    symm
    unfold stubSupport
    exact Finset.sum_image (fun a _ b _ h => f.injective h)
  rw [hSum, Finset.sum_boole]
  by_cases hi : i ∈ stubSupport f
  · rw [if_pos hi]
    have hfilter : ((stubSupport f).filter fun j => j = i) = {i} := by
      ext j
      by_cases hj : j = i <;> simp [hj, hi]
    simp [hfilter]
  · rw [if_neg hi]
    have hfilter : ((stubSupport f).filter fun j => j = i) = ∅ := by
      ext j
      by_cases hj : j = i <;> simp [hj, hi]
    simp [hfilter]

/-- Exact ensemble size for independent injective ordered rows. -/
theorem ordered_rows_card (n : ℕ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (k : ι → ℕ) :
    Fintype.card (∀ i, Fin (k i) ↪ Fin n) =
      (∏ i, (k i).factorial) * ∏ i, n.choose (k i) := by
  rw [Fintype.card_pi, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin,
    Nat.descFactorial_eq_factorial_mul_choose]

/-- Normalizing the constant joint fiber yields exactly the product-uniform probability. -/
theorem row_probability {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (k : ι → ℕ) (U : ι → Finset (Fin n)) (hU : ∀ i, (U i).card = k i) :
    (Fintype.card {f : (∀ i, Fin (k i) ↪ Fin n) // ∀ i, stubSupport (f i) = U i} : ℚ) /
        (Fintype.card (∀ i, Fin (k i) ↪ Fin n) : ℚ) =
      1 / ((∏ i, n.choose (k i) : ℕ) : ℚ) := by
  rw [row_fiber_card k U hU, ordered_rows_card]
  push_cast
  have hA : (∏ i : ι, ((k i).factorial : ℚ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun i _ => by exact_mod_cast Nat.factorial_ne_zero (k i))
  have hk : ∀ i, k i ≤ n := by
    intro i
    simpa only [hU i, Fintype.card_fin] using Finset.card_le_univ (U i)
  have hB : (∏ i : ι, (n.choose (k i) : ℚ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun i _ => by
      exact_mod_cast (Nat.choose_pos (hk i)).ne')
  field_simp

/-- The collision-free event in the independent-stub experiment is exactly
the ensemble of row embeddings. -/
def injectiveRowsEquiv {n : ℕ} {ι : Type*} (k : ι → ℕ) :
    {f : (∀ i, Fin (k i) → Fin n) // ∀ i, Function.Injective (f i)} ≃
      (∀ i, Fin (k i) ↪ Fin n) where
  toFun f i := ⟨f.val i, f.property i⟩
  invFun f := ⟨fun i => f i, fun i => (f i).injective⟩
  left_inv f := by
    apply Subtype.ext
    rfl
  right_inv f := by
    funext i
    ext j
    rfl

theorem injective_rows_card (n : ℕ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (k : ι → ℕ) :
    Fintype.card {f : (∀ i, Fin (k i) → Fin n) // ∀ i, Function.Injective (f i)} =
      (∏ i, (k i).factorial) * ∏ i, n.choose (k i) := by
  rw [Fintype.card_congr (injectiveRowsEquiv k), ordered_rows_card]




end GrowingSparseTransfer
namespace SparseVector.Conditioning

open scoped BigOperators
noncomputable section

/-- Explicit lower bound for the survival probability of one collision check. -/
theorem exp_neg_two_mul_le_one_sub {x : ℝ} (hx : 0 ≤ x) (hhalf : x ≤ 1/2) :
    Real.exp (-2*x) ≤ 1-x := by
  have h₁ : Real.exp (-2*x) * (1+2*x) ≤ 1 := calc
    _ ≤ Real.exp (-2*x) * Real.exp (2*x) :=
      mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (2*x)]) (Real.exp_nonneg _)
    _ = 1 := by rw [← Real.exp_add, show -2*x+2*x=0 by ring, Real.exp_zero]
  have h₂ : 1 ≤ (1-x)*(1+2*x) := by
    nlinarith [mul_nonneg hx (show 0 ≤ 1 - 2*x by linarith)]
  exact (mul_le_mul_iff_of_pos_right (show 0 < 1+2*x by linarith)).mp (h₁.trans h₂)

/-- The number of ordered draws with no repeat, compared with all ordered draws. -/
theorem card_descFactorial_lower (n s k : ℕ) (hn : 0 < n) (hkn : 2*k ≤ n)
    (hsk : s ≤ k) : (n : ℝ)^s * Real.exp (-2*(s:ℝ)*k/n) ≤ (n.descFactorial s : ℝ) := by
  have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hkR : 2*(k : ℝ) ≤ n := by exact_mod_cast hkn
  have hbase : Real.exp (-2*(k:ℝ)/n) ≤ 1-(k:ℝ)/n := by
    rw [show -2*(k:ℝ)/n = -2*((k:ℝ)/n) by ring]
    exact exp_neg_two_mul_le_one_sub (show 0 ≤ (k:ℝ)/n by positivity)
      ((div_le_iff₀ hnR).mpr (by linarith : (k:ℝ) ≤ (1/2 : ℝ)*n))
  rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod]
  have hprod : ∏ _j ∈ Finset.range s, (n : ℝ) * Real.exp (-2*(k:ℝ)/n) ≤
      ∏ j ∈ Finset.range s, ((n-j : ℕ) : ℝ) := by
    apply Finset.prod_le_prod (fun _ _ => by positivity)
    intro j hj
    have hjk : j ≤ k := (Finset.mem_range.mp hj).le.trans hsk
    have hjn : j ≤ n := by omega
    have hjR : (j:ℝ) ≤ k := by exact_mod_cast hjk
    rw [Nat.cast_sub hjn]
    calc
      _ ≤ (n:ℝ) * (1-(k:ℝ)/n) := mul_le_mul_of_nonneg_left hbase hnR.le
      _ = (n:ℝ)-k := by field_simp
      _ ≤ _ := by linarith
  rw [Finset.prod_const, Finset.card_range, mul_pow, ← Real.exp_nat_mul] at hprod
  have he : -2*(s:ℝ)*k/n = (s:ℝ)*(-2*(k:ℝ)/n) := by ring
  rw [he]
  exact hprod

variable {I : Type*} [Fintype I] [DecidableEq I]

abbrev WithRepeat (n : ℕ) (s : I → ℕ) := ∀ i, Fin (s i) → Fin n
abbrev DistinctRows (n : ℕ) (s : I → ℕ) := ∀ i, Fin (s i) ↪ Fin n

def forgetRows {n : ℕ} {s : I → ℕ} (a : DistinctRows n s) : WithRepeat n s :=
  fun i => a i

omit [Fintype I] [DecidableEq I] in
theorem forgetRows_injective {n : ℕ} {s : I → ℕ} :
    Function.Injective (forgetRows (n := n) (s := s)) := by
  intro a b h
  funext i
  apply Function.Embedding.ext
  intro j
  exact congrFun (congrFun h i) j

/-- Product comparison for independently sampled, possibly unequal row sizes. -/
theorem distinct_rows_count_lower (n k : ℕ) (s : I → ℕ)
    (hn : 0 < n) (hkn : 2*k ≤ n) (h : ∀ i, s i ≤ k) :
    (Fintype.card (WithRepeat n s) : ℝ) *
      Real.exp (-2*(Fintype.card I:ℝ)*(k:ℝ)^2/n) ≤
      (Fintype.card (DistinctRows n s) : ℝ) := by
  classical
  have hr : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hprod : ∏ i : I, ((n:ℝ)^(s i) * Real.exp (-2*(k:ℝ)^2/n)) ≤
      ∏ i : I, (n.descFactorial (s i) : ℝ) := by
    apply Finset.prod_le_prod (fun _ _ => by positivity)
    intro i _
    refine (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)).trans
      (card_descFactorial_lower n (s i) k hn hkn (h i))
    apply (div_le_div_iff_of_pos_right hr).mpr
    have hi : (s i:ℝ) ≤ k := by exact_mod_cast h i
    nlinarith [mul_nonneg (sub_nonneg.mpr hi) (Nat.cast_nonneg k : 0 ≤ (k:ℝ))]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ← Real.exp_nat_mul] at hprod
  have hA : (Fintype.card (WithRepeat n s) : ℝ) = ∏ i : I, (n:ℝ)^(s i) := by
    rw [Fintype.card_pi, Nat.cast_prod]
    simp
  have hD : (Fintype.card (DistinctRows n s) : ℝ) = ∏ i : I, (n.descFactorial (s i):ℝ) := by
    rw [Fintype.card_pi, Nat.cast_prod]
    simp [Fintype.card_embedding_eq]
  rw [hA,hD]
  have he : -2*(Fintype.card I:ℝ)*(k:ℝ)^2/n =
      (Fintype.card I:ℝ)*(-2*(k:ℝ)^2/n) := by ring
  rw [he]
  exact hprod

/-- Removing all within-row repeats multiplies the probability of any
event by at most exp(2 m k²/n). No assumptions on the event are needed. -/
theorem prob_conditioned_rows_le (n k : ℕ) (s : I → ℕ)
    (hn : 0 < n) (hkn : 2*k ≤ n) (h : ∀ i, s i ≤ k)
    (E : WithRepeat n s → Prop) [DecidablePred E] :
    (Fintype.card {a : DistinctRows n s // E (forgetRows a)} : ℝ) /
      (Fintype.card (DistinctRows n s) : ℝ) ≤
    Real.exp (2*(Fintype.card I:ℝ)*(k:ℝ)^2/n) *
      ((Fintype.card {a : WithRepeat n s // E a} : ℝ) /
       (Fintype.card (WithRepeat n s) : ℝ)) := by
  classical
  let A : ℝ := Fintype.card (WithRepeat n s)
  let D : ℝ := Fintype.card (DistinctRows n s)
  let a : ℝ := Fintype.card {f : WithRepeat n s // E f}
  let d : ℝ := Fintype.card {f : DistinctRows n s // E (forgetRows f)}
  let x : ℝ := 2*(Fintype.card I:ℝ)*(k:ℝ)^2/n
  change d / D ≤ Real.exp x * (a / A)
  have hA : 0 < A := by
    have h₀ : Nonempty (WithRepeat n s) := ⟨fun _ _ => ⟨0, hn⟩⟩
    exact Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr h₀)
  have hD₀ : A * Real.exp (-x) ≤ D := by
    simpa only [x, A, D, neg_div, neg_mul, neg_neg] using distinct_rows_count_lower n k s hn hkn h
  have hD : 0 < D := (mul_pos hA (Real.exp_pos _)).trans_le hD₀
  have hda : d ≤ a := by
    apply Nat.cast_le.mpr
    exact Fintype.card_le_of_injective
      (fun f : {f : DistinctRows n s // E (forgetRows f)} =>
        (⟨forgetRows f.val, f.property⟩ : {f : WithRepeat n s // E f}))
      (fun u v huv => Subtype.ext (forgetRows_injective (congrArg Subtype.val huv)))
  have hscale : A ≤ Real.exp x * D := calc
    A = Real.exp x * (A * Real.exp (-x)) := by
      rw [mul_left_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    _ ≤ _ := mul_le_mul_of_nonneg_left hD₀ (Real.exp_nonneg _)
  calc
    _ ≤ a / D := div_le_div_of_nonneg_right hda hD.le
    _ ≤ _ := by
      apply (div_le_iff₀ hD).mpr
      calc
        a = (a/A) * A := (div_mul_cancel₀ _ hA.ne').symm
        _ ≤ (a/A) * (Real.exp x * D) := mul_le_mul_of_nonneg_left hscale (by dsimp [a]; positivity)
        _ = _ := by ring


end
end SparseVector.Conditioning

namespace SparseVector.Conditioning

open GrowingSparseTransfer
open scoped BigOperators
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I]

abbrev FixedSupports (n : ℕ) (s : I → ℕ) := ∀ i, {U : Finset (Fin n) // U.card = s i}

def rowSupport {n : ℕ} {s : I → ℕ} (f : DistinctRows n s) : FixedSupports n s :=
  fun i => ⟨stubSupport (f i), stubSupport_card (f i)⟩

theorem card_support_event_fiber (n : ℕ) (s : I → ℕ)
    (E : FixedSupports n s → Prop) [DecidablePred E] :
    Fintype.card {f : DistinctRows n s // E (rowSupport f)} =
      Fintype.card {u : FixedSupports n s // E u} * (∏ i, (s i).factorial) := by
  classical
  let map : {f : DistinctRows n s // E (rowSupport f)} → {u : FixedSupports n s // E u} :=
    fun f => ⟨rowSupport f.val, f.property⟩
  have hfiber (u : {u : FixedSupports n s // E u}) :
      Fintype.card {f // map f = u} = ∏ i, (s i).factorial := by
    let e : {f // map f = u} ≃
        {f : DistinctRows n s // ∀ i, stubSupport (f i) = (u.val i).val} := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro f
        refine ⟨f.val.val, fun i => ?_⟩
        exact congrArg (fun z : {u : FixedSupports n s // E u} => (z.val i).val) f.property
      · intro f
        have h : rowSupport f.val = u.val := by
          funext i
          exact Subtype.ext (f.property i)
        exact ⟨⟨f.val, h.symm ▸ u.property⟩, Subtype.ext h⟩
      · intro f
        exact Subtype.ext (Subtype.ext rfl)
      · intro f
        exact Subtype.ext rfl
    exact (Fintype.card_congr e).trans
      (row_fiber_card s (fun i => (u.val i).val) (fun i => (u.val i).property))
  rw [← Fintype.card_congr (Equiv.sigmaFiberEquiv map), Fintype.card_sigma]
  simp_rw [hfiber]
  simp

/-- The uniform probability of any event on the support rows agrees exactly
with its probability under ordered within-row distinct draws. -/
theorem prob_on_supports_eq_distinct_rows (n : ℕ) (s : I → ℕ) (h : ∀ i, s i ≤ n)
    (E : FixedSupports n s → Prop) [DecidablePred E] :
    (Fintype.card {u : FixedSupports n s // E u} : ℝ) / Fintype.card (FixedSupports n s) =
    (Fintype.card {f : DistinctRows n s // E (rowSupport f)} : ℝ) /
      Fintype.card (DistinctRows n s) := by
  classical
  have hD : Fintype.card (DistinctRows n s) =
      Fintype.card (FixedSupports n s) * (∏ i, (s i).factorial) := by
    simpa using card_support_event_fiber n s (fun _ => True)
  rw [card_support_event_fiber, hD]
  push_cast
  have hfac : (∏ i : I, ((s i).factorial : ℝ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun i _ => by positivity)
  have hnS : 0 < Fintype.card (FixedSupports n s) := by
    let a (i : I) : Fin (s i) ↪ Fin n :=
      ⟨Fin.castLE (h i), Fin.castLE_injective (h i)⟩
    exact Fintype.card_pos_iff.mpr ⟨rowSupport a⟩
  have hr : (Fintype.card (FixedSupports n s) : ℝ) ≠ 0 :=
    (Nat.cast_pos.mpr hnS : 0 < (Fintype.card (FixedSupports n s) : ℝ)).ne'
  field_simp

/-- Row-wise XOR interpreted as a binary vector. -/
def rowVector {n : ℕ} {s : I → ℕ} (a : WithRepeat n s) (i : I) : Fin n → ZMod 2 :=
  ∑ j : Fin (s i), fun u : Fin n => if a i j = u then 1 else 0

def supportVector {n : ℕ} {s : I → ℕ} (U : FixedSupports n s) (i : I) : Fin n → ZMod 2 :=
  fun u => if u ∈ (U i).val then 1 else 0

omit [Fintype I] [DecidableEq I] in
theorem rowVector_of_distinct {n : ℕ} {s : I → ℕ} (a : DistinctRows n s) :
    rowVector (forgetRows a) = supportVector (rowSupport a) := by
  funext i
  exact xor_eq_support_indicator (a i)

/-- Fully connected fixed-weight model transfer for any event on the binary rows. -/
theorem support_event_le_repeat_event (n k : ℕ) (s : I → ℕ)
    (hn : 0 < n) (hkn : 2*k ≤ n) (hs : ∀ i, s i ≤ k)
    (E : (I → Fin n → ZMod 2) → Prop) [DecidablePred E] :
    (Fintype.card {u : FixedSupports n s // E (supportVector u)} : ℝ) /
      Fintype.card (FixedSupports n s) ≤
    Real.exp (2*(Fintype.card I:ℝ)*(k:ℝ)^2/n) *
      ((Fintype.card {a : WithRepeat n s // E (rowVector a)} : ℝ) /
        Fintype.card (WithRepeat n s)) := by
  classical
  rw [prob_on_supports_eq_distinct_rows n s (fun i => by have := hs i; omega)
    (fun u => E (supportVector u))]
  have hc :
      Fintype.card {a : DistinctRows n s // E (supportVector (rowSupport a))} =
      Fintype.card {a : DistinctRows n s // E (rowVector (forgetRows a))} := by
    exact Fintype.card_congr (Equiv.subtypeEquivRight (fun a => by rw [rowVector_of_distinct]))
  rw [hc]
  exact prob_conditioned_rows_le n k s hn hkn hs (fun a => E (rowVector a))


end
end SparseVector.Conditioning

namespace OMA.S_mo_243757

open GrowingSparseLower.Fourier
open SparseVector.Conditioning
open scoped BigOperators
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Official at-most-k samples, restricted to one fixed weight in each row. -/
abbrev OfficialFixedWeightRows (n k : ℕ) (s : I → ℕ) :=
  {f : I → ball n k // ∀ i, (maskSupport (f i : Vec n)).card = s i}

def officialRowsEquivSupports {n k : ℕ} {s : I → ℕ} (hs : ∀ i, s i ≤ k) :
    OfficialFixedWeightRows n k s ≃ FixedSupports n s where
  toFun a i := ⟨maskSupport (a.val i), a.property i⟩
  invFun a := ⟨fun i => ⟨supportMask (a i).val, by
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      change (maskSupport (supportMask (a i).val)).card ≤ k
      rw [maskSupport_supportMask, (a i).property]
      exact hs i⟩,
    fun i => by rw [maskSupport_supportMask, (a i).property]⟩
  left_inv a := by
    apply Subtype.ext
    funext i
    apply Subtype.ext
    change supportMask (maskSupport (a.val i : Vec n)) = (a.val i : Vec n)
    exact supportMask_maskSupport (a.val i : Vec n)
  right_inv a := by
    funext i
    exact Subtype.ext (maskSupport_supportMask (a i).val)

/-- Quantitative change of measure for the exact Hamming-ball model
conditioned on the per-row weights. -/
theorem official_fixed_weights_event_le_repeat (n k : ℕ) (s : I → ℕ)
    (hn : 0 < n) (hkn : 2*k ≤ n) (hs : ∀ i, s i ≤ k)
    (E : (I → Vec n) → Prop) [DecidablePred E] :
    (Fintype.card {a : OfficialFixedWeightRows n k s // E (fun i => (a.val i : Vec n))} : ℝ) /
      Fintype.card (OfficialFixedWeightRows n k s) ≤
    Real.exp (2*(Fintype.card I:ℝ)*(k:ℝ)^2/n) *
      ((Fintype.card {a : WithRepeat n s // E (rowVector a)} : ℝ) /
        Fintype.card (WithRepeat n s)) := by
  classical
  let e := officialRowsEquivSupports hs (n := n)
  have h := Fintype.card_congr e
  have hf (a : OfficialFixedWeightRows n k s) :
      (fun i => (a.val i : Vec n)) = supportVector (e a) := by
    funext i
    exact (supportMask_maskSupport (a.val i : Vec n)).symm
  let e1 : {a : OfficialFixedWeightRows n k s // E (fun i => (a.val i : Vec n))} ≃
      {u : FixedSupports n s // E (supportVector u)} := by
    exact Equiv.subtypeEquiv e (fun a => iff_of_eq (congrArg E (hf a)))
  rw [h, Fintype.card_congr e1]
  exact support_event_le_repeat_event n k s hn hkn hs E


end
end OMA.S_mo_243757


namespace OMA.S_mo_243757.Recovery
open scoped BigOperators ENNReal

noncomputable section

def unit {n : ℕ} (i : Fin n) : Vec n := fun j => if i = j then 1 else 0

def spanRows {n k t : ℕ} (x : Fin t → ball n k) : Submodule (ZMod 2) (Vec n) :=
  Submodule.span (ZMod 2) (Set.range (fun j => (x j : Vec n)))

def permuteVec {n : ℕ} (e : Equiv.Perm (Fin n)) : Vec n ≃ₗ[ZMod 2] Vec n :=
  LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) e

theorem permuteVec_apply {n : ℕ} (e : Equiv.Perm (Fin n)) (v : Vec n) (i : Fin n) :
    permuteVec e v i = v (e i) := rfl

theorem permuteVec_mem_ball {n k : ℕ} (e : Equiv.Perm (Fin n)) (v : Vec n) :
    permuteVec e v ∈ ball n k ↔ v ∈ ball n k := by
  unfold ball
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have h := Equiv.sum_comp e (fun i => if v i ≠ 0 then (1:ℕ) else 0)
  change (Finset.univ.filter (fun i => v (e i) ≠ 0)).card ≤ k ↔
    (Finset.univ.filter (fun i => v i ≠ 0)).card ≤ k
  rw [Finset.card_filter, Finset.card_filter, h]

def permuteBall {n k : ℕ} (e : Equiv.Perm (Fin n)) : (ball n k) ≃ (ball n k) :=
  Equiv.subtypeEquiv (permuteVec e).toEquiv (fun v => (permuteVec_mem_ball e v).symm)

def permuteRows {n k t : ℕ} (e : Equiv.Perm (Fin n)) :
    (Fin t → ball n k) ≃ (Fin t → ball n k) :=
  Equiv.piCongrRight (fun _ => permuteBall e)

theorem permuteVec_unit {n : ℕ} (e : Equiv.Perm (Fin n)) (i : Fin n) :
    permuteVec e (unit i) = unit (e.symm i) := by
  ext j
  rw [permuteVec_apply, unit, unit]
  congr 1
  exact propext ⟨fun h => by rw [h, Equiv.symm_apply_apply],
    fun h => by rw [← h, Equiv.apply_symm_apply]⟩

theorem spanRows_permute {n k t : ℕ} (e : Equiv.Perm (Fin n)) (x : Fin t → ball n k) :
    spanRows (permuteRows e x) = (spanRows x).map (permuteVec e).toLinearMap := by
  unfold spanRows
  rw [Submodule.map_span]
  congr 1
  ext v
  change (∃ i, permuteVec e (x i : Vec n) = v) ↔ v ∈ (permuteVec e).toLinearMap '' Set.range (fun i => (x i : Vec n))
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨x i, ⟨i, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨i, rfl⟩, h⟩
    exact ⟨i,h⟩

theorem unit_mem_permuted_rows {n k t : ℕ} (e : Equiv.Perm (Fin n))
    (x : Fin t → ball n k) (i : Fin n) :
    unit (e.symm i) ∈ spanRows (permuteRows e x) ↔ unit i ∈ spanRows x := by
  rw [spanRows_permute, ← permuteVec_unit, Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply]

noncomputable def missed (n k t : ℕ) (i : Fin n) : ℕ := by
  classical
  exact ((Finset.univ : Finset (Fin t → ball n k)).filter (fun x => unit i ∉ spanRows x)).card

theorem missed_equal {n k t : ℕ} (i j : Fin n) : missed n k t i = missed n k t j := by
  classical
  let e := Equiv.swap j i
  have hE : e.symm i = j := by simp [e]
  have hsum := (permuteRows e (k:=k) (t:=t)).sum_comp
    (fun x => if unit j ∉ spanRows x then (1:ℕ) else 0)
  unfold missed
  simp only [Finset.card_filter]
  rw [← hsum]
  apply Finset.sum_congr rfl
  intro x _
  have h := unit_mem_permuted_rows e x i
  rw [hE] at h
  simp only [h]

theorem failure_eq_missed (n k t : ℕ) (hn : 0 < n) :
    (failure n k t).toReal = (missed n k t ⟨0,hn⟩ : ℝ) / (ball n k).card ^ t := by
  classical
  have he : unit (⟨0,hn⟩ : Fin n) = target n := by
    ext j
    unfold unit target
    congr 1
    exact propext ⟨fun h => by simpa using (congrArg Fin.val h).symm,
      fun h => Fin.ext h.symm⟩
  unfold failure missed spanRows
  rw [he, ENNReal.toReal_div, ENNReal.toReal_pow, ENNReal.toReal_natCast, ENNReal.toReal_natCast]

noncomputable def unrecovered (n k t : ℕ) (x : Fin t → ball n k) : ℕ := by
  classical
  exact (Finset.univ.filter (fun i : Fin n => unit i ∉ spanRows x)).card

theorem sum_unrecovered_eq (n k t : ℕ) (hn : 0 < n) :
    (∑ x, unrecovered n k t x) = n * missed n k t ⟨0,hn⟩ := by
  classical
  simp only [unrecovered, Finset.card_filter]
  rw [Finset.sum_comm]
  have hf (i : Fin n) :
      (∑ x : Fin t → ball n k, if unit i ∉ spanRows x then (1:ℕ) else 0) =
        missed n k t i := by unfold missed; rw [Finset.card_filter]
  simp only [hf]
  simp only [missed_equal (j:=⟨0,hn⟩), Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_id]

theorem real_unrecovered_average_eq_failure (n k t : ℕ) (hn : 0 < n) :
    (∑ x, (unrecovered n k t x : ℝ) / n) / (ball n k).card ^ t =
      (failure n k t).toReal := by
  have hnR : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [failure_eq_missed n k t hn, ← Finset.sum_div, ← Nat.cast_sum,
    sum_unrecovered_eq n k t hn, Nat.cast_mul, mul_comm (n:ℝ), mul_div_cancel_right₀ _ hnR]


end
end OMA.S_mo_243757.Recovery


namespace OMA.S_mo_243757
open scoped BigOperators ENNReal

/-- A finite prefix plus its shifted tail bounds the official expectation. -/
theorem mean_le_prefix_add_shifted (n k L : ℕ) :
    mean n k ≤ (∑ t ∈ Finset.range L, failure n k t) +
      ∑' t, failure n k (L+t) := by
  unfold mean
  rw [ENNReal.tsum_eq_iSup_nat]
  apply iSup_le
  intro u
  by_cases h : u ≤ L
  · exact (Finset.sum_le_sum_of_subset (Finset.range_mono h)).trans le_self_add
  · have hu : u = L+(u-L) := by omega
    conv_lhs => rw [hu]
    rw [Finset.sum_range_add]
    apply add_le_add_right
    exact ENNReal.sum_le_tsum _

/-- Exact explicit geometric tail, beyond r completed blocks of length T. -/
theorem shifted_le_geometric (n k T r : ℕ) (hT : 0 < T)
    (q : ℝ≥0∞) (hq : failure n k T ≤ q) :
    (∑' t : ℕ, failure n k (T*r+t)) ≤ (T : ℝ≥0∞) * q^r * (1-q)⁻¹ := by
  let e := consecutiveBlocks T hT
  rw [← e.tsum_eq (fun t => failure n k (T*r+t)), ENNReal.tsum_prod']
  have hp (a : ℕ) (b : Fin T) : failure n k (T*r+e (a,b)) ≤ q^r * q^a := by
    have hm : (r+a)*T ≤ T*r+e (a,b) := by
      change (r+a)*T ≤ T*r+(T*a+(b:ℕ))
      rw [add_mul, Nat.mul_comm r T, Nat.mul_comm a T]
      omega
    have h := (failure_antitone n k hm).trans (failure_blocks n k T (r+a))
    exact h.trans (by rw [← pow_add]; exact pow_le_pow_left' hq _)
  calc
    _ ≤ ∑' a : ℕ, ∑' _b : Fin T, q^r * q^a :=
      ENNReal.tsum_le_tsum fun a => ENNReal.tsum_le_tsum (hp a)
    _ = _ := by
      simp only [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ← mul_assoc]
      rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]

/-- Specialization of the block bound to r blocks and failure at most .3 per block. -/
theorem mean_real_le_prefix_add_point3_tail (n k T r : ℕ) (hT : 0 < T)
    (h : (failure n k T).toReal ≤ (3/10 : ℝ)) :
    (mean n k).toReal ≤
      (∑ t ∈ Finset.range (T*r), (failure n k t).toReal) +
        (T : ℝ) * (3/10 : ℝ)^r / (7/10) := by
  let q := ENNReal.ofReal (3/10 : ℝ)
  have hf (t : ℕ) : failure n k t ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (failure_le_one n k t)
  have hq : failure n k T ≤ q := (ENNReal.le_ofReal_iff_toReal_le (hf T) (by norm_num)).2 h
  have htot := (mean_le_prefix_add_shifted n k (T*r)).trans
    (add_le_add_right (shifted_le_geometric n k T r hT q hq) _)
  have hfin₁ : (∑ t ∈ Finset.range (T*r), failure n k t) ≠ ⊤ := by
    exact ENNReal.sum_ne_top.mpr fun t _ => hf t
  have hfin₂ : (T : ℝ≥0∞) * q^r * (1-q)⁻¹ ≠ ⊤ := by
    apply ENNReal.mul_ne_top (ENNReal.mul_ne_top (by simp) (ENNReal.pow_ne_top (by simp [q])))
    apply ENNReal.inv_ne_top.mpr
    exact ne_of_gt (tsub_pos_of_lt (by dsimp [q]; norm_num))
  have hr := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin₁,hfin₂⟩) htot
  rw [ENNReal.toReal_add hfin₁ hfin₂, ENNReal.toReal_sum (fun t _ => hf t),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_pow,
    ENNReal.toReal_inv] at hr
  have hqr : q.toReal = (3/10:ℝ) := by dsimp [q]; rw [ENNReal.toReal_ofReal (by norm_num)]
  have hsub : (1-q).toReal = (7/10:ℝ) := by
    rw [ENNReal.toReal_sub_of_le (by dsimp [q]; norm_num) ENNReal.one_ne_top,
      ENNReal.toReal_one, hqr]
    norm_num
  simpa [hqr,hsub,div_eq_mul_inv] using hr


end OMA.S_mo_243757


namespace SparseVector.Upper
open OMA.S_mo_243757
open scoped BigOperators
noncomputable section

private theorem core_coord_eq_unit {n : ℕ} (i : Fin n) :
    coord i = Recovery.unit i := by
  ext j
  by_cases h : i = j <;> simp [coord, Recovery.unit, h, eq_comm]

theorem one_sub_recoveredFracMean_eq_failure (n t : ℕ) (hn : 0 < n) :
    1 - recoveredFracMean (I := Fin n) t = (failure n 3 t).toReal := by
  classical
  have hnR : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  let B := ballOn (I := Fin n) 3
  have hball : B = ball n 3 := rfl
  have hp (x : Fin t → B) :
      1 - recoveredFrac (rowSpan (K := ZMod 2) x) =
        (Recovery.unrecovered n 3 t x : ℝ) / n := by
    let P : Fin n → Prop := fun i => Recovery.unit i ∈ Recovery.spanRows x
    let R₀ := (Finset.univ : Finset (Fin n)).filter P
    have hr : recovered (rowSpan (K := ZMod 2) x) = R₀ := by
      unfold recovered R₀ P
      simp only [core_coord_eq_unit]
      rfl
    have hu : Recovery.unrecovered n 3 t x =
        ((Finset.univ : Finset (Fin n)).filter (fun i => ¬ P i)).card := rfl
    have hpart := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin n))) P
    change R₀.card + ((Finset.univ : Finset (Fin n)).filter (fun i => ¬ P i)).card = _ at hpart
    rw [← hu, Finset.card_univ, Fintype.card_fin] at hpart
    have hEq : (R₀.card : ℝ) + Recovery.unrecovered n 3 t x = n := by exact_mod_cast hpart
    simp only [recoveredFrac, hr, Fintype.card_fin]
    field_simp
    linarith
  have havg := avgRows_sub B t (fun _ => 1)
    (fun xs => recoveredFrac (rowSpan (K := ZMod 2) xs))
  rw [avgRows_const B (ballOn_nonempty 3)] at havg
  unfold recoveredFracMean
  rw [← havg]
  simp only [hp, avgRows]
  exact Recovery.real_unrecovered_average_eq_failure n 3 t hn

theorem failure_eight_n_le_point3 (n : ℕ) (hn : 1000000000000 ≤ n) :
    (failure n 3 (8*n)).toReal ≤ (3/10 : ℝ) := by
  rw [← one_sub_recoveredFracMean_eq_failure n _ (by omega)]
  have hh := recoveredFracMean_ge_seven_tenths (I := Fin n)
    (by rwa [Fintype.card_fin])
  rw [Fintype.card_fin] at hh
  linarith

end
end SparseVector.Upper


namespace OMA.S_mo_243757.Recovery
open scoped BigOperators
noncomputable section

def lift0 (n : ℕ) : Vec n →ₗ[ZMod 2] Vec (n+1) where
  toFun := fun x => Fin.cons (α := fun _ : Fin (n+1) => ZMod 2) 0 x
  map_add' := by
    intro x y
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp
    · rfl
  map_smul' := by
    intro a x
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp
    · rfl

theorem lift0_zero (n : ℕ) (x : Vec n) : lift0 n x 0 = 0 := rfl
theorem lift0_succ (n : ℕ) (x : Vec n) (i : Fin n) : lift0 n x i.succ = x i := rfl
theorem lift0_injective (n : ℕ) : Function.Injective (lift0 n) := by
  intro x y h
  funext i
  exact congrFun h i.succ

theorem lift0_ball (n k : ℕ) (x : Vec n) :
    lift0 n x ∈ ball (n+1) k ↔ x ∈ ball n k := by
  unfold ball
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have h : (Finset.univ.filter (fun i : Fin (n+1) => lift0 n x i ≠ 0)).card =
      (Finset.univ.filter (fun i : Fin n => x i ≠ 0)).card := by
    simp only [Finset.card_filter]
    rw [Fin.sum_univ_succ]
    simp only [lift0_zero, ne_self_iff_false, if_false, zero_add, lift0_succ]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h0 : x i = 0 <;> simp [h0]
  rw [h]

def liftBall (n k : ℕ) : ball n k → {y : ball (n+1) k // (y : Vec (n+1)) 0 = 0} :=
  fun x => ⟨⟨lift0 n x, (lift0_ball n k x).mpr x.property⟩, lift0_zero n x⟩

def zeroBallEquiv (n k : ℕ) :
    (ball n k) ≃ {y : ball (n+1) k // (y : Vec (n+1)) 0 = 0} where
  toFun := liftBall n k
  invFun y := ⟨Fin.tail (y.val : Vec (n+1)), (lift0_ball n k _).mp (by
    have hh := Fin.cons_self_tail (y.val : Vec (n+1))
    rw [y.property] at hh
    change lift0 n (Fin.tail (y.val : Vec (n+1))) = _ at hh
    rw [hh]; exact y.val.property)⟩
  left_inv _ := rfl
  right_inv y := by
    apply Subtype.ext
    apply Subtype.ext
    have h := Fin.cons_self_tail (y.val : Vec (n+1))
    rw [y.property] at h
    exact h

def liftRows (n k t : ℕ) (x : Fin t → ball n k) : Fin t → ball (n+1) k :=
  fun i => (liftBall n k (x i)).val

def zeroRowsEquiv (n k t : ℕ) :
    (Fin t → ball n k) ≃ {y : Fin t → ball (n+1) k // ∀ i, (y i : Vec (n+1)) 0 = 0} where
  toFun x := ⟨liftRows n k t x, fun i => (liftBall n k (x i)).property⟩
  invFun y i := (zeroBallEquiv n k).symm ⟨y.val i, y.property i⟩
  left_inv x := by funext i; exact (zeroBallEquiv n k).symm_apply_apply (x i)
  right_inv y := by
    apply Subtype.ext
    funext i
    change ((zeroBallEquiv n k) ((zeroBallEquiv n k).symm ⟨y.val i, y.property i⟩)).val = _
    exact congrArg Subtype.val ((zeroBallEquiv n k).apply_symm_apply ⟨y.val i, y.property i⟩)

theorem spanRows_lift0 (n k t : ℕ) (x : Fin t → ball n k) :
    spanRows (liftRows n k t x) = (spanRows x).map (lift0 n) := by
  unfold spanRows
  rw [Submodule.map_span]
  congr 1
  ext v
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨x i, ⟨i, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨i, rfl⟩, h⟩
    exact ⟨i,h⟩

theorem lift0_unit (n : ℕ) (i : Fin n) :
    lift0 n (unit i) = unit i.succ := by
  funext j
  refine Fin.cases ?_ (fun l => ?_) j
  · simp [unit, lift0_zero]
  · simp [lift0_succ, unit]

theorem unit_succ_mem_liftRows (n k t : ℕ) (x : Fin t → ball n k) (i : Fin n) :
    unit i.succ ∈ spanRows (liftRows n k t x) ↔ unit i ∈ spanRows x := by
  rw [spanRows_lift0, ← lift0_unit, Submodule.mem_map]
  constructor
  · rintro ⟨v, hv, he⟩
    rwa [← lift0_injective n he]
  · intro h
    exact ⟨_,h,rfl⟩

theorem unit_zero_not_mem_liftRows (n k t : ℕ) (x : Fin t → ball n k) :
    unit (0 : Fin (n+1)) ∉ spanRows (liftRows n k t x) := by
  rw [spanRows_lift0, Submodule.mem_map]
  rintro ⟨v, _, h⟩
  have hh := congrFun h 0
  rw [lift0_zero] at hh
  simp [unit] at hh

def recoveredCount {n k t : ℕ} (x : Fin t → ball n k) : ℕ := by
  classical
  exact (Finset.univ.filter (fun i : Fin n => unit i ∈ spanRows x)).card

theorem recoveredCount_lift (n k t : ℕ) (x : Fin t → ball n k) :
    recoveredCount (liftRows n k t x) = recoveredCount x := by
  classical
  unfold recoveredCount
  simp only [Finset.card_filter]
  rw [Fin.sum_univ_succ]
  simp only [unit_zero_not_mem_liftRows, if_false, zero_add, unit_succ_mem_liftRows]

theorem recoveredCount_permute {n k t : ℕ} (e : Equiv.Perm (Fin n)) (x : Fin t → ball n k) :
    recoveredCount (permuteRows e x) = recoveredCount x := by
  classical
  unfold recoveredCount
  simp only [Finset.card_filter]
  rw [← Equiv.sum_comp e.symm (fun i => if unit i ∈ spanRows (permuteRows e x) then (1:ℕ) else 0)]
  exact Finset.sum_congr rfl fun i _ => by simp only [unit_mem_permuted_rows]


end
end OMA.S_mo_243757.Recovery


namespace OMA.S_mo_243757.Recovery
open scoped BigOperators
noncomputable section

def untouchedAt {n k t : ℕ} (x : Fin t → ball n k) (i : Fin n) : Prop :=
  ∀ j, (x j : Vec n) i = 0

instance {n k t : ℕ} (x : Fin t → ball n k) (i : Fin n) :
    Decidable (untouchedAt x i) := by unfold untouchedAt; infer_instance

def untouchedCount {n k t : ℕ} (x : Fin t → ball n k) : ℕ :=
  (Finset.univ.filter (untouchedAt x)).card

theorem untouchedAt_permute {n k t : ℕ} (e : Equiv.Perm (Fin n)) (x : Fin t → ball n k)
    (i : Fin n) : untouchedAt (permuteRows e x) i ↔ untouchedAt x (e i) := by
  rfl

theorem sum_recovered_untouched_eq (n k t : ℕ) :
    (∑ x : Fin t → ball (n+1) k, recoveredCount x * untouchedCount x) =
      (n+1) * ∑ y : Fin t → ball n k, recoveredCount y := by
  classical
  let X := Fin t → ball (n+1) k
  let Y := Fin t → ball n k
  let Z (i : Fin (n+1)) :=
    ∑ x : X, if untouchedAt x i then recoveredCount x else 0
  have hZ (i : Fin (n+1)) : Z i = Z 0 := by
    let e := Equiv.swap i 0
    have he : e i = 0 := by simp [e]
    unfold Z
    rw [← Equiv.sum_comp (permuteRows e (k:=k) (t:=t))
       (fun x => if untouchedAt x i then recoveredCount x else 0)]
    apply Finset.sum_congr rfl
    intro x _
    simp only [untouchedAt_permute, recoveredCount_permute, he]
  have hLow : Z 0 = ∑ y : Y, recoveredCount y := by
    unfold Z
    rw [← Finset.sum_filter]
    rw [Finset.sum_subtype (p := fun x : X => untouchedAt x 0) _ (fun x => by simp) recoveredCount]
    have hh := Equiv.sum_comp (zeroRowsEquiv n k t)
      (fun a : {x : X // untouchedAt x 0} => recoveredCount a.val)
    calc
      _ = ∑ y : Y, recoveredCount ((zeroRowsEquiv n k t y).val) := hh.symm
      _ = _ := Finset.sum_congr rfl (fun y _ => recoveredCount_lift n k t y)
  calc
    _ = ∑ i : Fin (n+1), Z i := by
      unfold Z
      simp only [untouchedCount, Finset.card_filter, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro x _
      by_cases h : untouchedAt x i <;> simp [h]
    _ = _ := by
      simp only [hZ, hLow, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      rfl

/-- Joint expectation identity for a recovered coordinate and an untouched coordinate. -/
theorem deletion_gain_identity (n k t : ℕ) (hn : 0 < n) (hk : 0 < k) :
    (∑ x : Fin t → ball (n+1) k,
      (recoveredCount x : ℝ) / (n+1) * ((untouchedCount x : ℝ) / (n+1))) /
        ((ball (n+1) k).card : ℝ)^t =
      (n / (n+1) : ℝ) * (((ball n k).card : ℝ) / (ball (n+1) k).card)^t *
        ((∑ y : Fin t → ball n k, (recoveredCount y : ℝ) / n) /
         ((ball n k).card : ℝ)^t) := by
  have hN : ((ball n k).card : ℝ) ≠ 0 := by
    exact_mod_cast (Finset.card_pos.mpr ⟨target n, target_mem_ball hn hk⟩).ne'
  have hN' : ((ball (n+1) k).card : ℝ) ≠ 0 := by
    exact_mod_cast (Finset.card_pos.mpr ⟨target (n+1), target_mem_ball (by omega) hk⟩).ne'
  have hnR : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hnR' : (n:ℝ) + 1 ≠ 0 := by positivity
  have hcast : ((∑ x : Fin t → ball (n+1) k, recoveredCount x * untouchedCount x : ℕ):ℝ) =
      ((n:ℝ)+1) * ((∑ y : Fin t → ball n k, recoveredCount y : ℕ):ℝ) := by
    exact_mod_cast sum_recovered_untouched_eq n k t
  push_cast at hcast
  have hE (x : Fin t → ball (n+1) k) :
      (recoveredCount x : ℝ) / (n+1) * ((untouchedCount x : ℝ) / (n+1)) =
      ((recoveredCount x : ℝ) * (untouchedCount x : ℝ)) / ((n+1)*(n+1)) := by field_simp
  simp only [hE, ← Finset.sum_div]
  rw [hcast, div_pow]
  field_simp


end
end OMA.S_mo_243757.Recovery


namespace SparseVector.Upper
open OMA.S_mo_243757
open scoped BigOperators ENNReal
noncomputable section

/-- Once the deletion identity is supplied, the finite prefix saving beats
the infinite geometric tail by a fixed positive margin. -/
theorem eventual_mean_gap_with_deletion_identity
    (hdel : ∀ n t : ℕ, 1000000000001 ≤ n → t ∈ Finset.Ico (8*n) (9*n) →
      isoGainMean (I := Fin n) t =
      ((n-1:ℕ):ℝ)/n * (ballSizePoly (n-1)/ballSizePoly n)^t *
        recoveredFracMean (I := Fin (n-1)) t) :
    ∀ᶠ n : ℕ in Filter.atTop,
      (mean n 3).toReal ≤ (1-(1/2:ℝ)^76)*n := by
  let g : ℝ := (1/2:ℝ)^74
  let C : ℝ := 22*(800:ℝ)+24/(g/(8*((800:ℝ)+1)))^3
  obtain ⟨M, hM⟩ := exists_nat_gt (4*C/g)
  filter_upwards [Filter.eventually_ge_atTop (max M 1000000000001)] with n hn
  have hMn : (M:ℝ) ≤ (n:ℝ) := by exact_mod_cast (le_trans (le_max_left _ _) hn)
  have hn0 : 1000000000001 ≤ n := (le_max_right _ _).trans hn
  have gn : 0 < g := by dsimp [g]; positivity
  have hlarge : C ≤ (n:ℝ)*g/4 := by
    have H := (div_le_iff₀ gn).mp (hM.le.trans hMn)
    linarith
  have hpart := partial_gap_with_deletion_identity n hn0 hlarge (fun t ht => hdel n t hn0 ht)
  have htail := mean_real_le_prefix_add_point3_tail n 3 (8*n) 100 (by omega)
    (failure_eight_n_le_point3 n (by omega))
  have hL : (8*n)*100 = 800*n := by omega
  rw [hL] at htail
  have hprefix : (∑ t ∈ Finset.range (800*n), (failure n 3 t).toReal) ≤
      (1-(1/2:ℝ)^75)*n := by
    simp_rw [← one_sub_recoveredFracMean_eq_failure n _ (by omega)]
    exact hpart
  have htailNum : (8:ℝ)*(3/10:ℝ)^100/(7/10:ℝ) ≤ (1/2:ℝ)^76 := by norm_num
  have htailNum' : ((8*n:ℕ):ℝ) * (3/10:ℝ)^100/(7/10:ℝ) ≤
      (1/2:ℝ)^76*n := by
    simp only [Nat.cast_mul, Nat.cast_ofNat]
    nlinarith [mul_le_mul_of_nonneg_right htailNum (show (0:ℝ) ≤ n by positivity)]
  have heq : (1/2:ℝ)^75 = 2*(1/2:ℝ)^76 := by norm_num
  rw [heq] at hprefix
  nlinarith

end
end SparseVector.Upper


namespace SparseVector.Upper
open OMA.S_mo_243757
open scoped BigOperators
noncomputable section

private theorem recoveredCount_eq_core {n t : ℕ} (x : Fin t → ball n 3) :
    Recovery.recoveredCount x = (recovered (rowSpan (K:=ZMod 2) x)).card := by
  classical
  unfold Recovery.recoveredCount recovered
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, core_coord_eq_unit]
  rfl

private theorem untouchedCount_eq_core {n t : ℕ} (x : Fin t → ball n 3) :
    Recovery.untouchedCount x = (untouched x).card := by
  unfold Recovery.untouchedCount untouched
  congr 1

private theorem ballSizePoly_eq_six_card (n : ℕ) :
    ballSizePoly n = 6 * ((ball n 3).card : ℝ) := by
  have H := six_mul_card_hamming_ball_three (I := Fin n)
  rw [Fintype.card_fin] at H
  change 6 * (ball n 3).card = _ at H
  unfold ballSizePoly
  exact_mod_cast H.symm

theorem actual_iso_gain_deletion (n t : ℕ) (hn : 2 ≤ n) :
    isoGainMean (I := Fin n) t =
      ((n-1:ℕ):ℝ)/n * (ballSizePoly (n-1)/ballSizePoly n)^t *
        recoveredFracMean (I := Fin (n-1)) t := by
  let m := n-1
  have hm : 0 < m := by omega
  have hmn : m+1 = n := by dsimp [m]; omega
  have h := Recovery.deletion_gain_identity m 3 t hm (by decide)
  have hr (d : ℕ) :
      recoveredFracMean (I := Fin d) t =
        (∑ x : Fin t → ball d 3, (Recovery.recoveredCount x : ℝ) / d) /
          ((ball d 3).card : ℝ)^t := by
    unfold recoveredFracMean avgRows recoveredFrac
    simp only [Fintype.card_fin, recoveredCount_eq_core]
    rfl
  have hg (d : ℕ) :
      isoGainMean (I := Fin d) t =
        (∑ x : Fin t → ball d 3, (Recovery.recoveredCount x : ℝ) / d *
          ((Recovery.untouchedCount x : ℝ) / d)) / ((ball d 3).card : ℝ)^t := by
    unfold isoGainMean avgRows recoveredFrac untouchedFrac
    simp only [Fintype.card_fin, recoveredCount_eq_core, untouchedCount_eq_core]
    rfl
  have h' : isoGainMean (I := Fin (m+1)) t =
      ((m:ℝ)/(m+1)) * (((ball m 3).card : ℝ)/(ball (m+1) 3).card)^t *
        recoveredFracMean (I := Fin m) t := by
    rw [hg, hr, Nat.cast_succ]
    exact h
  rw [hmn] at h'
  have hnEq : (m:ℝ)+1 = (n:ℝ) := by exact_mod_cast hmn
  rw [hnEq] at h'
  rw [ballSizePoly_eq_six_card, ballSizePoly_eq_six_card,
    mul_div_mul_left _ _ (by norm_num : (6:ℝ) ≠ 0)]
  exact h'

theorem eventual_mean_gap_three :
    ∀ᶠ n : ℕ in Filter.atTop,
      (mean n 3).toReal ≤ (1-(1/2:ℝ)^76)*n := by
  apply eventual_mean_gap_with_deletion_identity
  intro n t hn _
  exact actual_iso_gain_deletion n t (by omega)


end
end SparseVector.Upper

/- Append directly to pristine Round3. Includes all lower work through conditional asymptotic convergence, NOT parent shell or final glue. No earlier lower deltas needed. Native Lean v4.33.1 verified. -/
namespace OMA.S_mo_243757.GrowingSparseLower.Fourier
open scoped BigOperators
noncomputable section

theorem sum_choose_mul_pow (n : ℕ) (z : ℝ) :
    (∑ j ∈ Finset.range (n+1), (n.choose j : ℝ)*z^j) = (1+z)^n := by
  rw [add_comm 1 z, add_pow]
  apply Finset.sum_congr rfl
  intro i _
  simp [mul_comm]

theorem sum_choose_mul_reflected_pow (n : ℕ) (z : ℝ) :
    (∑ j ∈ Finset.range (n+1), (n.choose j : ℝ)*z^(n-j)) = (1+z)^n := by
  rw [← sum_choose_mul_pow]
  refine Eq.trans ?_ (Finset.sum_range_reflect (fun j => (n.choose j : ℝ)*z^j) (n+1))
  apply Finset.sum_congr rfl
  intro j hj
  have h : j ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  simp [Nat.choose_symm h]

/-- A binomial sum cutoff, without Stirling's formula. -/
theorem choose_cutoff_real (n : ℕ) (a z : ℝ) (hz : 0 < z) (hz1 : z ≤ 1) :
    (∑ j ∈ (Finset.range (n+1)).filter (fun j : ℕ => (j : ℝ) ≤ a*n),
      (n.choose j : ℝ)) ≤ (1+z)^n / z^(a*n) := by
  apply (le_div_iff₀ (Real.rpow_pos_of_pos hz _)).mpr
  rw [Finset.sum_mul, ← sum_choose_mul_pow]
  calc
    _ ≤ ∑ j ∈ (Finset.range (n+1)).filter (fun j : ℕ => (j : ℝ) ≤ a*n),
      (n.choose j : ℝ) * z^j := by
        apply Finset.sum_le_sum
        intro j hj
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_ge hz hz1 (Finset.mem_filter.mp hj).2
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun _ _ _ => by positivity)

/-- Pointwise exponential tilting estimate for the normalized Fourier power. -/
private theorem fourier_tilt_pointwise (n j L : ℕ) (a z : ℝ)
    (hn : 0<n) (hj : j≤n) (_ha : 0≤a) (ha1 : a ≤ 1/2)
    (hz : 0<z) (hz1 : z≤1) :
    |(n : ℝ)-2*(j:ℝ)|^L ≤ (n:ℝ)^L *
      ((1-2*a)^L + (z^j+z^(n-j))/z^(a*n)) := by
  have hnp : 0<(n:ℝ) := by exact_mod_cast hn
  have hj0 : 0≤(j:ℝ) := by positivity
  have hjn : (j:ℝ)≤n := by exact_mod_cast hj
  have hd : 0<z^(a*n) := Real.rpow_pos_of_pos hz _
  have hc : 0≤1-2*a := by linarith
  have hb : |(n:ℝ)-2*(j:ℝ)| ≤ n := abs_le.mpr ⟨by linarith, by linarith⟩
  by_cases hlow : (j:ℝ) ≤ a*n
  · refine (pow_le_pow_left₀ (abs_nonneg _) hb L).trans ?_
    have hv : z^(a*n) ≤ z^j := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_ge hz hz1 hlow
    have hv2 : 1 ≤ (z^j+z^(n-j))/z^(a*n) := by
      apply (le_div_iff₀ hd).mpr
      rw [one_mul]
      exact hv.trans (le_add_of_nonneg_right (by positivity))
    calc
      _ = (n:ℝ)^L * 1 := (mul_one _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith [pow_nonneg hc L]) (by positivity)
  by_cases hhigh : (n:ℝ)-(j:ℝ) ≤ a*n
  · refine (pow_le_pow_left₀ (abs_nonneg _) hb L).trans ?_
    have hv : z^(a*n) ≤ z^(n-j) := by
      rw [← Real.rpow_natCast, Nat.cast_sub hj]
      exact Real.rpow_le_rpow_of_exponent_ge hz hz1 hhigh
    have hv2 : 1 ≤ (z^j+z^(n-j))/z^(a*n) := by
      apply (le_div_iff₀ hd).mpr
      rw [one_mul]
      exact hv.trans (le_add_of_nonneg_left (by positivity))
    calc
      _ = (n:ℝ)^L * 1 := (mul_one _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith [pow_nonneg hc L]) (by positivity)
  · have hv : |(n:ℝ)-2*(j:ℝ)| ≤ (n:ℝ)*(1-2*a) :=
      abs_le.mpr ⟨by nlinarith [lt_of_not_ge hhigh], by nlinarith [lt_of_not_ge hlow]⟩
    refine (pow_le_pow_left₀ (abs_nonneg _) hv L).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity)

/-- Exact fixed-parameter finite Fourier estimate, normalized as a probability. -/
theorem stub_prob_le_geometric_pair (n L : ℕ) (a z : ℝ)
    (hn : 0<n) (ha : 0≤a) (ha1 : a≤1/2) (hz : 0<z) (hz1 : z≤1) :
    ((stubEvent n L).card : ℝ) / (n:ℝ)^L ≤
      (1-2*a)^L + 2 * ((((1+z)/2) / z^a)^n) := by
  classical
  have h0 := stubEvent_card_le_binomial_fourier n L
  have hcast := (Int.cast_le (R := ℝ)).mpr h0
  push_cast at hcast
  have hnR : 0<(n:ℝ) := by exact_mod_cast hn
  have hden : 0<z^(a*n) := Real.rpow_pos_of_pos hz _
  have hbound :
      (∑ j ∈ Finset.range (n+1), (n.choose j : ℝ) * |(n:ℝ)-2*(j:ℝ)|^L)
      ≤ (n:ℝ)^L * ((2:ℝ)^n * (1-2*a)^L + 2*(1+z)^n/z^(a*n)) := by
    calc
      _ ≤ ∑ j ∈ Finset.range (n+1), (n.choose j : ℝ) *
          ((n:ℝ)^L * ((1-2*a)^L + (z^j+z^(n-j))/z^(a*n))) := by
            apply Finset.sum_le_sum
            intro j hj
            exact mul_le_mul_of_nonneg_left
              (fourier_tilt_pointwise n j L a z hn (Nat.le_of_lt_succ (Finset.mem_range.mp hj)) ha ha1 hz hz1) (by positivity)
      _ = _ := by
        simp_rw [mul_left_comm (Nat.cast _ : ℝ) ((n:ℝ)^L), ← Finset.mul_sum]
        simp_rw [mul_add, ← mul_div_assoc, Finset.sum_add_distrib, ← Finset.sum_mul,
          ← Finset.sum_div]
        simp_rw [mul_add, Finset.sum_add_distrib]
        rw [sum_choose_mul_pow, sum_choose_mul_reflected_pow]
        have hab : (∑ j ∈ Finset.range (n+1), (n.choose j : ℝ)) = (2:ℝ)^n := by
          have hh := sum_choose_mul_pow n 1
          norm_num at hh ⊢
          exact hh
        rw [hab]
        ring
  have hnew := hcast.trans hbound
  have heq : (2:ℝ)^n * ((((1+z)/2) / z^a)^n) = (1+z)^n / z^(a*n) := by
    rw [div_pow, div_pow, Real.rpow_mul hz.le, Real.rpow_natCast]
    field_simp [(Real.rpow_pos_of_pos hz a).ne']
  apply (div_le_iff₀ (pow_pos hnR _)).mpr
  have hm : (2:ℝ)^n * ((stubEvent n L).card : ℝ) ≤
      (2:ℝ)^n * (((1-2*a)^L + 2 * ((((1+z)/2) / z^a)^n)) * (n:ℝ)^L) := by
    calc
      _ ≤ (n:ℝ)^L * ((2:ℝ)^n * (1-2*a)^L + 2*(1+z)^n/z^(a*n)) := hnew
      _ = _ := by rw [show 2*(1+z)^n/z^(a*n) =
          2*((1+z)^n/z^(a*n)) by ring, ← heq]; ring
  by_contra! hbad
  exact (not_lt_of_ge hm) (mul_lt_mul_of_pos_left hbad (pow_pos (by norm_num) _))


end
end OMA.S_mo_243757.GrowingSparseLower.Fourier
namespace OMA.S_mo_243757.GrowingSparseLower.Fourier
open SparseVector.Conditioning
open scoped BigOperators
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Flattening does not create dependencies between independent stubs. -/
def flattenIndex (s : I → ℕ) : (Σ i, Fin (s i)) ≃ Fin (∑ i, s i) :=
  (Fintype.equivFin _).trans (finCongr (by rw [Fintype.card_sigma]; simp))

def flattenRows (n : ℕ) (s : I → ℕ) : WithRepeat n s ≃ (Fin (∑ i, s i) → Fin n) where
  toFun f j := f ((flattenIndex s).symm j).1 ((flattenIndex s).symm j).2
  invFun f i j := f ((flattenIndex s) ⟨i,j⟩)
  left_inv f := by
    funext i j
    change (fun a : Σ i, Fin (s i) => f a.1 a.2)
      ((flattenIndex s).symm ((flattenIndex s) ⟨i,j⟩)) = f i j
    rw [Equiv.symm_apply_apply]
  right_inv f := by
    funext j
    simp

omit [DecidableEq I] in
theorem flattenRows_sum (n : ℕ) (s : I → ℕ) (f : WithRepeat n s) :
    (∑ j, stubVec (flattenRows n s f j)) = ∑ i, rowVector f i := by
  rw [← Equiv.sum_comp (flattenIndex s) (fun j => stubVec (flattenRows n s f j))]
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold rowVector
  refine Finset.sum_congr rfl fun j _ => ?_
  change stubVec ((fun a : Σ i, Fin (s i) => f a.1 a.2)
    ((flattenIndex s).symm ((flattenIndex s) ⟨i,j⟩))) = stubVec (f i j)
  rw [Equiv.symm_apply_apply]

/-- The same event, with the denominator and numerator expressed by all
independent coordinate stubs rather than row tuples. -/
theorem repeat_sum_prob_eq_stub (n : ℕ) (s : I → ℕ) :
    ((Fintype.card {f : WithRepeat n s // (∑ i, rowVector f i) = target n} : ℕ) : ℝ) /
      (Fintype.card (WithRepeat n s) : ℝ) =
      ((stubEvent n (∑ i, s i)).card : ℝ)/(n:ℝ)^(∑ i, s i) := by
  classical
  have ha : Fintype.card (WithRepeat n s) = n^(∑ i,s i) := by
    rw [Fintype.card_congr (flattenRows n s), Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  let e : {f : WithRepeat n s // (∑ i, rowVector f i) = target n} ≃
      {g : Fin (∑ i,s i) → Fin n // (∑ j, stubVec (g j)) = target n} :=
    Equiv.subtypeEquiv (flattenRows n s) (by intro f; rw [flattenRows_sum])
  rw [ha, Nat.cast_pow, Fintype.card_congr e, Fintype.card_subtype]
  rfl

theorem fixed_rows_given_weights_prob_le_fourier (n k : ℕ) (s : I → ℕ)
    (hn : 0<n) (hkn : 2*k≤n) (hs : ∀ i, s i≤k)
    (a z : ℝ) (ha : 0≤a) (ha1 : a≤1/2) (hz : 0<z) (hz1 : z≤1) :
    ((Fintype.card {f : OfficialFixedWeightRows n k s //
      (∑ i, (f.val i : Vec n)) = target n} : ℕ) : ℝ) /
      (Fintype.card (OfficialFixedWeightRows n k s) : ℝ) ≤
    Real.exp (2*(Fintype.card I:ℝ)*(k:ℝ)^2/n) *
      ((1-2*a)^(∑ i, s i) + 2*((((1+z)/2)/z^a)^n)) := by
  classical
  have h := official_fixed_weights_event_le_repeat n k s hn hkn hs
    (fun f => (∑ i, f i) = target n)
  dsimp only at h
  rw [repeat_sum_prob_eq_stub] at h
  exact h.trans (mul_le_mul_of_nonneg_left
    (stub_prob_le_geometric_pair n (∑ i,s i) a z hn ha ha1 hz hz1) (Real.exp_nonneg _))


end
end OMA.S_mo_243757.GrowingSparseLower.Fourier
namespace OMA.S_mo_243757.GrowingSparseLower.Fourier
open SparseVector.Conditioning
open scoped BigOperators
noncomputable section

/-- A normalized support-cover estimate for small total stub count. -/
theorem stub_prob_le_small_cover (n L : ℕ) (hn : 0<n) (hL : 1≤L)
    (hr : (L+1)/2≤n) :
    ((stubEvent n L).card : ℝ)/(n:ℝ)^L ≤
      Real.exp (((L+1)/2 : ℕ):ℝ) * ((((L+1)/2 : ℕ):ℝ)/n)^(L-(L+1)/2) := by
  let r := (L+1)/2
  change ((stubEvent n L).card : ℝ)/(n:ℝ)^L ≤ Real.exp (r:ℝ) * ((r:ℝ)/n)^(L-r)
  have hnR : 0<(n:ℝ) := by exact_mod_cast hn
  have hrL : r≤L := by dsimp [r]; omega
  have hfac : 0<(r.factorial:ℝ) := by positivity
  have hcard : ((stubEvent n L).card : ℝ) ≤ (n.choose r : ℝ) * (r:ℝ)^L := by
    exact_mod_cast stubEvent_card_le n L hr
  calc
    _ ≤ (n.choose r : ℝ) * ((r:ℝ)^L/(n:ℝ)^L) := by
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right hcard (pow_nonneg hnR.le _)
    _ ≤ ((n:ℝ)^r/(r.factorial:ℝ)) * ((r:ℝ)^L/(n:ℝ)^L) := by
      exact mul_le_mul_of_nonneg_right (Nat.choose_le_pow_div r n) (by positivity)
    _ = (((r:ℝ)^r)/(r.factorial:ℝ)) * ((r:ℝ)/n)^(L-r) := by
      rw [div_pow, show L = r+(L-r) by omega,
        pow_add, pow_add, show r + (L-r) - r = L-r by omega]
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (Real.pow_div_factorial_le_exp (r:ℝ) (by positivity) r)
        (by positivity)

/-- Explicit binomial coefficient estimate in elementary real form. -/
theorem choose_le_exp_mul_pow_div (n r : ℕ) (hr : 0<r) :
    (n.choose r : ℝ) ≤ Real.exp (r:ℝ) * ((n:ℝ)/r)^r := by
  have hrR : 0<(r:ℝ) := by exact_mod_cast hr
  calc
    _ ≤ (n:ℝ)^r/(r.factorial:ℝ) := Nat.choose_le_pow_div r n
    _ = (((r:ℝ)^r)/(r.factorial:ℝ)) * ((n:ℝ)/r)^r := by
      rw [div_pow]
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (Real.pow_div_factorial_le_exp (r:ℝ) hrR.le r)
        (by positivity)

variable {I : Type*} [Fintype I] [DecidableEq I]

theorem fixed_rows_given_weights_prob_le_small (n k : ℕ) (s : I → ℕ)
    (hn : 0<n) (hkn : 2*k≤n) (hs : ∀ i, s i≤k)
    (hL : 1 ≤ ∑ i,s i) (hr : ((∑ i,s i)+1)/2≤n) :
    ((Fintype.card {f : OfficialFixedWeightRows n k s //
      (∑ i, (f.val i : Vec n)) = target n} : ℕ) : ℝ) /
      (Fintype.card (OfficialFixedWeightRows n k s) : ℝ) ≤
    Real.exp (2*(Fintype.card I:ℝ)*(k:ℝ)^2/n) *
      (Real.exp ((((∑ i,s i)+1)/2 : ℕ):ℝ) *
        (((((∑ i,s i)+1)/2 : ℕ):ℝ)/n)^((∑ i,s i)-((∑ i,s i)+1)/2)) := by
  classical
  have h := official_fixed_weights_event_le_repeat n k s hn hkn hs
    (fun f => (∑ i, f i) = target n)
  dsimp only at h
  rw [repeat_sum_prob_eq_stub] at h
  exact h.trans (mul_le_mul_of_nonneg_left
    (stub_prob_le_small_cover n (∑ i,s i) hn hL hr) (Real.exp_nonneg _))


end
end OMA.S_mo_243757.GrowingSparseLower.Fourier
namespace OMA.S_mo_243757.GrowingSparseLower
open scoped BigOperators
open _root_.OMA.S_mo_243757.GrowingSparseLower.Fourier
noncomputable section

/-- Marginalizing over the complementary indices preserves uniformity of a Pi distribution. -/
theorem uniform_prob_pi_restrict {I : Type*} [Fintype I] [DecidableEq I]
    (S : Finset I) (A : I → Type*) [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (E : ((i : S) → A i.val) → Prop) [DecidablePred E] :
    (Fintype.card {f : (∀ i, A i) // E (fun i : S => f i.val)} : ℝ) /
      (Fintype.card (∀ i, A i) : ℝ) =
    (Fintype.card {f : ((i : S) → A i.val) // E f} : ℝ) /
      Fintype.card ((i : S) → A i.val) := by
  classical
  let e := Equiv.piEquivPiSubtypeProd (fun i => i ∈ S) A
  let e1 := (Equiv.subtypeEquiv e (p := fun f => E (fun i : S => f i.val))
    (q := fun f => E f.1) (by intro a; rfl)).trans
      Equiv.prodSubtypeFstEquivSubtypeProd
  rw [Fintype.card_congr e1, Fintype.card_congr e]
  rw [Fintype.card_prod, Fintype.card_prod]
  push_cast
  apply mul_div_mul_right
  have h : Nonempty ((i : {x // x ∉ S}) → A ↑i) := ⟨fun i => Classical.choice (inferInstance : Nonempty (A i.val))⟩
  exact_mod_cast (Fintype.card_pos_iff.mpr h).ne'

private abbrev WeightRow (n k w : ℕ) :=
  {v : ball n k // (maskSupport (v : Vec n)).card = w}

private def weightRowsEquiv {I : Type*} (n k : ℕ) (s : I → ℕ) :
    OfficialFixedWeightRows n k s ≃ ((i : I) → WeightRow n k (s i)) where
  toFun f i := ⟨f.val i, f.property i⟩
  invFun f := ⟨fun i => (f i).val, fun i => (f i).property⟩
  left_inv f := by apply Subtype.ext; rfl
  right_inv f := by funext i; apply Subtype.ext; rfl

private theorem weightRow_nonempty (n k w : ℕ) (hkn : k≤n) (hw : w≤k) :
    Nonempty (WeightRow n k w) := by
  let f : Fin w ↪ Fin n := ⟨Fin.castLE (hw.trans hkn), Fin.castLE_injective _⟩
  let U := GrowingSparseTransfer.stubSupport f
  have hU : U.card = w := GrowingSparseTransfer.stubSupport_card f
  have hball : supportMask U ∈ ball n k := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    change (maskSupport (supportMask U)).card ≤ k
    rw [maskSupport_supportMask, hU]
    exact hw
  refine ⟨⟨⟨supportMask U, hball⟩, ?_⟩⟩
  change (maskSupport (supportMask U)).card = w
  rw [maskSupport_supportMask, hU]

/-- The event indexed by a subset of rows has exactly the probability computed
by using those rows only, after conditioning on the full weight vector. -/
theorem fixed_weighted_subset_prob {I : Type*} [Fintype I] [DecidableEq I]
    (n k : ℕ) (s : I → ℕ) (S : Finset I) (hkn : k≤n) (hs : ∀ i, s i≤k) :
    (Fintype.card {f : OfficialFixedWeightRows n k s //
      (∑ i ∈ S, (f.val i : Vec n)) = target n} : ℝ) /
      Fintype.card (OfficialFixedWeightRows n k s) =
    (Fintype.card {f : OfficialFixedWeightRows n k (fun i : S => s i.val) //
      (∑ i, (f.val i : Vec n)) = target n} : ℝ) /
      Fintype.card (OfficialFixedWeightRows n k (fun i : S => s i.val)) := by
  classical
  have (i : I) : Nonempty (WeightRow n k (s i)) := weightRow_nonempty n k _ hkn (hs i)
  let e := weightRowsEquiv n k s
  let e' := weightRowsEquiv n k (fun i : S => s i.val)
  let E (f : (i : S) → WeightRow n k (s i.val)) : Prop :=
    (∑ i, ((f i).val : Vec n)) = target n
  let h₁ := Equiv.subtypeEquiv e
      (p := fun f => (∑ i ∈ S, (f.val i : Vec n)) = target n)
      (q := fun f => E (fun i : S => f i.val))
      (by
        intro f
        change (∑ i ∈ S, (f.val i : Vec n)) = target n ↔
          (∑ i : S, (f.val i.val : Vec n)) = target n
        rw [Finset.sum_coe_sort S (fun i => (f.val i : Vec n))])
  let h₂ := Equiv.subtypeEquiv e'
      (p := fun f => (∑ i, (f.val i : Vec n)) = target n)
      (q := E) (by intro f; rfl)
  rw [Fintype.card_congr h₁, Fintype.card_congr e,
    Fintype.card_congr h₂, Fintype.card_congr e']
  exact uniform_prob_pi_restrict S (fun i => WeightRow n k (s i)) E


end
end OMA.S_mo_243757.GrowingSparseLower
namespace OMA.S_mo_243757.GrowingSparseLower
open scoped BigOperators
noncomputable section

noncomputable def fixedWeightSpanProb (n k m : ℕ) (s : Fin m → ℕ) : ℝ := by
  classical
  exact (Fintype.card {f : OfficialFixedWeightRows n k s //
      target n ∈ Submodule.span (ZMod 2) (Set.range fun j => (f.val j : Vec n))} : ℝ) /
      Fintype.card (OfficialFixedWeightRows n k s)

/-- Conditional span-event union bound, grouped by subset size, in the exact
Hamming-ball model. Bounds for all selected row sets suffice. -/
theorem fixed_weighted_success_prob_le_grouped (n k m : ℕ) (s : Fin m → ℕ)
    (bound : ℕ → ℝ)
    (hbound : ∀ S : Finset (Fin m),
      (Fintype.card {f : OfficialFixedWeightRows n k s //
        (∑ i ∈ S, (f.val i : Vec n)) = target n} : ℝ) /
      Fintype.card (OfficialFixedWeightRows n k s) ≤ bound S.card) :
    fixedWeightSpanProb n k m s ≤
    ∑ j ∈ Finset.range (m+1), (m.choose j : ℝ)*bound j := by
  classical
  let A := OfficialFixedWeightRows n k s
  let P (f : A) : Prop :=
    target n ∈ Submodule.span (ZMod 2) (Set.range fun j => (f.val j : Vec n))
  let E (S : Finset (Fin m)) (f : A) : Prop := (∑ i ∈ S, (f.val i : Vec n)) = target n
  let U (S : Finset (Fin m)) : Finset A := Finset.univ.filter (E S)
  have hEq : (Finset.univ : Finset A).filter P =
      (Finset.univ : Finset (Finset (Fin m))).biUnion U := by
    ext f
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, U, P, E]
    exact mem_span_range_iff_subset_xor (fun i => (f.val i : Vec n)) (target n)
  have hcard := Finset.card_biUnion_le (s := (Finset.univ : Finset (Finset (Fin m)))) (t := U)
  have hcast : ((Finset.univ.filter P).card : ℝ) ≤
      ∑ S : Finset (Fin m), ((U S).card : ℝ) := by
    rw [hEq, ← Nat.cast_sum]
    exact_mod_cast hcard
  change (Fintype.card {f : A // P f} : ℝ)/Fintype.card A ≤ _
  rw [Fintype.card_subtype]
  calc
    _ ≤ (∑ S : Finset (Fin m), ((U S).card : ℝ))/Fintype.card A := by
        exact div_le_div_of_nonneg_right hcast (by positivity)
    _ ≤ ∑ S : Finset (Fin m), bound S.card := by
      rw [Finset.sum_div]
      apply Finset.sum_le_sum
      intro S _
      unfold U
      rw [← Fintype.card_subtype (E S)]
      exact hbound S
    _ = _ := by
      rw [show (Finset.univ : Finset (Finset (Fin m))) =
        (Finset.univ : Finset (Fin m)).powerset by ext t; simp]
      rw [Finset.sum_powerset]
      simp only [Finset.card_univ, Fintype.card_fin]
      apply Finset.sum_congr rfl
      intro j _
      calc
        ∑ S ∈ (Finset.univ : Finset (Fin m)).powersetCard j, bound S.card =
          ∑ _S ∈ (Finset.univ : Finset (Fin m)).powersetCard j, bound j := by
            apply Finset.sum_congr rfl
            intro S hS
            rw [(Finset.mem_powersetCard.mp hS).2]
        _ = _ := by simp [Finset.card_powersetCard]


end
end OMA.S_mo_243757.GrowingSparseLower
namespace OMA.S_mo_243757.GrowingSparseLower.Fourier
open scoped BigOperators
noncomputable section

/-- Uniform bound on the entire contribution of one small subset size (including
its binomial multiplicity and the collision-conditioning loss). -/
theorem small_regime_term_le_exp (n m k l L : ℕ) (hn : 0<n) (hm : m≤n)
    (hk : 18≤k) (hkn : 2*k≤n) (hl : 0<l) (hLlo : k*l≤3*L) (hLhi : L≤k*l)
    (hcut : ((k:ℝ)*l)/n ≤ Real.exp (-90)) :
    let r := (L+1)/2
    (m.choose l : ℝ) * (Real.exp (2*(l:ℝ)*(k:ℝ)^2/n) *
      (Real.exp (r:ℝ) * (((r:ℝ)/n)^(L-r)))) ≤ Real.exp (-2*(k:ℝ)*l) := by
  dsimp only
  let r := (L+1)/2
  let x : ℝ := ((k:ℝ)*l)/n
  let u : ℝ := (k:ℝ)*l
  have hnR : 0<(n:ℝ) := by exact_mod_cast hn
  have hlR : 0<(l:ℝ) := by exact_mod_cast hl
  have hkR : 0<(k:ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hx : 0<x := by dsimp [x]; positivity
  have hkl : 18*l≤k*l := Nat.mul_le_mul_right l hk
  have hL2 : 2≤L := by
    have hl1 : 1≤l := by omega
    nlinarith
  have hrL : r≤L := by dsimp [r]; omega
  have hLr : L≤3*(L-r) := by dsimp [r]; omega
  have hexp : k*l ≤ 18*(L-r-l) := by
    have hlr : l≤L-r := by omega
    omega
  have hlr : l≤L-r := by omega
  have hrx : (r:ℝ)/n ≤ x := by
    apply (div_le_div_iff_of_pos_right hnR).mpr
    exact_mod_cast hrL.trans hLhi
  have hrl : (r:ℝ) ≤ u := by
    dsimp [u]
    exact_mod_cast hrL.trans hLhi
  have hcond : 2*(l:ℝ)*(k:ℝ)^2/n≤u := by
    apply (div_le_iff₀ hnR).mpr
    have hkr : 2*(k:ℝ) ≤ n := by exact_mod_cast hkn
    dsimp [u]
    nlinarith [mul_nonneg (mul_pos hkR hlR).le (sub_nonneg.mpr hkr)]
  have hchoose : (m.choose l : ℝ) ≤ Real.exp u/x^l := by
    have hdiv : (n:ℝ)/l = (k:ℝ)/x := by
      dsimp [x]
      field_simp
    have hke : (k:ℝ) ≤ Real.exp ((k:ℝ)-1) := by
      have h := Real.add_one_le_exp ((k:ℝ)-1)
      linarith
    calc
      _ ≤ (n.choose l : ℝ) := by exact_mod_cast Nat.choose_le_choose l hm
      _ ≤ Real.exp (l:ℝ) * ((n:ℝ)/l)^l := choose_le_exp_mul_pow_div n l hl
      _ = (Real.exp (l:ℝ) * (k:ℝ)^l)/x^l := by rw [hdiv, div_pow, mul_div_assoc]
      _ ≤ (Real.exp (l:ℝ) * (Real.exp ((k:ℝ)-1))^l)/x^l := by
        gcongr
      _ = _ := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]
        congr 2
        dsimp [u]
        ring
  change (m.choose l : ℝ) * (Real.exp (2*(l:ℝ)*(k:ℝ)^2/n) *
      (Real.exp (r:ℝ) * (((r:ℝ)/n)^(L-r)))) ≤ Real.exp (-2*(k:ℝ)*l)
  calc
    _ ≤ (Real.exp u/x^l) * (Real.exp u * (Real.exp u * x^(L-r))) := by
      gcongr
    _ = Real.exp (3*u) * x^(L-r-l) := by
      have hsplit : L-r = l + (L-r-l) := by omega
      rw [hsplit,pow_add]
      have hsplit2 : l + (L-r-l) - l = L-r-l := by omega
      rw [hsplit2]
      have he3 : Real.exp (3*u) = Real.exp u * (Real.exp u * Real.exp u) := by
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1
        ring
      rw [he3]
      field_simp
    _ ≤ Real.exp (3*u) * (Real.exp (-90))^(L-r-l) := by
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.le hcut _) (Real.exp_nonneg _)
    _ = Real.exp (3*u+(L-r-l:ℕ)*(-90:ℝ)) := by
      rw [← Real.exp_nat_mul, Real.exp_add]
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      have hxE : (k:ℝ)*l ≤ 18*((L-r-l:ℕ):ℝ) := by exact_mod_cast hexp
      dsimp [u]
      linarith


end
end OMA.S_mo_243757.GrowingSparseLower.Fourier
namespace OMA.S_mo_243757.GrowingSparseLower
open scoped BigOperators
open _root_.OMA.S_mo_243757.GrowingSparseLower.Fourier
noncomputable section

/-- Probability of an XOR of selected rows, conditioned on the complete weight vector. -/
def fixedSubsetProb (n k m : ℕ) (s : Fin m → ℕ) (S : Finset (Fin m)) : ℝ :=
  (Nat.card {f : OfficialFixedWeightRows n k s //
    (∑ i ∈ S, (f.val i : Vec n)) = target n} : ℝ) /
    Nat.card (OfficialFixedWeightRows n k s)

theorem fixedSubsetProb_empty (n k m : ℕ) (s : Fin m → ℕ) (hn : 0<n) :
    fixedSubsetProb n k m s ∅ = 0 := by
  classical
  have h₀ : (0 : Vec n) ≠ target n := by
    intro h
    have h1 := congrFun h (⟨0,hn⟩ : Fin n)
    change (0 : ZMod 2) = target n ⟨0, hn⟩ at h1
    simp [target] at h1
  unfold fixedSubsetProb
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp [h₀]

theorem subset_weightBounds (k m : ℕ) (s : Fin m → ℕ) (S : Finset (Fin m))
    (hs : ∀ i, s i≤k) (hlo : ∀ i, k≤3*s i) :
    k*S.card ≤ 3*(∑ i : S, s i.val) ∧ (∑ i : S, s i.val) ≤ k*S.card := by
  constructor
  · have h : (∑ i : S, k) ≤ ∑ i : S, 3*s i.val :=
      Finset.sum_le_sum (fun i _ => hlo i.val)
    rw [← Finset.mul_sum] at h
    simpa [mul_comm, Fintype.card_coe] using h
  · have h : (∑ i : S, s i.val) ≤ ∑ i : S, k :=
      Finset.sum_le_sum (fun i _ => hs i.val)
    simpa [mul_comm, Fintype.card_coe] using h

theorem subset_small_summand (n k m : ℕ) (s : Fin m → ℕ) (S : Finset (Fin m))
    (hn : 0<n) (hm : m≤n) (hk : 18≤k) (hkn : 2*k≤n)
    (hs : ∀ i, s i≤k) (hlo : ∀ i, k≤3*s i) (hS : 0<S.card)
    (hcut : ((k:ℝ)*S.card)/n ≤ Real.exp (-90)) :
    (m.choose S.card : ℝ) * fixedSubsetProb n k m s S ≤ Real.exp (-2*(k:ℝ)*S.card) := by
  classical
  obtain ⟨hLlo,hLhi⟩ := subset_weightBounds k m s S hs hlo
  let L := ∑ i : S, s i.val
  have hL1 : 1≤L := by
    change k*S.card ≤ 3*L at hLlo
    have hpos : 0<k*S.card := Nat.mul_pos (show 0<k by omega) hS
    omega
  have hcut' : ((k:ℝ)*S.card)/n ≤ 1 := hcut.trans (by norm_num [Real.exp_le_one_iff])
  have hknS : k*S.card ≤ n := by
    have h0 : 0<(n:ℝ) := by exact_mod_cast hn
    have h := (div_le_iff₀ h0).mp hcut'
    norm_num at h
    exact_mod_cast h
  have hr : (L+1)/2≤n := by change L≤k*S.card at hLhi; omega
  have hb := fixed_rows_given_weights_prob_le_small n k (fun i : S => s i.val)
    hn hkn (fun i => hs i.val) hL1 hr
  rw [Fintype.card_coe] at hb
  have hre := fixed_weighted_subset_prob n k s S (by omega) hs
  unfold fixedSubsetProb
  simp only [← @Nat.card_eq_fintype_card] at hre hb
  rw [hre]
  refine (mul_le_mul_of_nonneg_left hb (by positivity)).trans ?_
  exact small_regime_term_le_exp n m k S.card L hn hm hk hkn hS hLlo hLhi hcut

private theorem geom_pow_le_of_exponent (n L : ℕ) {b q c : ℝ}
    (hq : 0<q) (hq1 : q≤1) (hL : c*n ≤ L) (hb : q^c ≤ b) :
    q^L ≤ b^n := by
  calc
    _ = q^(L:ℝ) := (Real.rpow_natCast _ _).symm
    _ ≤ q^(c*n) := Real.rpow_le_rpow_of_exponent_ge hq hq1 hL
    _ = (q^c)^n := by rw [Real.rpow_mul hq.le, Real.rpow_natCast]
    _ ≤ _ := pow_le_pow_left₀ (Real.rpow_nonneg hq.le _) hb n

theorem subset_mediumLarge_prob (n k m : ℕ) (s : Fin m → ℕ) (S : Finset (Fin m))
    (hn : 0<n) (hm : m≤n) (hkn : 2*k≤n) (hs : ∀ i, s i≤k)
    (a z b c : ℝ) (ha : 0<a) (ha1 : a<1/2) (hz : 0<z) (hz1 : z≤1)
    (hL : c*n ≤ ((∑ i : S, s i.val):ℕ))
    (hbase1 : (1-2*a)^c≤b) (hbase2 : ((1+z)/2)/z^a≤b) :
    fixedSubsetProb n k m s S ≤ 3 * Real.exp (2*(k:ℝ)^2) * b^n := by
  classical
  have hb := fixed_rows_given_weights_prob_le_fourier n k (fun i : S => s i.val)
    hn hkn (fun i => hs i.val) a z ha.le ha1.le hz hz1
  rw [Fintype.card_coe] at hb
  have hb1 : (1-2*a)^(∑ i : S, s i.val) ≤ b^n :=
    geom_pow_le_of_exponent n _ (by linarith) (by linarith) hL hbase1
  have hb2 : (((1+z)/2)/z^a)^n ≤ b^n :=
    pow_le_pow_left₀ (by positivity) hbase2 n
  have hsm : S.card ≤ m := by simpa using Finset.card_le_univ S
  have hsn : (S.card:ℝ) ≤ n := by exact_mod_cast hsm.trans hm
  have hnR : 0<(n:ℝ) := by exact_mod_cast hn
  have hexp : Real.exp (2*(S.card:ℝ)*(k:ℝ)^2/n) ≤ Real.exp (2*(k:ℝ)^2) := by
    apply Real.exp_le_exp.mpr
    apply (div_le_iff₀ hnR).mpr
    nlinarith [mul_nonneg (by positivity : 0≤2*(k:ℝ)^2) (sub_nonneg.mpr hsn)]
  have hre := fixed_weighted_subset_prob n k s S (by omega) hs
  unfold fixedSubsetProb
  simp only [← @Nat.card_eq_fintype_card] at hre hb
  rw [hre]
  refine hb.trans ?_
  calc
    _ ≤ Real.exp (2*(k:ℝ)^2) * (b^n + 2*b^n) := by
      exact mul_le_mul hexp (add_le_add hb1 (mul_le_mul_of_nonneg_left hb2 (by norm_num)))
        (add_nonneg (pow_nonneg (by linarith) _) (by positivity)) (by positivity)
    _ = _ := by ring


end
end OMA.S_mo_243757.GrowingSparseLower
namespace OMA.S_mo_243757.GrowingSparseLower.Fourier
open Filter
open scoped Topology BigOperators
noncomputable section

theorem exists_pos_cutoff_div_lt (A z g : ℝ) (hz : 0<z) (hA : A<g) :
    ∃ a : ℝ, 0<a ∧ a<1/2 ∧ A/z^a<g := by
  let f (x : ℝ) := A/z^x
  have hf : Continuous f := continuous_const.div (Real.continuous_const_rpow hz.ne')
    (fun x => (Real.rpow_pos_of_pos hz x).ne')
  have ho : IsOpen {x : ℝ | f x < g} := isOpen_lt hf continuous_const
  have h0 : (0:ℝ) ∈ {x : ℝ | f x < g} := by simpa [f] using hA
  obtain ⟨d, hd, h⟩ := Metric.eventually_nhds_iff.mp (IsOpen.eventually_mem ho h0)
  let a := min (d/2) (1/4)
  have ha : 0<a := lt_min (by linarith) (by norm_num)
  have ha1 : a<1/2 := (min_le_right _ _).trans_lt (by norm_num)
  have hdist : dist a 0<d := by
    rw [Real.dist_eq, sub_zero, abs_of_pos ha]
    exact (min_le_left _ _).trans_lt (by linarith)
  exact ⟨a, ha, ha1, h hdist⟩

theorem exists_fourier_pair_below (g : ℝ) (hg : 1/2<g) :
    ∃ a z : ℝ, 0<a ∧ a<1/2 ∧ 0<z ∧ z≤1 ∧ ((1+z)/2)/z^a<g := by
  let z := min (1/2) (g-1/2)
  have hz : 0<z := lt_min (by norm_num) (by linarith)
  have hz1 : z≤1 := (min_le_left _ _).trans (by norm_num)
  have ha0 : (1+z)/2<g := by linarith [min_le_right (1/2 : ℝ) (g-1/2)]
  obtain ⟨a,ha,ha1,h⟩ := exists_pos_cutoff_div_lt ((1+z)/2) z g hz ha0
  exact ⟨a,z,ha,ha1,hz,hz1,h⟩

theorem exists_middle_count_tilt (b : ℝ) (hb : 0<b) (hb1 : b<1) :
    ∃ d z : ℝ, 0<d ∧ d<1/2 ∧ 0<z ∧ z≤1 ∧
      ((1+z)/z^d)*b<1 := by
  let z := min (1/2) ((1/b-1)/2)
  have hl : 1<1/b := (lt_div_iff₀ hb).mpr (by simpa)
  have hz : 0<z := lt_min (by norm_num) (by linarith)
  have hz1 : z≤1 := (min_le_left _ _).trans (by norm_num)
  have h0 : (1+z)*b<1 := by
    apply (lt_div_iff₀ hb).mp
    dsimp [z]
    linarith [min_le_right (1/2 : ℝ) ((1/b-1)/2)]
  obtain ⟨a,ha,ha1,h⟩ := exists_pos_cutoff_div_lt ((1+z)*b) z 1 hz h0
  exact ⟨a,z,ha,ha1,hz,hz1,by convert h using 1; ring⟩


end
end OMA.S_mo_243757.GrowingSparseLower.Fourier
namespace OMA.S_mo_243757.GrowingSparseLower
open _root_.OMA.S_mo_243757.GrowingSparseLower.Fourier
open scoped BigOperators
noncomputable section

private theorem geom_positive_terms_le (v : ℝ) (hv : 0≤v) (hv1 : v<1) (m : ℕ) :
    (∑ l ∈ Finset.range (m+1), if 0<l then v^l else 0) ≤ v/(1-v) := by
  rw [Finset.sum_range_succ']
  simp only [Nat.zero_lt_succ, if_true, lt_irrefl, if_false, add_zero, pow_succ,
    ← Finset.sum_mul]
  have hs := (summable_geometric_of_lt_one hv hv1).sum_le_tsum
    (Finset.range m) (fun _ _ => by positivity)
  rw [tsum_geometric_of_lt_one hv hv1] at hs
  calc
    _ ≤ (1-v)⁻¹*v := mul_le_mul_of_nonneg_right hs hv
    _ = _ := by ring

private theorem middle_choose_cutoff_le (n m : ℕ) (d y : ℝ) (hm : m≤n)
    (hy : 0<y) (hy1 : y≤1) :
    (∑ l ∈ Finset.range (m+1), if (l:ℝ)≤d*n then (n.choose l : ℝ) else 0) ≤
      (((1+y)/y^d)^n) := by
  rw [← Finset.sum_filter]
  have hsub :
      (Finset.range (m+1)).filter (fun l : ℕ => (l:ℝ)≤d*n) ⊆
        (Finset.range (n+1)).filter (fun l : ℕ => (l:ℝ)≤d*n) := by
    intro l hl
    obtain ⟨hl1,hl2⟩ := Finset.mem_filter.mp hl
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr ((Finset.mem_range.mp hl1).trans_le (by omega)),hl2⟩
  calc
    _ ≤ ∑ j ∈ (Finset.range (n+1)).filter (fun l : ℕ => (l:ℝ)≤d*n),
        (n.choose j : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ ≤ (1+y)^n/y^(d*n) := choose_cutoff_real n d y hy hy1
    _ = _ := by rw [Real.rpow_mul hy.le, Real.rpow_natCast, div_pow]

private theorem sum_choose_real (m : ℕ) :
    (∑ j ∈ Finset.range (m+1), (m.choose j : ℝ)) = (2:ℝ)^m := by
  exact_mod_cast Nat.sum_range_choose m

/-- Uniform bound on a fixed good weight-vector fiber. All three summation
regimes are already combined; the free geometric parameters are later fixed
independently of n. -/
theorem fixed_weight_span_prob_le_three_regimes (n k m : ℕ) (s : Fin m → ℕ)
    (hn : 0<n) (hm : m≤n) (hk : 18≤k) (hkn : 2*k≤n)
    (hs : ∀ i, s i≤k) (hlo : ∀ i, k≤3*s i)
    (a z d y bM bH : ℝ) (ha : 0<a) (ha1 : a<1/2) (hz : 0<z) (hz1 : z≤1)
    (_hd : 0<d) (hy : 0<y) (hy1 : y≤1)
    (hM1 : (1-2*a)^(Real.exp (-90)/3) ≤ bM)
    (hM2 : ((1+z)/2)/z^a ≤ bM)
    (hH1 : (1-2*a)^(d*k/3) ≤ bH)
    (hH2 : ((1+z)/2)/z^a ≤ bH) :
    fixedWeightSpanProb n k m s ≤
      Real.exp (-2*(k:ℝ))/(1-Real.exp (-2*(k:ℝ))) +
      3 * Real.exp (2*(k:ℝ)^2) * ((((1+y)/y^d)*bM)^n +
        (2:ℝ)^m * bH^n) := by
  classical
  let v := Real.exp (-2*(k:ℝ))
  let C := 3 * Real.exp (2*(k:ℝ)^2)
  let Pm := C*bM^n
  let Ph := C*bH^n
  let cutoff (l : ℕ) : Prop := ((k:ℝ)*l)/n ≤ Real.exp (-90)
  let mid (l : ℕ) : Prop := (l:ℝ)≤d*n
  have : DecidablePred cutoff := Classical.decPred _
  have : DecidablePred mid := Classical.decPred _
  let B (l : ℕ) : ℝ := if l=0 then 0 else
    if cutoff l then v^l/(m.choose l : ℝ)
    else if mid l then Pm else Ph
  have hC : 0≤C := by dsimp [C]; positivity
  have hbM : 0≤bM := (by positivity : 0≤((1+z)/2)/z^a).trans hM2
  have hbH : 0≤bH := (by positivity : 0≤((1+z)/2)/z^a).trans hH2
  have hPm : 0≤Pm := by dsimp [Pm]; positivity
  have hPh : 0≤Ph := by dsimp [Ph]; positivity
  have hnR : 0<(n:ℝ) := by exact_mod_cast hn
  have hv : 0≤v := by dsimp [v]; positivity
  have hv1 : v<1 := by
    dsimp [v]
    rw [Real.exp_lt_one_iff]
    have hkR : (0:ℝ)<k := by exact_mod_cast (show 0<k by omega)
    linarith
  have hbound : ∀ S : Finset (Fin m), fixedSubsetProb n k m s S ≤ B S.card := by
    intro S
    by_cases h0 : S.card = 0
    · have he := Finset.card_eq_zero.mp h0
      subst S
      rw [fixedSubsetProb_empty n k m s hn]
      simp [B]
    · have hS : 0<S.card := Nat.pos_of_ne_zero h0
      simp only [B, if_neg h0]
      by_cases hcut : cutoff S.card
      · rw [if_pos hcut]
        apply (le_div_iff₀ (by exact_mod_cast Nat.choose_pos (show S.card ≤ m by simpa using Finset.card_le_univ S))).mpr
        calc
          _ = (m.choose S.card : ℝ) * fixedSubsetProb n k m s S := mul_comm _ _
          _ ≤ Real.exp (-2*(k:ℝ)*S.card) :=
            subset_small_summand n k m s S hn hm hk hkn hs hlo hS hcut
          _ = v^S.card := by
            dsimp [v]
            rw [← Real.exp_nat_mul]
            congr 1
            ring
      · rw [if_neg hcut]
        obtain ⟨hLlo,_⟩ := subset_weightBounds k m s S hs hlo
        have hLloR : (k:ℝ)*S.card ≤ 3*((∑ i : S,s i.val):ℕ) := by exact_mod_cast hLlo
        by_cases hmid : mid S.card
        · rw [if_pos hmid]
          have hcutR : Real.exp (-90)*(n:ℝ) < (k:ℝ)*S.card :=
            (lt_div_iff₀ hnR).mp (lt_of_not_ge hcut)
          have hL : Real.exp (-90)/3*(n:ℝ) ≤ ((∑ i : S,s i.val):ℕ) := by linarith
          exact subset_mediumLarge_prob n k m s S hn hm hkn hs a z bM _ ha ha1 hz hz1 hL hM1 hM2
        · rw [if_neg hmid]
          have hl : d*(n:ℝ) < (S.card:ℝ) := lt_of_not_ge hmid
          have hk0 : 0≤(k:ℝ) := by positivity
          have hL : d*(k:ℝ)/3*(n:ℝ) ≤ ((∑ i : S,s i.val):ℕ) := by
            nlinarith [mul_le_mul_of_nonneg_left hl.le hk0]
          exact subset_mediumLarge_prob n k m s S hn hm hkn hs a z bH _ ha ha1 hz hz1 hL hH1 hH2
  have hbig := fixed_weighted_success_prob_le_grouped n k m s B (fun S => by
    simpa only [fixedSubsetProb, ← Nat.card_eq_fintype_card] using hbound S)
  refine hbig.trans ?_
  have hadd : (∑ l ∈ Finset.range (m+1), (m.choose l : ℝ)*B l) ≤
      ∑ l ∈ Finset.range (m+1),
        (((if 0<l then v^l else 0)+(if mid l then (n.choose l : ℝ)*Pm else 0)) +
          (m.choose l : ℝ)*Ph) := by
    apply Finset.sum_le_sum
    intro l hl
    have hlm : l ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp hl)
    by_cases h0 : l = 0
    · simp only [B, if_pos h0, mul_zero]
      positivity
    · have hlp : 0<l := Nat.pos_of_ne_zero h0
      simp only [B, if_neg h0, if_pos hlp]
      by_cases hcut : cutoff l
      · rw [if_pos hcut]
        have hch : (m.choose l : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hlm).ne'
        have hcancel : (m.choose l : ℝ) * (v^l/(m.choose l : ℝ)) = v^l := by field_simp
        rw [hcancel]
        have hM : 0 ≤ (if mid l then (n.choose l : ℝ)*Pm else 0) := by split <;> positivity
        linarith [mul_nonneg (Nat.cast_nonneg (m.choose l) : 0≤(m.choose l:ℝ)) hPh]
      · rw [if_neg hcut]
        by_cases hmid : mid l
        · rw [if_pos hmid, if_pos hmid]
          have hc : (m.choose l : ℝ)*Pm≤ (n.choose l : ℝ)*Pm :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.choose_le_choose l hm) hPm
          linarith [pow_nonneg hv l, mul_nonneg (Nat.cast_nonneg (m.choose l) : 0≤(m.choose l:ℝ)) hPh]
        · rw [if_neg hmid, if_neg hmid]
          linarith [pow_nonneg hv l]
  refine hadd.trans ?_
  simp only [Finset.sum_add_distrib]
  have hmid_eq : (∑ l ∈ Finset.range (m+1), if mid l then (n.choose l : ℝ)*Pm else 0) =
      (∑ l ∈ Finset.range (m+1), if mid l then (n.choose l : ℝ) else 0)*Pm := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hh : mid j <;> simp [hh]
  rw [hmid_eq, ← Finset.sum_mul, sum_choose_real]
  have hml := mul_le_mul_of_nonneg_right (middle_choose_cutoff_le n m d y hm hy hy1) hPm
  have hgeo := geom_positive_terms_le v hv hv1 m
  calc
    _ ≤ v/(1-v) + (((1+y)/y^d)^n)*Pm + (2:ℝ)^m*Ph := by
      apply add_le_add (add_le_add hgeo ?_) le_rfl
      refine le_trans (le_of_eq (congrArg (fun x : ℝ => x * Pm) ?_)) hml
      apply Finset.sum_congr rfl
      intro j _
      by_cases h : (j:ℝ)≤d*n <;> simp [mid,h]
    _ = _ := by
      dsimp [v, Pm, Ph, C]
      rw [mul_pow]
      ring


end
end OMA.S_mo_243757.GrowingSparseLower

namespace OMA.S_mo_243757.GrowingSparseLower
open Filter
open _root_.OMA.S_mo_243757.GrowingSparseLower.Fourier
open scoped Topology
noncomputable section

theorem exists_three_regime_parameters (A : ℝ) (hA0 : 0≤A) (hA : A < 1) :
    ∃ a z d y bM bH : ℝ, 0<a ∧ a<1/2 ∧ 0<z ∧ z≤1 ∧ 0<d ∧ 0<y ∧ y≤1 ∧
      (1-2*a)^(Real.exp (-90)/3)≤bM ∧ ((1+z)/2)/z^a≤bM ∧
      ((1+z)/2)/z^a≤bH ∧ 0<bH ∧
      ((1+y)/y^d)*bM<1 ∧ (2:ℝ)^A*bH<1 := by
  let g := ((2:ℝ)^A)⁻¹
  have h2 : 0<(2:ℝ)^A := by positivity
  have hg : 1/2<g := by
    dsimp [g]
    rw [← one_div, lt_div_iff₀ h2]
    have hh := Real.rpow_lt_rpow_of_exponent_lt (show (1:ℝ)<2 by norm_num) hA
    rw [Real.rpow_one] at hh
    linarith
  obtain ⟨a,z,ha,ha1,hz,hz1,hB⟩ := exists_fourier_pair_below g hg
  let B := ((1+z)/2)/z^a
  let bH := (B+g)/2
  let bM := max B ((1-2*a)^(Real.exp (-90)/3))
  have hBpos : 0<B := by dsimp [B]; positivity
  have hg1 : 0<g := by linarith
  have hBH : B≤bH := by dsimp [bH]; change B<g at hB; linarith
  have hHpos : 0<bH := hBpos.trans_le hBH
  have hHg : bH<g := by dsimp [bH]; change B<g at hB; linarith
  have hH : (2:ℝ)^A*bH<1 := by
    have h := mul_lt_mul_of_pos_left hHg h2
    simpa [g, h2.ne'] using h
  have hbMpos : 0<bM := hBpos.trans_le (le_max_left _ _)
  have hbM1 : bM<1 := by
    dsimp [bM]
    apply max_lt
    · unfold B
      have h21 : 1≤(2:ℝ)^A := Real.one_le_rpow (by norm_num) hA0
      have hgL : g≤1 := inv_le_one_of_one_le₀ h21
      exact hB.trans_le hgL
    · exact Real.rpow_lt_one (by linarith) (by linarith) (by positivity)
  obtain ⟨d,y,hd,_hd1,hy,hy1,hh⟩ := exists_middle_count_tilt bM hbMpos hbM1
  exact ⟨a,z,d,y,bM,bH,ha,ha1,hz,hz1,hd,hy,hy1,le_max_right _ _,le_max_left _ _,hBH,hHpos,hh,hH⟩

end
end OMA.S_mo_243757.GrowingSparseLower


namespace OMA.S_mo_243757.GrowingSparseLower
open Filter
open scoped Topology
noncomputable section

theorem fixed_weight_span_prob_eventually_small (k m : ℕ → ℕ) (A : ℝ)
    (hA0 : 0≤A) (hA : A<1)
    (hk : Tendsto k atTop atTop)
    (hk2 : Tendsto (fun n : ℕ => ((k n:ℝ)^2 / n)) atTop (𝓝 0))
    (hkn : ∀ᶠ n in atTop, 2*k n≤n)
    (hm : ∀ᶠ n in atTop, (m n:ℝ)≤A*n) :
    ∀ ε>0, ∀ᶠ n in atTop, ∀ s : Fin (m n) → ℕ,
      (∀ i, s i≤k n) → (∀ i, k n≤3*s i) → fixedWeightSpanProb n (k n) (m n) s ≤ ε := by
  obtain ⟨a,z,d,y,bM,bH,ha,ha1,hz,hz1,hd,hy,hy1,hM1,hM2,hH2,hHpos,hrM,hrH⟩ :=
    exists_three_regime_parameters A hA0 hA
  let q := 1-2*a
  let rM := ((1+y)/y^d)*bM
  let rH := (2:ℝ)^A*bH
  let r := max rM rH
  have hrM0 : 0≤rM := by
    dsimp [rM]
    have hbM : 0≤bM := (by positivity : 0≤((1+z)/2)/z^a).trans hM2
    positivity
  have hrH0 : 0<rH := by dsimp [rH]; positivity
  have hr0 : 0<r := hrH0.trans_le (le_max_right _ _)
  have hr1 : r<1 := max_lt hrM hrH
  let D := (1+r⁻¹)/2
  have hD : 1<D := by
    dsimp [D]
    have hh : 1<r⁻¹ := by rw [← one_div, lt_div_iff₀ hr0]; simpa
    linarith
  have hDr : D*r<1 := by
    dsimp [D]
    field_simp [hr0.ne']
    nlinarith
  have hdiff : Tendsto (fun n : ℕ => Real.exp (2*((k n:ℝ)^2/n))) atTop (𝓝 1) := by
    have hh : Tendsto (fun n : ℕ => (2:ℝ)*((k n:ℝ)^2/n)) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul hk2
    simpa [Function.comp_def] using (Real.continuous_exp.continuousAt.tendsto.comp hh)
  have hD_ev := hdiff.eventually (gt_mem_nhds hD)
  have hq : 0<q := by dsimp [q]; linarith
  have hq1 : q<1 := by dsimp [q]; linarith
  have hq_lim := tendsto_pow_atTop_nhds_zero_of_lt_one hq.le hq1
  obtain ⟨J,hJ⟩ := eventually_atTop.mp (hq_lim.eventually (gt_mem_nhds hHpos))
  obtain ⟨K,hK⟩ := exists_nat_ge ((J:ℝ)*3/d)
  have hH1ev : ∀ᶠ n in atTop, q^(d*(k n:ℝ)/3)≤bH := by
    filter_upwards [hk.eventually_ge_atTop K] with n hnK
    have hknK : (K:ℝ)≤k n := by exact_mod_cast hnK
    have hJk : (J:ℝ)≤d*(k n:ℝ)/3 := by
      rw [le_div_iff₀ (show (0:ℝ)<3 by norm_num)]
      have hh := (div_le_iff₀ hd).mp (hK.trans hknK)
      linarith
    exact (Real.rpow_le_rpow_of_exponent_ge hq hq1.le hJk).trans
      (by rw [Real.rpow_natCast]; exact (hJ J le_rfl).le)
  have hG : Tendsto (fun n : ℕ => Real.exp (-2*(k n:ℝ))) atTop (𝓝 0) := by
    have ht : Tendsto (fun n : ℕ => (Real.exp (-2))^(k n)) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos _).le (by simp)).comp hk
    simpa [← Real.exp_nat_mul, mul_comm] using ht
  have hGdiv : Tendsto (fun n : ℕ => Real.exp (-2*(k n:ℝ))/(1-Real.exp (-2*(k n:ℝ))))
      atTop (𝓝 0) := by
    have hh := hG.div (tendsto_const_nhds.sub hG) (by norm_num : (1:ℝ)-0≠0)
    convert hh using 1 <;> simp [Pi.div_def]
  have hP : Tendsto (fun n : ℕ => 6*(D*r)^n) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul
      (tendsto_pow_atTop_nhds_zero_of_lt_one (mul_nonneg (by linarith) hr0.le) hDr :
        Tendsto (fun n : ℕ => (D*r)^n) atTop (𝓝 0))
  intro ε hε
  have hEv := (hGdiv.add hP).eventually (gt_mem_nhds (show (0:ℝ)+0<ε by simpa))
  filter_upwards [eventually_ge_atTop 1, hk.eventually_ge_atTop 18, hkn, hm, hD_ev, hH1ev, hEv]
    with n hn hk18 hkn' hm' hD' hH1' hε' s hs hlo
  have hn0 : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have hmN : m n≤n := by
    have hh : (m n:ℝ)≤n := hm'.trans (by nlinarith [mul_nonneg (sub_nonneg.mpr hA.le) hn0.le])
    exact_mod_cast hh
  refine (fixed_weight_span_prob_le_three_regimes n (k n) (m n) s
    (by omega) hmN hk18 hkn' hs hlo a z d y bM bH ha ha1 hz hz1 hd hy hy1 hM1 hM2 hH1' hH2).trans ?_
  have hH : (2:ℝ)^(m n)*bH^n ≤ rH^n := by
    rw [show rH^n = ((2:ℝ)^A)^n*bH^n by rw [show rH = _ by rfl, mul_pow]]
    apply mul_le_mul_of_nonneg_right _ (pow_nonneg hHpos.le _)
    rw [← Real.rpow_natCast (2:ℝ) (m n), ← Real.rpow_natCast ((2:ℝ)^A) n,
      ← Real.rpow_mul (by norm_num : (0:ℝ)≤2)]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hm'
  have hE : Real.exp (2*(k n:ℝ)^2) ≤ D^n := by
    have heq : Real.exp (2*((k n:ℝ)^2/n)) ^ n = Real.exp (2*(k n:ℝ)^2) := by
      rw [← Real.exp_nat_mul]
      congr 1
      field_simp
    rw [← heq]
    exact pow_le_pow_left₀ (Real.exp_pos _).le hD'.le n
  have hMle : rM^n≤r^n := pow_le_pow_left₀ hrM0 (le_max_left _ _) _
  have hHle : (2:ℝ)^(m n)*bH^n≤r^n := hH.trans (pow_le_pow_left₀ hrH0.le (le_max_right _ _) _)
  have hbnd : 3 * Real.exp (2*(k n:ℝ)^2) * (rM^n+(2:ℝ)^(m n)*bH^n) ≤ 6*(D*r)^n := by
    calc
      _ ≤ (3*D^n)*(r^n+r^n) := by
        exact mul_le_mul (mul_le_mul_of_nonneg_left hE (by norm_num))
          (add_le_add hMle hHle) (by positivity) (by positivity)
      _ = _ := by rw [mul_pow]; ring
  exact (add_le_add_right hbnd _).trans hε'.le

end
end OMA.S_mo_243757.GrowingSparseLower


namespace OMA.S_mo_243757.GrowingSparseLower
open Filter
open scoped Topology Asymptotics

theorem log_sparsity_tendsto_atTop (k : ℕ → ℕ)
    (hlog : (fun n : ℕ => (k n:ℝ)) =Θ[atTop] (fun n : ℕ => Real.log n)) :
    Tendsto k atTop atTop := by
  have hnat : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hln := Real.tendsto_log_atTop.comp hnat
  obtain ⟨C, hC, hrev⟩ := hlog.isBigO_symm.exists_nonneg
  apply tendsto_atTop.2
  intro N
  filter_upwards [hln.eventually (eventually_gt_atTop (C*(N:ℝ))), hrev.bound,
    eventually_ge_atTop (1:ℕ)] with n hn h hn1
  change C*(N:ℝ)<Real.log n at hn
  have hn1R : (1:ℝ)≤n := by exact_mod_cast hn1
  rw [Real.norm_of_nonneg (Real.log_nonneg hn1R), Real.norm_of_nonneg (Nat.cast_nonneg _)] at h
  by_contra! hh
  have hhR : (k n:ℝ)≤N := by exact_mod_cast hh.le
  exact (not_lt_of_ge (h.trans (mul_le_mul_of_nonneg_left hhR hC))) hn

theorem log_sparsity_sq_div_tendsto_zero (k : ℕ → ℕ)
    (hlog : (fun n : ℕ => (k n:ℝ)) =Θ[atTop] (fun n : ℕ => Real.log n)) :
    Tendsto (fun n : ℕ => ((k n:ℝ)^2/n)) atTop (𝓝 0) := by
  have hnat : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hsm : (fun n : ℕ => (k n : ℝ)) =o[atTop] (fun n : ℕ => (n:ℝ) ^ (1/2:ℝ)) :=
    hlog.isBigO.trans_isLittleO
      ((isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1/2)).comp_tendsto hnat)
  have hr : Tendsto (fun n : ℕ => ((k n:ℝ)/√(n:ℝ))) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.2
    intro ε hε
    filter_upwards [hsm.bound (half_pos hε), eventually_gt_atTop (0:ℕ)] with n h hn
    have hnR : (0:ℝ)<n := by exact_mod_cast hn
    have hsq : 0<√(n:ℝ) := Real.sqrt_pos.2 hnR
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg
      (Real.rpow_nonneg hnR.le _), ← Real.sqrt_eq_rpow] at h
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
    exact ((div_le_iff₀ hsq).mpr h).trans_lt (half_lt_self hε)
  have h := hr.pow 2
  simpa only [div_pow, Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) _), zero_pow (by decide : (2:ℕ)≠0)] using h

end OMA.S_mo_243757.GrowingSparseLower


namespace OMA.S_mo_243757.Shell
open Filter
open scoped BigOperators Asymptotics

theorem choose_step_mul_le (n k j : ℕ) (h : j < k) :
    n.choose j * (n-k) ≤ n.choose (j+1) * k := by
  calc
    _ ≤ n.choose j * (n-j) := Nat.mul_le_mul_left _ (by omega)
    _ = n.choose (j+1) * (j+1) := (Nat.choose_succ_right_eq n j).symm
    _ ≤ _ := Nat.mul_le_mul_left _ (by omega)

theorem choose_jump_mul_le (n k j d : ℕ) (h : j+d ≤ k) :
    n.choose j * (n-k)^d ≤ n.choose (j+d) * k^d := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hi := ih (by omega)
    have hs := choose_step_mul_le n k (j+d) (by omega)
    calc
      _ = (n.choose j * (n-k)^d) * (n-k) := by rw [pow_succ, mul_assoc]
      _ ≤ (n.choose (j+d) * k^d) * (n-k) := Nat.mul_le_mul_right _ hi
      _ = (n.choose (j+d) * (n-k)) * k^d := by ac_rfl
      _ ≤ (n.choose (j+d+1) * k) * k^d := Nat.mul_le_mul_right _ hs
      _ = _ := by rw [pow_succ', ← Nat.add_assoc, mul_assoc]

theorem choose_low_mul_cube_le (n k j : ℕ) (hk : 0 < k) (hj : j+6 ≤ k)
    (hr : k^2*n ≤ (n-k)^2) : n.choose j * n^3 ≤ n.choose (j+6) := by
  have hp := Nat.pow_le_pow_left hr 3
  have hq : n^3 * k^6 ≤ (n-k)^6 := by
    convert hp using 1 <;> ring
  have hc := choose_jump_mul_le n k j 6 hj
  have hh : (n.choose j * n^3) * k^6 ≤ n.choose (j+6) * k^6 := by
    calc
      _ = n.choose j * (n^3*k^6) := by rw [mul_assoc]
      _ ≤ n.choose j * (n-k)^6 := Nat.mul_le_mul_left _ hq
      _ ≤ _ := hc
  exact Nat.le_of_mul_le_mul_right hh (by positivity)

theorem choose_low_sum_mul_cube_le (n k : ℕ) (hk : 12 ≤ k)
    (hr : k^2*n ≤ (n-k)^2) :
    (∑ j ∈ Finset.range (k/2), n.choose j) * n^3 ≤
      ∑ j ∈ Finset.range (k+1), n.choose j := by
  let A := Finset.range (k/2)
  let shift : ℕ ↪ ℕ := ⟨fun j => j+6, fun _ _ h => Nat.add_right_cancel h⟩
  have hsub : A.map shift ⊆ Finset.range (k+1) := by
    intro j hj
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hj
    simp only [A, Finset.mem_range] at hi
    rw [Finset.mem_range]
    change i+6 < k+1
    omega
  calc
    _ = ∑ j ∈ A, n.choose j * n^3 := by rw [Finset.sum_mul]
    _ ≤ ∑ j ∈ A, n.choose (j+6) := by
      apply Finset.sum_le_sum
      intro j hj
      simp only [A, Finset.mem_range] at hj
      exact choose_low_mul_cube_le n k j (by omega) (by omega) hr
    _ = ∑ j ∈ A.map shift, n.choose j := by rw [Finset.sum_map]; rfl
    _ ≤ _ := Finset.sum_le_sum_of_subset hsub

end OMA.S_mo_243757.Shell


namespace OMA.S_mo_243757
namespace Shell

open Filter
open GrowingSparseLower.Fourier
open scoped BigOperators Asymptotics
noncomputable section

abbrev weight {n : ℕ} (v : Vec n) : ℕ := (maskSupport v).card

theorem ball_weight_eq {n k j : ℕ} (hj : j ≤ k) :
    ((ball n k).filter (fun v => weight v = j)).card = n.choose j := by
  classical
  let e := (maskSupportEquiv n).toEmbedding
  have hm : ((ball n k).filter (fun v => weight v = j)).map e =
      Finset.powersetCard j (Finset.univ : Finset (Fin n)) := by
    ext S
    rw [Finset.mem_map, Finset.mem_powersetCard]
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact ⟨Finset.subset_univ _, (Finset.mem_filter.mp hv).2⟩
    · rintro ⟨_, hS⟩
      refine ⟨supportMask S, ?_, maskSupport_supportMask S⟩
      rw [Finset.mem_filter]
      have hval : weight (supportMask (n := n) S) = j := by
        change (maskSupport (supportMask S)).card = j
        rwa [maskSupport_supportMask]
      exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hval.trans_le hj⟩, hval⟩
  have h := congrArg Finset.card hm
  simpa using h

theorem ball_weight_lt_card (n k b : ℕ) (hb : b ≤ k+1) :
    ((ball n k).filter (fun v => weight v < b)).card =
      ∑ j ∈ Finset.range b, n.choose j := by
  classical
  have hf := Finset.sum_card_fiberwise_eq_card_filter (ball n k) (Finset.range b) weight
  simp only [Finset.mem_range] at hf
  rw [← hf]
  apply Finset.sum_congr rfl
  intro j hj
  exact ball_weight_eq (by have := Finset.mem_range.mp hj; omega)

theorem low_ball_card_bound (n k : ℕ) (hk : 12 ≤ k)
    (hr : k^2*n ≤ (n-k)^2) :
    ((ball n k).filter (fun v => weight v < k/2)).card * n^3 ≤
      (ball n k).card := by
  classical
  rw [ball_weight_lt_card n k (k/2) (by omega)]
  have hf : ((ball n k).filter (fun v => weight v < k+1)) = ball n k := by
    apply Finset.filter_true_of_mem
    intro v hv
    exact Nat.lt_succ_of_le (Finset.mem_filter.mp hv).2
  have ht := ball_weight_lt_card n k (k+1) le_rfl
  rw [hf] at ht
  rw [ht]
  exact choose_low_sum_mul_cube_le n k hk hr

end
end Shell
end OMA.S_mo_243757


namespace OMA.S_mo_243757.Shell
open Filter
open scoped BigOperators Asymptotics
noncomputable section

theorem card_filter_ball_type (n k : ℕ) (p : Vec n → Prop) [DecidablePred p] :
    Fintype.card {v : ball n k // p v} = ((ball n k).filter p).card := by
  classical
  let e : {v : ball n k // p v} ≃ ((ball n k).filter p : Finset (Vec n)) :=
    { toFun := fun v => ⟨v.val.val, Finset.mem_filter.mpr ⟨v.val.property, v.property⟩⟩
      invFun := fun v => ⟨⟨v.val, (Finset.mem_filter.mp v.property).1⟩,
        (Finset.mem_filter.mp v.property).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr e, Fintype.card_coe]

theorem card_rows_single (t : ℕ) {B : Type*} [Fintype B] (p : B → Prop) [DecidablePred p]
    (i : Fin t) : ((Finset.univ : Finset (Fin t → B)).filter (fun f => p (f i))).card =
      Fintype.card {b : B // p b} *
      Fintype.card B ^ Fintype.card {j : Fin t // j ≠ i} := by
  classical
  let e := Equiv.piSplitAt i (fun _ : Fin t => B)
  let ep : {f : Fin t → B // p (f i)} ≃ {z : B × ({j : Fin t // j ≠ i} → B) // p z.1 ∧ True} :=
    Equiv.subtypeEquiv e (fun f => by simp [e, Equiv.piSplitAt])
  let eprod : {z : B × ({j : Fin t // j ≠ i} → B) // p z.1 ∧ True} ≃
      {b : B // p b} × ({j : Fin t // j ≠ i} → B) :=
    { toFun := fun z => (⟨z.val.1, z.property.1⟩, z.val.2)
      invFun := fun z => ⟨(z.1.val, z.2), ⟨z.1.property, trivial⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have h := Fintype.card_congr (ep.trans eprod)
  rw [Fintype.card_subtype] at h
  rw [h, Fintype.card_prod, Fintype.card_fun]

theorem low_rows_card_mul_le (n k t : ℕ) (hk : 12 ≤ k)
    (hr : k^2*n ≤ (n-k)^2) :
    (((Finset.univ : Finset (Fin t → ball n k)).filter
      (fun f => ∃ i, weight (f i : Vec n) < k/2)).card) * n^3 ≤ t * (ball n k).card^t := by
  classical
  let B := ball n k
  let p : B → Prop := fun v => weight (v : Vec n) < k/2
  let A (i : Fin t) := ((Finset.univ : Finset (Fin t → B)).filter (fun f => p (f i)))
  have hu : ((Finset.univ : Finset (Fin t → B)).filter (fun f => ∃ i, p (f i))) =
      Finset.univ.biUnion A := by ext f; simp [A]
  change ((Finset.univ : Finset (Fin t → B)).filter (fun f => ∃ i, p (f i))).card * n^3 ≤ t * B.card^t
  rw [hu]
  apply (Nat.mul_le_mul_right _ Finset.card_biUnion_le).trans
  rw [Finset.sum_mul]
  calc
    _ ≤ ∑ _i : Fin t, B.card ^ t := by
      apply Finset.sum_le_sum
      intro i _
      have hc : Fintype.card {j : Fin t // j ≠ i} = t-1 := by
        simp
      have hrow := card_rows_single t p i
      simp only [hc, Fintype.card_coe] at hrow
      have hp : Fintype.card {v : B // p v} * n^3 ≤ B.card := by
        rw [card_filter_ball_type n k (fun v => weight v < k/2)]
        exact low_ball_card_bound n k hk hr
      change (A i).card * n^3 ≤ _
      rw [hrow, mul_right_comm]
      have he : t - 1 + 1 = t := by have := i.isLt; omega
      calc
        _ ≤ B.card * B.card^(t-1) := Nat.mul_le_mul_right _ hp
        _ = _ := by rw [← pow_succ', he]
    _ = _ := by simp


end
end OMA.S_mo_243757.Shell


namespace OMA.S_mo_243757.Shell
open Filter
open scoped BigOperators Asymptotics
noncomputable section

/-- The original ball sampling, before conditioning on row weights. -/
noncomputable def badShellProb (n k t : ℕ) : ℝ := by
  classical
  exact (((Finset.univ : Finset (Fin t → ball n k)).filter
    (fun f => ∃ i, weight (f i : Vec n) < k/2)).card : ℝ) / (ball n k).card^t

theorem badShellProb_nonneg (n k t : ℕ) : 0 ≤ badShellProb n k t := by
  unfold badShellProb
  positivity

theorem badShellProb_le (n k t : ℕ) (hn : 0 < n) (ht : t ≤ n)
    (hk : 12 ≤ k) (hr : k^2*n ≤ (n-k)^2) :
    badShellProb n k t ≤ ((n:ℝ)⁻¹)^2 := by
  classical
  let A := (((Finset.univ : Finset (Fin t → ball n k)).filter
    (fun f => ∃ i, weight (f i : Vec n) < k/2)).card : ℝ)
  let B := ((ball n k).card : ℝ)^t
  have hA : A * (n : ℝ)^3 ≤ (t : ℝ) * B := by
    dsimp [A, B]
    exact_mod_cast low_rows_card_mul_le n k t hk hr
  have hB : 0 < B := by
    exact pow_pos (by exact_mod_cast Finset.card_pos.mpr ⟨target n, target_mem_ball hn (by omega)⟩) _
  have hnR : 0 < (n:ℝ) := by exact_mod_cast hn
  have htR : (t:ℝ) ≤ n := by exact_mod_cast ht
  have hC := hA.trans (mul_le_mul_of_nonneg_right htR hB.le)
  have hD : A * (n:ℝ)^2 ≤ B := by
    apply le_of_mul_le_mul_right _ hnR
    nlinarith only [hC]
  change A/B ≤ _
  rw [inv_pow]
  apply (div_le_iff₀ hB).2
  rw [← div_eq_inv_mul]
  exact (le_div_iff₀ (by positivity : 0 < (n:ℝ)^2)).2 hD

theorem good_shell_hypotheses (k : ℕ → ℕ)
    (hlog : (fun n => (k n : ℝ)) =Θ[atTop] (fun n : ℕ => Real.log n)) :
    ∀ᶠ n : ℕ in atTop, 12 ≤ k n ∧ 2*k n ≤ n ∧ (k n)^2*n ≤ (n-k n)^2 := by
  have hnat : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hln := Real.tendsto_log_atTop.comp hnat
  obtain ⟨C, hC, hrev⟩ := hlog.isBigO_symm.exists_nonneg
  have he : ∀ᶠ n : ℕ in atTop, C*12 < Real.log n :=
    hln.eventually (eventually_gt_atTop _)
  have hsm : (fun n : ℕ => (k n : ℝ)) =o[atTop] (fun n : ℕ => (n:ℝ) ^ (1/2:ℝ)) :=
    hlog.isBigO.trans_isLittleO ((isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1/2)).comp_tendsto hnat)
  filter_upwards [he, hrev.bound, hsm.bound (by norm_num : (0:ℝ) < 1/2),
      eventually_gt_atTop (0:ℕ)] with n hn hb hs hn0
  have hnR : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hkR : 0 ≤ (k n:ℝ) := Nat.cast_nonneg _
  have hk12 : 12 ≤ k n := by
    rw [Real.norm_of_nonneg hkR, Real.norm_of_nonneg (Real.log_nonneg hnR)] at hb
    by_contra! h
    have hh : (k n:ℝ) ≤ 12 := by exact_mod_cast h.le
    exact (not_lt_of_ge (hb.trans (mul_le_mul_of_nonneg_left hh hC))) hn
  rw [Real.norm_of_nonneg hkR, Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _),
    ← Real.sqrt_eq_rpow] at hs
  have hsq := Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) n)
  have hsqrt : 0 ≤ √(n:ℝ) := Real.sqrt_nonneg _
  have hf₁ : 0 ≤ √(n:ℝ)-2*(k n:ℝ) := by linarith
  have hf₂ : 0 ≤ √(n:ℝ)+2*(k n:ℝ) := by positivity
  have hh := mul_nonneg hf₁ hf₂
  have hk2 : 4*(k n:ℝ)^2 ≤ n := by nlinarith only [hh, hsq]
  have hsqrtle : √(n:ℝ) ≤ n := by
    calc
      √(n:ℝ) ≤ √((n:ℝ)^2) := Real.sqrt_le_sqrt (by nlinarith [mul_nonneg (sub_nonneg.mpr hnR) (Nat.cast_nonneg (α:=ℝ) n)])
      _ = n := Real.sqrt_sq (Nat.cast_nonneg _)
  have hkn : 2*(k n:ℝ) ≤ n := by linarith
  have hknN : 2*k n ≤ n := by exact_mod_cast hkn
  have hr : (k n:ℝ)^2*(n:ℝ) ≤ ((n:ℝ)-k n)^2 := by
    have h₁ := mul_le_mul_of_nonneg_right hk2 (Nat.cast_nonneg (α:=ℝ) n)
    have h₂ := mul_nonneg (show 0 ≤ 2*((n:ℝ)-k n)-n by linarith)
      (show 0 ≤ 2*((n:ℝ)-k n)+n by linarith)
    nlinarith only [h₁, h₂]
  refine ⟨hk12, hknN, ?_⟩
  have heq : ((n-k n:ℕ):ℝ) = (n:ℝ)-k n := Nat.cast_sub (by omega)
  rw [← heq] at hr
  exact_mod_cast hr

theorem badShellProb_tendsto_zero (k t : ℕ → ℕ)
    (hlog : (fun n => (k n : ℝ)) =Θ[atTop] (fun n : ℕ => Real.log n))
    (ht : ∀ᶠ n : ℕ in atTop, t n ≤ n) :
    Tendsto (fun n => badShellProb n (k n) (t n)) atTop (nhds 0) := by
  have H : Tendsto (fun n : ℕ => ((n:ℝ)⁻¹)^2) atTop (nhds 0) := by
    simpa using (tendsto_natCast_atTop_atTop (R:=ℝ)).inv_tendsto_atTop.pow 2
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds H
  · exact Eventually.of_forall fun n => badShellProb_nonneg n (k n) (t n)
  · filter_upwards [good_shell_hypotheses k hlog, ht, eventually_gt_atTop (0:ℕ)] with n hk htn hn
    exact badShellProb_le n (k n) (t n) hn htn hk.1 hk.2.2


end
end OMA.S_mo_243757.Shell


namespace OMA.S_mo_243757.Shell
open Filter
open scoped BigOperators
noncomputable section

/-- Disintegration of a finite count over any statistic, with a uniform bound on each good fiber. -/
theorem uniform_good_fibers_le {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]
    (f : X → Y) (Q : X → Prop) (G : Y → Prop)
    [DecidablePred Q] [DecidablePred G] (c : ℝ) (hc : 0 ≤ c)
    (h : ∀ y, G y →
      (Fintype.card {x : X // f x = y ∧ Q x} : ℝ) ≤
        c * (Fintype.card {x : X // f x = y} : ℝ)) :
    (Fintype.card {x : X // Q x} : ℝ) ≤
      (Fintype.card {x : X // ¬ G (f x)} : ℝ) + c * (Fintype.card X : ℝ) := by
  classical
  let A : Finset X := Finset.univ.filter Q
  let T : Finset Y := Finset.univ.filter G
  let B : Finset X := Finset.univ.filter (fun x => ¬ G (f x))
  let Ag := A.filter (fun x => f x ∈ T)
  let Ug := (Finset.univ : Finset X).filter (fun x => f x ∈ T)
  have hsub : A ⊆ Ag ∪ B := by
    intro x hx
    by_cases hg : G (f x)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx, by simp [T, hg]⟩)
    · exact Finset.mem_union_right _ (by simp [B, hg])
  have hpart : A.card ≤ Ag.card + B.card :=
    (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hA : (Ag.card : ℝ) ≤ c * (Ug.card : ℝ) := by
    unfold Ag Ug
    rw [← Finset.sum_card_fiberwise_eq_card_filter A T f,
        ← Finset.sum_card_fiberwise_eq_card_filter Finset.univ T f,
        Nat.cast_sum, Nat.cast_sum, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro y hy
    have hQ := h y (Finset.mem_filter.mp hy).2
    rw [Fintype.card_subtype, Fintype.card_subtype] at hQ
    have he : A.filter (fun x => f x = y) =
        (Finset.univ : Finset X).filter (fun x => f x = y ∧ Q x) := by
      ext x; simp [A, and_comm]
    rw [he]
    exact hQ
  have hU : Ug.card ≤ Fintype.card X := by
    simpa using Finset.card_le_card (Finset.subset_univ Ug)
  have hpartR : (A.card:ℝ) ≤ (Ag.card:ℝ) + (B.card:ℝ) := by exact_mod_cast hpart
  have hUR : (Ug.card:ℝ) ≤ Fintype.card X := by exact_mod_cast hU
  have hC := hA.trans (mul_le_mul_of_nonneg_left hUR hc)
  rw [Fintype.card_subtype, Fintype.card_subtype]
  change (A.card:ℝ) ≤ (B.card:ℝ) + c * (Fintype.card X:ℝ)
  linarith

/-- An upper bound on every good weight-conditioned slice gives a bound in
the original probability model by adding only the bad-shell mass. -/
theorem official_prob_le_badShell_add (n k t : ℕ) (hn : 0 < n) (hk : 0 < k)
    (Q : (Fin t → ball n k) → Prop) [DecidablePred Q] (c : ℝ) (hc : 0 ≤ c)
    (h : ∀ s : Fin t → ℕ, (∀ i, k/2 ≤ s i) →
      (Fintype.card {a : OfficialFixedWeightRows n k s // Q a.val} : ℝ) ≤
        c * Fintype.card (OfficialFixedWeightRows n k s)) :
    (Fintype.card {x : Fin t → ball n k // Q x} : ℝ) / (ball n k).card^t ≤
      badShellProb n k t + c := by
  classical
  let X := Fin t → ball n k
  let f : X → (Fin t → Fin (k+1)) := fun x i =>
    ⟨weight (x i : Vec n), Nat.lt_succ_of_le (Finset.mem_filter.mp (x i).property).2⟩
  let G : (Fin t → Fin (k+1)) → Prop := fun s => ∀ i, k/2 ≤ (s i).val
  have hcond (s : Fin t → Fin (k+1)) (hs : G s) :
      (Fintype.card {x : X // f x = s ∧ Q x} : ℝ) ≤ c * Fintype.card {x : X // f x = s} := by
    have he (x : X) : f x = s ↔ ∀ i, weight (x i : Vec n) = (s i).val := by
      constructor
      · intro h i
        exact congrArg (fun a : Fin t → Fin (k+1) => (a i).val) h
      · intro h
        funext i
        exact Fin.ext (h i)
    let sN := fun i => (s i).val
    let e0 : {x : X // f x = s} ≃ OfficialFixedWeightRows n k sN :=
      Equiv.subtypeEquiv (Equiv.refl X) he
    let e1 : {x : X // f x = s ∧ Q x} ≃ {a : OfficialFixedWeightRows n k sN // Q a.val} :=
      { toFun := fun x => ⟨⟨x.val, (he x.val).mp x.property.1⟩, x.property.2⟩
        invFun := fun x => ⟨x.val.val, ⟨(he x.val.val).mpr x.val.property, x.property⟩⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Fintype.card_congr e0, Fintype.card_congr e1]
    exact h sN hs
  have hm := uniform_good_fibers_le f Q G c hc hcond
  rw [Fintype.card_subtype (fun x : X => ¬ G (f x))] at hm
  have he : ((Finset.univ : Finset X).filter (fun x => ¬ G (f x))) =
      Finset.univ.filter (fun x => ∃ i, weight (x i : Vec n) < k/2) := by
    ext x
    simp [G, f, not_le]
  rw [he] at hm
  have hcard : Fintype.card X = (ball n k).card^t := by
    simp [X]
  rw [hcard, Nat.cast_pow] at hm
  have hB : 0 < ((ball n k).card : ℝ)^t := by
    exact pow_pos (by exact_mod_cast Finset.card_pos.mpr ⟨target n, target_mem_ball hn hk⟩) _
  apply (div_le_iff₀ hB).2
  unfold badShellProb
  have hcancel := div_mul_cancel₀
    (((Finset.univ : Finset X).filter (fun x => ∃ i, weight (x i : Vec n) < k/2)).card : ℝ) hB.ne'
  rw [add_mul, hcancel]
  exact hm


end
end OMA.S_mo_243757.Shell


namespace OMA.S_mo_243757
open Filter
open scoped Asymptotics

/-- A rational gap of any size is enough; the exact k=3 limit is not needed. -/
theorem eventual_lower_of_floor_survival (k : ℕ → ℕ) (a d : ℝ)
    (hd : 0 ≤ d) (hda : d < a)
    (hk : ∀ᶠ n : ℕ in atTop, 0 < k n)
    (hlim : Tendsto
      (fun n : ℕ => (failure n (k n) (⌊a*(n:ℝ)⌋₊)).toReal) atTop (nhds 1)) :
    ∀ᶠ n : ℕ in atTop, d * n ≤ (mean n (k n)).toReal := by
  let z := (a+d) / (2*a)
  have ha : 0 < a := lt_of_le_of_lt hd hda
  have hz : 0 < z := by dsimp [z]; positivity
  have hz1 : z < 1 := by dsimp [z]; apply (div_lt_one (by positivity)).2; linarith
  have hg : z*a = (a+d)/2 := by dsimp [z]; field_simp
  have hgap : 0 < z*a-d := by rw [hg]; linarith
  have he : ∀ᶠ n : ℕ in atTop, z < (failure n (k n) (⌊a*(n:ℝ)⌋₊)).toReal :=
    (tendsto_order.mp hlim).1 z hz1
  obtain ⟨N, hN⟩ := exists_nat_gt (z/(z*a-d))
  filter_upwards [he, hk, eventually_ge_atTop N, eventually_gt_atTop (0 : ℕ)] with n hs hkn hn hn0
  let t := ⌊a*(n:ℝ)⌋₊
  have hF : a * (n:ℝ) < (t:ℝ) + 1 := Nat.lt_floor_add_one _
  have hbase := ENNReal.toReal_mono (mean_ne_top hn0 hkn) (cutoff_mul_failure_le_mean n (k n) t)
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast] at hbase
  have hmul := mul_le_mul_of_nonneg_left hs.le (Nat.cast_nonneg t)
  have hnr : (N:ℝ) ≤ n := by exact_mod_cast hn
  have hlarge := (div_lt_iff₀ hgap).mp (lt_of_lt_of_le hN hnr)
  nlinarith only [hbase, hmul, hlarge, mul_lt_mul_of_pos_left hF hz]

theorem no_official_goal_of_any_gap (c : ℝ) (hc : 0 ≤ c) (hc1 : c < 1)
    (hthree : ∀ᶠ n : ℕ in atTop, (mean n 3).toReal ≤ c * n)
    (hsurv : ∀ k : ℕ → ℕ,
      (fun n => (k n : ℝ)) =Θ[atTop] (fun n : ℕ => Real.log n) →
      ∀ a : ℝ, 0 < a → a < 1 →
      Tendsto (fun n : ℕ => (failure n (k n) (⌊a*(n:ℝ)⌋₊)).toReal) atTop (nhds 1)) :
    ¬ OfficialGoal := by
  intro ho
  rcases ho.2.2 with ⟨k, hmin, hlog, _⟩
  let a := (c+1)/2
  let d := (c+a)/2
  have ha : 0 < a := by dsimp [a]; linarith
  have ha1 : a < 1 := by dsimp [a]; linarith
  have hda : d < a := by dsimp [d, a]; linarith
  have hd : 0 ≤ d := by dsimp [d, a]; linarith
  have hcd : c < d := by dsimp [d, a]; linarith
  have hk : ∀ᶠ n : ℕ in atTop, 0 < k n := by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    exact (hmin n hn).1
  have hl := eventual_lower_of_floor_survival k a d hd hda hk (hsurv k hlog a ha ha1)
  obtain ⟨n, ⟨hL, hU⟩, hn⟩ := ((hl.and hthree).and (eventually_gt_atTop (2 : ℕ))).exists
  have hM := ENNReal.toReal_mono (mean_ne_top (by omega) (by decide))
      ((hmin n (by omega)).2.2 3 (by decide) (by omega))
  have hpos : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  exact (not_lt_of_ge (hL.trans (hM.trans hU))) (mul_lt_mul_of_pos_right hcd hpos)

end OMA.S_mo_243757


namespace OMA.S_mo_243757
open Filter
open scoped BigOperators Asymptotics ENNReal Classical
open GrowingSparseLower

theorem logTheta_tendsto_nat_atTop (k : ℕ → ℕ)
    (hlog : (fun n => (k n:ℝ)) =Θ[atTop] (fun n : ℕ => Real.log n)) :
    Tendsto k atTop atTop := by
  have hnat : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hln := Real.tendsto_log_atTop.comp hnat
  obtain ⟨C,hC,hrev⟩ := hlog.isBigO_symm.exists_nonneg
  apply tendsto_atTop.mpr
  intro b
  have h := hln.eventually (eventually_gt_atTop (C*(b:ℝ)))
  filter_upwards [h,hrev.bound,eventually_ge_atTop (1:ℕ)] with n hh hr hn
  have hnr : (1:ℝ) ≤ n := by exact_mod_cast hn
  rw [Real.norm_of_nonneg (Real.log_nonneg hnr), Real.norm_of_nonneg (by positivity)] at hr
  by_contra! H
  have hb : (k n:ℝ) ≤ b := by exact_mod_cast H.le
  exact (not_lt_of_ge (hr.trans (mul_le_mul_of_nonneg_left hb hC))) hh

theorem logTheta_square_div_tendsto_zero (k : ℕ → ℕ)
    (hlog : (fun n => (k n:ℝ)) =Θ[atTop] (fun n : ℕ => Real.log n)) :
    Tendsto (fun n : ℕ => (k n:ℝ)^2 / n) atTop (nhds 0) := by
  have hnat : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hs : (fun n => (k n:ℝ)) =o[atTop] (fun n : ℕ => (n:ℝ)^(1/2:ℝ)) :=
    hlog.isBigO.trans_isLittleO ((isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1/2)).comp_tendsto hnat)
  have hs' := hs.tendsto_div_nhds_zero.pow 2
  simp only [zero_pow (by decide : 2 ≠ (0:ℕ))] at hs'
  apply hs'.congr'
  exact Eventually.of_forall fun n => by
    change ((k n:ℝ) / ((n:ℝ)^(1/2:ℝ)))^2 = (k n:ℝ)^2/n
    rw [← Real.sqrt_eq_rpow, div_pow, Real.sq_sqrt (Nat.cast_nonneg _)]

noncomputable def recovers (n k t : ℕ) (x : Fin t → ball n k) : Prop :=
  target n ∈ Submodule.span (ZMod 2) (Set.range fun j => (x j : Vec n))

noncomputable def recoversProb (n k t : ℕ) : ℝ :=
  ((success n k t).card : ℝ) / ((ball n k).card : ℝ)^t

theorem recoversProb_eq_one_sub_failure (n k t : ℕ) (hn : 0 < n) (hk : 0 < k) :
    recoversProb n k t = 1 - (failure n k t).toReal := by
  classical
  have hne : ((ball n k).card : ℝ) ≠ 0 := by
    exact_mod_cast (Finset.card_pos.mpr ⟨target n, target_mem_ball hn hk⟩).ne'
  have H := success_add_failure_count n k t
  have Hr : ((success n k t).card:ℝ) + ((bad n k t).card:ℝ) = ((ball n k).card:ℝ)^t := by
    exact_mod_cast H
  have hfail : (failure n k t).toReal = (bad n k t).card / ((ball n k).card : ℝ)^t := by
    unfold failure bad
    rw [ENNReal.toReal_div, ENNReal.toReal_pow, ENNReal.toReal_natCast, ENNReal.toReal_natCast]
  rw [recoversProb, hfail]
  field_simp
  linarith

/-- If every slice with no light row has a uniform vanishing upper bound,
then failure tends to one in the original at-most-k sampling. -/
theorem failure_tendsto_one_of_good_uniform (k t : ℕ → ℕ)
    (hlog : (fun n => (k n:ℝ)) =Θ[atTop] (fun n : ℕ => Real.log n))
    (ht : ∀ᶠ n : ℕ in atTop, t n ≤ n)
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ s : Fin (t n) → ℕ,
      (∀ i, k n / 2 ≤ s i) →
      (Fintype.card {x : OfficialFixedWeightRows n (k n) s //
        recovers n (k n) (t n) x.val} : ℝ) ≤
      ε * Fintype.card (OfficialFixedWeightRows n (k n) s)) :
    Tendsto (fun n => (failure n (k n) (t n)).toReal) atTop (nhds 1) := by
  classical
  have hks := Shell.good_shell_hypotheses k hlog
  have hbad := Shell.badShellProb_tendsto_zero k t hlog ht
  apply tendsto_order.mpr
  refine ⟨?_, ?_⟩
  · intro u hu
    let ε := (1-u)/2
    have hp : 0 < ε := by dsimp [ε]; linarith
    have hlt := (tendsto_order.mp hbad).2 ε hp
    filter_upwards [h ε hp, hlt, hks, eventually_gt_atTop (0:ℕ)] with n hs hb hk hn
    have hk0 : 0 < k n := by omega
    let Q := recovers n (k n) (t n)
    have H := Shell.official_prob_le_badShell_add n (k n) (t n) hn hk0 Q ε hp.le hs
    rw [Fintype.card_subtype] at H
    change recoversProb n (k n) (t n) ≤ _ at H
    rw [recoversProb_eq_one_sub_failure n (k n) (t n) hn hk0] at H
    dsimp [ε] at H hb
    linarith
  · intro u hu
    exact Eventually.of_forall fun n => by
      have hf := ENNReal.toReal_mono ENNReal.one_ne_top (failure_le_one n (k n) (t n))
      rw [ENNReal.toReal_one] at hf
      exact hf.trans_lt hu

theorem eventual_floor_cutoff_le (a : ℝ) (ha : 0 ≤ a) :
    ∀ᶠ n : ℕ in atTop, (⌊a*(n:ℝ)⌋₊:ℝ) ≤ a*n :=
  Eventually.of_forall fun n => Nat.floor_le (by positivity)

end OMA.S_mo_243757


namespace OMA.S_mo_243757
open Filter GrowingSparseLower
open scoped Asymptotics Classical

theorem survivalLogCutoff (k : ℕ → ℕ)
      (hlog : (fun n => (k n : ℝ)) =Θ[atTop] (fun n : ℕ => Real.log n))
      (a : ℝ) (ha : 0 < a) (ha1 : a < 1) :
    Tendsto (fun n : ℕ => (failure n (k n) (⌊a*(n:ℝ)⌋₊)).toReal) atTop (nhds 1) := by
  let m (n : ℕ) := ⌊a*(n:ℝ)⌋₊
  have hmr : ∀ᶠ n : ℕ in atTop, ((m n:ℕ):ℝ) ≤ a*n :=
    eventual_floor_cutoff_le a ha.le
  have hmN : ∀ᶠ n : ℕ in atTop, m n ≤ n := by
    filter_upwards [hmr] with n hn
    exact_mod_cast hn.trans (by nlinarith [mul_nonneg (sub_nonneg.mpr ha1.le) (Nat.cast_nonneg (α:=ℝ) n)] :
      a*(n:ℝ) ≤ (n:ℝ))
  have hks := Shell.good_shell_hypotheses k hlog
  have hkn : ∀ᶠ n : ℕ in atTop, 2*k n ≤ n := hks.mono (fun _ h => h.2.1)
  apply failure_tendsto_one_of_good_uniform k m hlog hmN
  intro ε he
  have hest := fixed_weight_span_prob_eventually_small k m a ha.le ha1
    (logTheta_tendsto_nat_atTop k hlog) (logTheta_square_div_tendsto_zero k hlog) hkn hmr ε he
  filter_upwards [hest,hks] with n hbound hk s hs
  classical
  let X := OfficialFixedWeightRows n (k n) s
  let A := {x : X // recovers n (k n) (m n) x.val}
  change (Fintype.card A:ℝ) ≤ ε * Fintype.card X
  by_cases h0 : Fintype.card X = 0
  · have hA : Fintype.card A = 0 := by
      exact Nat.eq_zero_of_le_zero (h0 ▸ (Fintype.card_subtype_le (fun x : X => recovers n (k n) (m n) x.val)))
    simp [hA,h0]
  · have hcard : 0 < (Fintype.card X : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h0
    have hne := Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero h0)
    obtain ⟨v⟩ := hne
    have hw (i : Fin (m n)) : s i ≤ k n := by
      rw [← v.property i]
      exact (Finset.mem_filter.mp (v.val i).property).2
    have hd (i : Fin (m n)) : k n ≤ 3 * s i := by
      have := hs i
      have := hk.1
      omega
    have hh := hbound s hw hd
    exact (div_le_iff₀ hcard).mp hh

theorem refutation_complete : ¬ OfficialGoal :=
  no_official_goal_of_any_gap _ (by norm_num) (by norm_num)
    SparseVector.Upper.eventual_mean_gap_three survivalLogCutoff

end OMA.S_mo_243757

namespace OMA.S_mo_243757
open Filter
open scoped Asymptotics

/-- Every strict coefficient below one eventually lower-bounds the
normalized expected waiting time at logarithmic sparsity. -/
theorem eventual_mean_lower_log (k : ℕ → ℕ)
    (hlog : (fun n => (k n : ℝ)) =Θ[atTop] (fun n : ℕ => Real.log n))
    (d : ℝ) (hd : 0 ≤ d) (hd1 : d < 1) :
    ∀ᶠ n : ℕ in atTop, d * n ≤ (mean n (k n)).toReal := by
  let a := (d+1)/2
  have ha : 0 < a := by dsimp [a]; linarith
  have hda : d < a := by dsimp [a]; linarith
  have ha1 : a < 1 := by dsimp [a]; linarith
  have hk : ∀ᶠ n : ℕ in atTop, 0 < k n :=
    (Shell.good_shell_hypotheses k hlog).mono (fun _ hn => by have := hn.1; omega)
  exact eventual_lower_of_floor_survival k a d hd hda hk (survivalLogCutoff k hlog a ha ha1)

end OMA.S_mo_243757

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_243757.main) :=
  OMA.S_mo_243757.refutation_complete

