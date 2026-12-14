import OMAStatements.S_mo_366817
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Proof for `mo-366817`: Convergence of iteration of a convex program

Source: https://mathoverflow.net/questions/366817/convergence-of-iteration-of-a-convex-program

We prove all four parts of `OMA.S_mo_366817.main`:
1. **Simplex invariance & positive homogeneity**:
   Using `minRatio V (c * p) i = c * minRatio V p i` and `Real.log_lt_sub_one_of_pos`, we show
   every positive minimizer `p` satisfies `∑ j, p j = ∑ j, q j` and `f (c * q) = c * f q`.
2. **Submodularity & monotonicity**:
   Using `minRatio V (p ∧ p') i = min (minRatio V p i) (minRatio V p' i)` and
   `max (minRatio V p i) (minRatio V p' i) ≤ minRatio V (p ∨ p') i`, we prove
   `obj V E q (p ∧ p') + obj V E q' (p ∨ p') ≤ obj V E q p + obj V E q' p'` whenever
   `∀ i, (E q)_i ≤ (E q')_i` and `0 ≤ (E q')_i`, and deduce `f q ≤ f q'` from uniqueness.
3. **Global geometric convergence for strictly positive `E` (`E i j ≥ ε > 0`)**:
   For `q, q'` on the probability simplex with `c = min_j (q_j / q'_j) ≤ 1 ≤ C = max_j (q_j / q'_j)`,
   strict positivity `E i j ≥ ε` forces `c + ε (1 - c) ≤ (E q)_i / (E q')_i ≤ C - ε (C - 1)`,
   so monotonicity with respect to `E q` gives `simplexOsc (f q) (f q') ≤ (1 - ε) * simplexOsc q q'`.
   Since `|p j - q j| ≤ simplexOsc p q` on the simplex, `f^[t] p0` is geometrically Cauchy and
   converges to a limit `p*` at rate `((1 - ε)^t / ε) * simplexOsc (f p0) p0`.
4. **OP's `2 × 2` counterexample**:
   For `V = I₂` and `E = !![0, 1; 1, 0]`, `Real.log_le_sub_one_of_pos` and
   `Real.log_lt_sub_one_of_pos` establish that `swap2 q` is the unique positive minimizer,
   whose even and odd iterates alternate between `q` and `swap2 q` whenever `q 0 ≠ q 1`.
-/

open Filter Set Topology

namespace OMA.P_mo_366817

open OMA.S_mo_366817

/-! ### Section 1: Elementary properties of `minRatio` -/

lemma row_pos_nonempty {n m : ℕ} {V : Fin n → Fin m → ℝ}
    (hV_nn : ∀ i j, 0 ≤ V i j) (hV_sum : ∀ i, ∑ j : Fin m, V i j = 1) (i : Fin n) :
    {j : Fin m | 0 < V i j}.Nonempty := by
  by_contra h
  rw [Set.not_nonempty_iff_eq_empty] at h
  have hzero : ∀ j : Fin m, V i j = 0 := by
    intro j
    have hnot : ¬ (0 < V i j) := by
      intro hp
      have : j ∈ ({j : Fin m | 0 < V i j} : Set (Fin m)) := hp
      rw [h] at this
      exact this
    linarith [hV_nn i j]
  have hsum := hV_sum i
  simp [hzero] at hsum

lemma minRatio_bddBelow {n m : ℕ} (V : Fin n → Fin m → ℝ) (p : Fin m → ℝ) (i : Fin n) :
    BddBelow ((fun j => p j / V i j) '' {j : Fin m | 0 < V i j}) :=
  ((Set.toFinite {j : Fin m | 0 < V i j}).image _).bddBelow

lemma minRatio_pos {n m : ℕ} {V : Fin n → Fin m → ℝ}
    (hV_nn : ∀ i j, 0 ≤ V i j) (hV_sum : ∀ i, ∑ j : Fin m, V i j = 1)
    {p : Fin m → ℝ} (hp : ∀ j, 0 < p j) (i : Fin n) :
    0 < minRatio V p i := by
  have hne := (row_pos_nonempty hV_nn hV_sum i).image (fun j => p j / V i j)
  have hfin : ((fun j => p j / V i j) '' {j : Fin m | 0 < V i j}).Finite :=
    (Set.toFinite _).image _
  have hmem : minRatio V p i ∈ (fun j => p j / V i j) '' {j : Fin m | 0 < V i j} :=
    hfin.isClosed.csInf_mem hne (minRatio_bddBelow V p i)
  rcases hmem with ⟨j, hj, heq⟩
  rw [← heq]
  exact div_pos (hp j) hj

lemma minRatio_le {n m : ℕ} (V : Fin n → Fin m → ℝ) (p : Fin m → ℝ) (i : Fin n)
    {j : Fin m} (hj : 0 < V i j) :
    minRatio V p i ≤ p j / V i j :=
  csInf_le (minRatio_bddBelow V p i) ⟨j, hj, rfl⟩

lemma le_minRatio {n m : ℕ} {V : Fin n → Fin m → ℝ}
    (hV_nn : ∀ i j, 0 ≤ V i j) (hV_sum : ∀ i, ∑ j : Fin m, V i j = 1)
    (p : Fin m → ℝ) (i : Fin n) {a : ℝ} (ha : ∀ j : Fin m, 0 < V i j → a ≤ p j / V i j) :
    a ≤ minRatio V p i := by
  refine le_csInf ((row_pos_nonempty hV_nn hV_sum i).image _) ?_
  rintro _ ⟨j, hj, rfl⟩
  exact ha j hj

lemma minRatio_smul {n m : ℕ} {V : Fin n → Fin m → ℝ}
    (hV_nn : ∀ i j, 0 ≤ V i j) (hV_sum : ∀ i, ∑ j : Fin m, V i j = 1)
    (p : Fin m → ℝ) {c : ℝ} (hc : 0 < c) (i : Fin n) :
    minRatio V (fun j => c * p j) i = c * minRatio V p i := by
  apply le_antisymm
  · rw [← div_le_iff₀' hc]
    refine le_minRatio hV_nn hV_sum p i fun j hj => ?_
    rw [div_le_iff₀' hc, ← mul_div_assoc]
    exact minRatio_le V (fun j => c * p j) i hj
  · refine le_minRatio hV_nn hV_sum (fun j => c * p j) i fun j hj => ?_
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (minRatio_le V p i hj) hc.le

lemma minRatio_min {n m : ℕ} {V : Fin n → Fin m → ℝ}
    (hV_nn : ∀ i j, 0 ≤ V i j) (hV_sum : ∀ i, ∑ j : Fin m, V i j = 1)
    (p p' : Fin m → ℝ) (i : Fin n) :
    minRatio V (fun j => min (p j) (p' j)) i = min (minRatio V p i) (minRatio V p' i) := by
  apply le_antisymm
  · refine le_min ?_ ?_
    · refine le_minRatio hV_nn hV_sum p i fun j hj => ?_
      exact (minRatio_le V (fun j => min (p j) (p' j)) i hj).trans
        (div_le_div_of_nonneg_right (min_le_left _ _) hj.le)
    · refine le_minRatio hV_nn hV_sum p' i fun j hj => ?_
      exact (minRatio_le V (fun j => min (p j) (p' j)) i hj).trans
        (div_le_div_of_nonneg_right (min_le_right _ _) hj.le)
  · refine le_minRatio hV_nn hV_sum (fun j => min (p j) (p' j)) i fun j hj => ?_
    rw [le_div_iff₀ hj]
    exact le_min
      ((le_div_iff₀ hj).mp ((min_le_left _ _).trans (minRatio_le V p i hj)))
      ((le_div_iff₀ hj).mp ((min_le_right _ _).trans (minRatio_le V p' i hj)))

lemma max_le_minRatio_max {n m : ℕ} {V : Fin n → Fin m → ℝ}
    (hV_nn : ∀ i j, 0 ≤ V i j) (hV_sum : ∀ i, ∑ j : Fin m, V i j = 1)
    (p p' : Fin m → ℝ) (i : Fin n) :
    max (minRatio V p i) (minRatio V p' i) ≤ minRatio V (fun j => max (p j) (p' j)) i := by
  refine max_le ?_ ?_
  · refine le_minRatio hV_nn hV_sum (fun j => max (p j) (p' j)) i fun j hj => ?_
    exact (minRatio_le V p i hj).trans (div_le_div_of_nonneg_right (le_max_left _ _) hj.le)
  · refine le_minRatio hV_nn hV_sum (fun j => max (p j) (p' j)) i fun j hj => ?_
    exact (minRatio_le V p' i hj).trans (div_le_div_of_nonneg_right (le_max_right _ _) hj.le)

lemma sum_E_mul {n m : ℕ} {E : Fin n → Fin m → ℝ} (hE_sum : ∀ j, ∑ i : Fin n, E i j = 1)
    (q : Fin m → ℝ) :
    ∑ i : Fin n, ∑ j : Fin m, E i j * q j = ∑ j : Fin m, q j := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_mul, hE_sum j, one_mul]

/-! ### Section 2: Simplex invariance, homogeneity, submodularity, and `E`-monotonicity -/

lemma obj_smul {n m : ℕ} {V E : Fin n → Fin m → ℝ}
    (hV_nn : ∀ i j, 0 ≤ V i j) (hV_sum : ∀ i, ∑ j : Fin m, V i j = 1)
    (hE_sum : ∀ j, ∑ i : Fin n, E i j = 1)
    (q p : Fin m → ℝ) (hp : ∀ j, 0 < p j) {c : ℝ} (hc : 0 < c) :
    obj V E q (fun j => c * p j) =
      c * (∑ j : Fin m, p j) - (∑ j : Fin m, q j) * Real.log c -
        ∑ i : Fin n, (∑ j : Fin m, E i j * q j) * Real.log (minRatio V p i) := by
  unfold obj
  rw [← Finset.mul_sum]
  have hlog : ∑ i : Fin n, (∑ j : Fin m, E i j * q j) * Real.log (minRatio V (fun j => c * p j) i) =
      (∑ j : Fin m, q j) * Real.log c +
        ∑ i : Fin n, (∑ j : Fin m, E i j * q j) * Real.log (minRatio V p i) := by
    have h1 : ∀ i : Fin n,
        (∑ j : Fin m, E i j * q j) * Real.log (minRatio V (fun j => c * p j) i) =
        (∑ j : Fin m, E i j * q j) * Real.log c +
          (∑ j : Fin m, E i j * q j) * Real.log (minRatio V p i) := by
      intro i
      rw [minRatio_smul hV_nn hV_sum p hc i,
        Real.log_mul hc.ne' (minRatio_pos hV_nn hV_sum hp i).ne', mul_add]
    simp_rw [h1, Finset.sum_add_distrib, ← Finset.sum_mul, sum_E_mul hE_sum q]
  rw [hlog]
  ring

lemma sum_eq_of_minimizer {n m : ℕ} (hm : 0 < m) {V E : Fin n → Fin m → ℝ}
    (hV_nn : ∀ i j, 0 ≤ V i j) (hV_sum : ∀ i, ∑ j : Fin m, V i j = 1)
    (hE_sum : ∀ j, ∑ i : Fin n, E i j = 1)
    {q p : Fin m → ℝ} (hq : ∀ j, 0 < q j) (hp_min : IsUniquePosMinimizer V E q p) :
    ∑ j : Fin m, p j = ∑ j : Fin m, q j := by
  have hp_pos : ∀ j, 0 < p j := hp_min.1
  have hSp_pos : 0 < ∑ j : Fin m, p j :=
    Finset.sum_pos (fun j _ => hp_pos j) ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  have hSq_pos : 0 < ∑ j : Fin m, q j :=
    Finset.sum_pos (fun j _ => hq j) ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  by_contra hne
  let c : ℝ := (∑ j : Fin m, q j) / (∑ j : Fin m, p j)
  have hc_pos : 0 < c := div_pos hSq_pos hSp_pos
  have hc_ne1 : c ≠ 1 := by
    intro h1
    apply hne
    exact ((div_eq_one_iff_eq hSp_pos.ne').mp h1).symm
  have hle := hp_min.2.1 (fun j => c * p j) (fun j => mul_pos hc_pos (hp_pos j))
  rw [obj_smul hV_nn hV_sum hE_sum q p hp_pos hc_pos] at hle
  unfold obj at hle
  have hmul : c * ∑ j : Fin m, p j = ∑ j : Fin m, q j := div_mul_cancel₀ _ hSp_pos.ne'
  rw [hmul] at hle
  have hlog_le : (∑ j : Fin m, q j) * Real.log c ≤ (∑ j : Fin m, q j) - (∑ j : Fin m, p j) := by
    linarith
  have hcinv_pos : 0 < c⁻¹ := inv_pos.mpr hc_pos
  have hcinv_ne1 : c⁻¹ ≠ 1 := fun h => hc_ne1 (inv_eq_one.mp h)
  have hstrict := Real.log_lt_sub_one_of_pos hcinv_pos hcinv_ne1
  rw [Real.log_inv] at hstrict
  have hcinv_eq : c⁻¹ = (∑ j : Fin m, p j) / (∑ j : Fin m, q j) := by
    dsimp only [c]; rw [inv_div]
  rw [hcinv_eq] at hstrict
  have hmul_strict := mul_lt_mul_of_pos_left hstrict hSq_pos
  have hcancel : (∑ j : Fin m, q j) * ((∑ j : Fin m, p j) / (∑ j : Fin m, q j) - 1) =
      (∑ j : Fin m, p j) - (∑ j : Fin m, q j) := by
    rw [mul_sub, mul_div_cancel₀ _ hSq_pos.ne', mul_one]
  rw [hcancel] at hmul_strict
  linarith

lemma f_smul {n m : ℕ} {V E : Fin n → Fin m → ℝ}
    (hV_nn : ∀ i j, 0 ≤ V i j) (hV_sum : ∀ i, ∑ j : Fin m, V i j = 1)
    (hE_sum : ∀ j, ∑ i : Fin n, E i j = 1)
    {f : (Fin m → ℝ) → (Fin m → ℝ)}
    (hf : ∀ q : Fin m → ℝ, (∀ j, 0 < q j) → IsUniquePosMinimizer V E q (f q))
    {q : Fin m → ℝ} (hq : ∀ j, 0 < q j) {c : ℝ} (hc : 0 < c) :
    f (fun j => c * q j) = fun j => c * f q j := by
  have hcq_pos : ∀ j, 0 < c * q j := fun j => mul_pos hc (hq j)
  have hmin_q := hf q hq
  have hmin_cq := hf (fun j => c * q j) hcq_pos
  symm
  refine hmin_cq.2.2 (fun j => c * f q j) (fun j => mul_pos hc (hmin_q.1 j)) ?_
  have hobj_scale : ∀ p : Fin m → ℝ, (∀ j, 0 < p j) →
      obj V E (fun j => c * q j) (fun j => c * p j) =
        c * obj V E q p - c * (∑ j : Fin m, q j) * Real.log c := by
    intro p hp
    have h1 := obj_smul hV_nn hV_sum hE_sum (fun j => c * q j) p hp hc
    rw [h1]
    unfold obj
    have hEq : ∑ i : Fin n, (∑ j : Fin m, E i j * (c * q j)) * Real.log (minRatio V p i) =
        c * ∑ i : Fin n, (∑ j : Fin m, E i j * q j) * Real.log (minRatio V p i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hi : ∑ j : Fin m, E i j * (c * q j) = c * ∑ j : Fin m, E i j * q j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [hi]; ring
    have hsumq : ∑ j : Fin m, c * q j = c * ∑ j : Fin m, q j := (Finset.mul_sum _ _ _).symm
    rw [hEq, hsumq]
    ring
  let p' : Fin m → ℝ := fun j => c⁻¹ * f (fun k => c * q k) j
  have hp'_pos : ∀ j, 0 < p' j := fun j => mul_pos (inv_pos.mpr hc) (hmin_cq.1 j)
  have hcp' : (fun j => c * p' j) = f (fun k => c * q k) :=
    funext fun j => by dsimp only [p']; exact mul_inv_cancel_left₀ hc.ne' _
  have hle_q : obj V E q (f q) ≤ obj V E q p' := hmin_q.2.1 p' hp'_pos
  rw [hobj_scale (f q) hmin_q.1, ← hcp', hobj_scale p' hp'_pos]
  nlinarith

/-- Submodularity of `obj V E` whenever `E q ≤ E q'` and `0 ≤ E q'` componentwise. -/
lemma obj_submodular_of_E_le {n m : ℕ} {V E : Fin n → Fin m → ℝ}
    (hV_nn : ∀ i j, 0 ≤ V i j) (hV_sum : ∀ i, ∑ j : Fin m, V i j = 1)
    (q q' p p' : Fin m → ℝ)
    (hEq'_nn : ∀ i, 0 ≤ ∑ j : Fin m, E i j * q' j)
    (hE_le : ∀ i, ∑ j : Fin m, E i j * q j ≤ ∑ j : Fin m, E i j * q' j)
    (hp : ∀ j, 0 < p j) (hp' : ∀ j, 0 < p' j) :
    obj V E q (fun j => min (p j) (p' j)) + obj V E q' (fun j => max (p j) (p' j)) ≤
      obj V E q p + obj V E q' p' := by
  unfold obj
  have hlin : (∑ j : Fin m, min (p j) (p' j)) + (∑ j : Fin m, max (p j) (p' j)) =
      (∑ j : Fin m, p j) + (∑ j : Fin m, p' j) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => min_add_max (p j) (p' j)
  have hlog_ge :
      (∑ i : Fin n, (∑ j : Fin m, E i j * q j) * Real.log (minRatio V p i)) +
      (∑ i : Fin n, (∑ j : Fin m, E i j * q' j) * Real.log (minRatio V p' i)) ≤
      (∑ i : Fin n, (∑ j : Fin m, E i j * q j) * Real.log (minRatio V (fun j => min (p j) (p' j)) i)) +
      (∑ i : Fin n, (∑ j : Fin m, E i j * q' j) * Real.log (minRatio V (fun j => max (p j) (p' j)) i)) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    set b : ℝ := ∑ j : Fin m, E i j * q j
    set b' : ℝ := ∑ j : Fin m, E i j * q' j
    have hbb' : b ≤ b' := hE_le i
    have hb'_nn : 0 ≤ b' := hEq'_nn i
    have hmr_p_pos : 0 < minRatio V p i := minRatio_pos hV_nn hV_sum hp i
    have hmr_p'_pos : 0 < minRatio V p' i := minRatio_pos hV_nn hV_sum hp' i
    have hlog_min : Real.log (minRatio V (fun j => min (p j) (p' j)) i) =
        min (Real.log (minRatio V p i)) (Real.log (minRatio V p' i)) := by
      rw [minRatio_min hV_nn hV_sum p p' i]
      rcases le_total (minRatio V p i) (minRatio V p' i) with hle | hle
      · rw [min_eq_left hle, min_eq_left (Real.log_le_log hmr_p_pos hle)]
      · rw [min_eq_right hle, min_eq_right (Real.log_le_log hmr_p'_pos hle)]
    have hlog_max : max (Real.log (minRatio V p i)) (Real.log (minRatio V p' i)) ≤
        Real.log (minRatio V (fun j => max (p j) (p' j)) i) := by
      have hmax_pos : 0 < max (minRatio V p i) (minRatio V p' i) := lt_max_of_lt_left hmr_p_pos
      have h1 := Real.log_le_log hmax_pos (max_le_minRatio_max hV_nn hV_sum p p' i)
      rcases le_total (minRatio V p i) (minRatio V p' i) with hle | hle
      · rw [max_eq_right hle] at h1
        rw [max_eq_right (Real.log_le_log hmr_p_pos hle)]
        exact h1
      · rw [max_eq_left hle] at h1
        rw [max_eq_left (Real.log_le_log hmr_p'_pos hle)]
        exact h1
    set a : ℝ := Real.log (minRatio V p i)
    set a' : ℝ := Real.log (minRatio V p' i)
    have hstep1 : b * a + b' * a' ≤ b * min a a' + b' * max a a' := by
      rcases le_total a a' with hle | hle
      · rw [min_eq_left hle, max_eq_right hle]
      · rw [min_eq_right hle, max_eq_left hle]; nlinarith
    have hstep2 : b * min a a' + b' * max a a' ≤
        b * Real.log (minRatio V (fun j => min (p j) (p' j)) i) +
        b' * Real.log (minRatio V (fun j => max (p j) (p' j)) i) := by
      rw [hlog_min]
      linarith [mul_le_mul_of_nonneg_left hlog_max hb'_nn]
    exact hstep1.trans hstep2
  linarith

/-- Order preservation of `f` with respect to `E q ≤ E q'`. -/
lemma f_mono_of_E_le {n m : ℕ} {V E : Fin n → Fin m → ℝ}
    (hV_nn : ∀ i j, 0 ≤ V i j) (hV_sum : ∀ i, ∑ j : Fin m, V i j = 1)
    (hE_nn : ∀ i j, 0 ≤ E i j)
    {f : (Fin m → ℝ) → (Fin m → ℝ)}
    (hf : ∀ q : Fin m → ℝ, (∀ j, 0 < q j) → IsUniquePosMinimizer V E q (f q))
    {q q' : Fin m → ℝ} (hq : ∀ j, 0 < q j) (hq' : ∀ j, 0 < q' j)
    (hE_le : ∀ i, ∑ j : Fin m, E i j * q j ≤ ∑ j : Fin m, E i j * q' j) :
    ∀ j, f q j ≤ f q' j := by
  have hmin_q := hf q hq
  have hmin_q' := hf q' hq'
  have hEq'_nn : ∀ i, 0 ≤ ∑ j : Fin m, E i j * q' j :=
    fun i => Finset.sum_nonneg fun j _ => mul_nonneg (hE_nn i j) (hq' j).le
  have hsub := obj_submodular_of_E_le hV_nn hV_sum q q' (f q) (f q') hEq'_nn hE_le hmin_q.1 hmin_q'.1
  have hle1 := hmin_q.2.1 (fun j => min (f q j) (f q' j)) (fun j => lt_min (hmin_q.1 j) (hmin_q'.1 j))
  have hle2 := hmin_q'.2.1 (fun j => max (f q j) (f q' j)) (fun j => lt_max_of_lt_left (hmin_q.1 j))
  have hmin_eq : obj V E q (fun j => min (f q j) (f q' j)) ≤ obj V E q (f q) := by linarith
  have heq_fn : (fun j => min (f q j) (f q' j)) = f q :=
    hmin_q.2.2 _ (fun j => lt_min (hmin_q.1 j) (hmin_q'.1 j)) hmin_eq
  intro j
  have hj := congr_fun heq_fn j
  exact min_eq_left_iff.mp hj

/-! ### Section 3: Strict contraction in `simplexOsc` and global geometric convergence -/

lemma simplexOsc_nonneg {m : ℕ} (hm : 0 < m) {q q' : Fin m → ℝ}
    (hq : ∀ j, 0 < q j) (hq' : ∀ j, 0 < q' j) :
    0 ≤ simplexOsc hm q q' := by
  unfold simplexOsc
  set hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  have hinf_pos : 0 < Finset.univ.inf' hne (fun j => q j / q' j) := by
    rw [Finset.lt_inf'_iff]
    intro j _; exact div_pos (hq j) (hq' j)
  have hle : Finset.univ.inf' hne (fun j => q j / q' j) ≤ Finset.univ.sup' hne (fun j => q j / q' j) :=
    (Finset.inf'_le (fun j => q j / q' j) (Finset.mem_univ ⟨0, hm⟩)).trans
      (Finset.le_sup' (fun j => q j / q' j) (Finset.mem_univ ⟨0, hm⟩))
  have hdiv : 1 ≤ Finset.univ.sup' hne (fun j => q j / q' j) /
      Finset.univ.inf' hne (fun j => q j / q' j) :=
    (one_le_div hinf_pos).mpr hle
  linarith

lemma abs_sub_le_simplexOsc {m : ℕ} (hm : 0 < m) {q q' : Fin m → ℝ}
    (hq : ∀ j, 0 < q j) (hq' : ∀ j, 0 < q' j)
    (hsum_q : ∑ j : Fin m, q j = 1) (hsum_q' : ∑ j : Fin m, q' j = 1) (j : Fin m) :
    |q j - q' j| ≤ simplexOsc hm q q' := by
  unfold simplexOsc
  set hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  set c : ℝ := Finset.univ.inf' hne (fun k => q k / q' k)
  set C : ℝ := Finset.univ.sup' hne (fun k => q k / q' k)
  have hc_pos : 0 < c := by
    rw [Finset.lt_inf'_iff]; intro k _; exact div_pos (hq k) (hq' k)
  have hc_le_ratio : ∀ k, c ≤ q k / q' k := fun k =>
    Finset.inf'_le (fun i => q i / q' i) (Finset.mem_univ k)
  have hratio_le_C : ∀ k, q k / q' k ≤ C := fun k =>
    Finset.le_sup' (fun i => q i / q' i) (Finset.mem_univ k)
  have hc_le1 : c ≤ 1 := by
    have h1 : c * ∑ k : Fin m, q' k ≤ ∑ k : Fin m, q k := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ => ?_
      exact (le_div_iff₀ (hq' k)).mp (hc_le_ratio k)
    rw [hsum_q, hsum_q', mul_one] at h1
    exact h1
  have h1_le_C : 1 ≤ C := by
    have h1 : ∑ k : Fin m, q k ≤ C * ∑ k : Fin m, q' k := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ => ?_
      exact (div_le_iff₀ (hq' k)).mp (hratio_le_C k)
    rw [hsum_q, hsum_q', mul_one] at h1
    exact h1
  have hq'j_le1 : q' j ≤ 1 := by
    rw [← hsum_q']
    exact Finset.single_le_sum (fun k _ => (hq' k).le) (Finset.mem_univ j)
  have hqj_le : q j ≤ C * q' j := (div_le_iff₀ (hq' j)).mp (hratio_le_C j)
  have hqj_ge : c * q' j ≤ q j := (le_div_iff₀ (hq' j)).mp (hc_le_ratio j)
  have hC_sub_c : C - c ≤ C / c - 1 := by
    have h1 : C - c = c * (C / c - 1) := by field_simp [hc_pos.ne']
    rw [h1]
    have hnn : 0 ≤ C / c - 1 := by
      have : 1 ≤ C / c := (one_le_div hc_pos).mpr (hc_le1.trans h1_le_C)
      linarith
    nlinarith
  rw [abs_le]
  constructor
  · have : q' j - q j ≤ (1 - c) * q' j := by linarith
    have : (1 - c) * q' j ≤ (C - c) * 1 := by nlinarith
    linarith
  · have : q j - q' j ≤ (C - 1) * q' j := by linarith
    have : (C - 1) * q' j ≤ (C - c) * 1 := by nlinarith
    linarith

/-- Strict contraction `simplexOsc (f q) (f q') ≤ (1 - ε) * simplexOsc q q'` for `E i j ≥ ε > 0`. -/
lemma simplexOsc_contract {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    {V E : Fin n → Fin m → ℝ} {f : (Fin m → ℝ) → (Fin m → ℝ)}
    (hV_nn : ∀ i j, 0 ≤ V i j) (hV_sum : ∀ i, ∑ j : Fin m, V i j = 1)
    (hE_nn : ∀ i j, 0 ≤ E i j) (hE_sum : ∀ j, ∑ i : Fin n, E i j = 1)
    (hf : ∀ q : Fin m → ℝ, (∀ j, 0 < q j) → IsUniquePosMinimizer V E q (f q))
    {ε : ℝ} (hε : 0 < ε) (hE_ge : ∀ i j, ε ≤ E i j)
    {q q' : Fin m → ℝ} (hq : ∀ j, 0 < q j) (hq' : ∀ j, 0 < q' j)
    (hsum_q : ∑ j : Fin m, q j = 1) (hsum_q' : ∑ j : Fin m, q' j = 1) :
    simplexOsc hm (f q) (f q') ≤ (1 - ε) * simplexOsc hm q q' := by
  have hε_le1 : ε ≤ 1 := by
    have h1 := hE_sum ⟨0, hm⟩
    have h2 : ε ≤ ∑ i : Fin n, E i ⟨0, hm⟩ :=
      (hE_ge ⟨0, hn⟩ ⟨0, hm⟩).trans
        (Finset.single_le_sum (fun i _ => hE_nn i ⟨0, hm⟩) (Finset.mem_univ (⟨0, hn⟩ : Fin n)))
    linarith
  have hE_le1 : ∀ i j, E i j ≤ 1 := fun i j => by
    rw [← hE_sum j]
    exact Finset.single_le_sum (fun r _ => hE_nn r j) (Finset.mem_univ i)
  set hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  set c : ℝ := Finset.univ.inf' hne (fun k => q k / q' k)
  set C : ℝ := Finset.univ.sup' hne (fun k => q k / q' k)
  have hc_pos : 0 < c := by
    rw [Finset.lt_inf'_iff]; intro k _; exact div_pos (hq k) (hq' k)
  have hc_le : ∀ k, c * q' k ≤ q k := fun k =>
    (le_div_iff₀ (hq' k)).mp (Finset.inf'_le (fun i => q i / q' i) (Finset.mem_univ k))
  have hC_ge : ∀ k, q k ≤ C * q' k := fun k =>
    (div_le_iff₀ (hq' k)).mp (Finset.le_sup' (fun i => q i / q' i) (Finset.mem_univ k))
  have hc_le1 : c ≤ 1 := by
    have h1 : c * ∑ k : Fin m, q' k ≤ ∑ k : Fin m, q k := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun k _ => hc_le k
    rw [hsum_q, hsum_q', mul_one] at h1; exact h1
  have h1_le_C : 1 ≤ C := by
    have h1 : ∑ k : Fin m, q k ≤ C * ∑ k : Fin m, q' k := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun k _ => hC_ge k
    rw [hsum_q, hsum_q', mul_one] at h1; exact h1
  -- Tighter ratio bounds `c' ≤ (E q)_i / (E q')_i ≤ C'` via `E i j ≥ ε`
  let c' : ℝ := c + ε * (1 - c)
  let C' : ℝ := C - ε * (C - 1)
  have hc'_pos : 0 < c' := by dsimp only [c']; nlinarith
  have hC'_pos : 0 < C' := by dsimp only [C']; nlinarith
  have hEq'_le1 : ∀ i, ∑ j : Fin m, E i j * q' j ≤ 1 := by
    intro i
    calc ∑ j : Fin m, E i j * q' j ≤ ∑ j : Fin m, 1 * q' j :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hE_le1 i j) (hq' j).le
      _ = 1 := by simpa using hsum_q'
  have hE_lower : ∀ i, ∑ j : Fin m, E i j * (c' * q' j) ≤ ∑ j : Fin m, E i j * q j := by
    intro i
    have hdiff : ∑ j : Fin m, E i j * (q j - c * q' j) ≥ ε * (1 - c) := by
      have h1 : ∑ j : Fin m, ε * (q j - c * q' j) ≤ ∑ j : Fin m, E i j * (q j - c * q' j) :=
        Finset.sum_le_sum fun j _ =>
          mul_le_mul_of_nonneg_right (hE_ge i j) (sub_nonneg.mpr (hc_le j))
      have h2 : ∑ j : Fin m, ε * (q j - c * q' j) = ε * (1 - c) := by
        rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_q, hsum_q', mul_one]
      linarith
    have hexpand : ∑ j : Fin m, E i j * (q j - c * q' j) =
        (∑ j : Fin m, E i j * q j) - c * ∑ j : Fin m, E i j * q' j := by
      simp_rw [mul_sub, Finset.sum_sub_distrib]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    have hscale : ∑ j : Fin m, E i j * (c' * q' j) = c' * ∑ j : Fin m, E i j * q' j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hscale]
    have h1 : ε * (1 - c) * ∑ j : Fin m, E i j * q' j ≤ ε * (1 - c) := by
      have hnn : 0 ≤ ε * (1 - c) := mul_nonneg hε.le (by linarith)
      nlinarith [hEq'_le1 i]
    dsimp only [c']
    linarith
  have hE_upper : ∀ i, ∑ j : Fin m, E i j * q j ≤ ∑ j : Fin m, E i j * (C' * q' j) := by
    intro i
    have hdiff : ∑ j : Fin m, E i j * (C * q' j - q j) ≥ ε * (C - 1) := by
      have h1 : ∑ j : Fin m, ε * (C * q' j - q j) ≤ ∑ j : Fin m, E i j * (C * q' j - q j) :=
        Finset.sum_le_sum fun j _ =>
          mul_le_mul_of_nonneg_right (hE_ge i j) (sub_nonneg.mpr (hC_ge j))
      have h2 : ∑ j : Fin m, ε * (C * q' j - q j) = ε * (C - 1) := by
        rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_q, hsum_q', mul_one]
      linarith
    have hexpand : ∑ j : Fin m, E i j * (C * q' j - q j) =
        C * (∑ j : Fin m, E i j * q' j) - ∑ j : Fin m, E i j * q j := by
      simp_rw [mul_sub, Finset.sum_sub_distrib]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    have hscale : ∑ j : Fin m, E i j * (C' * q' j) = C' * ∑ j : Fin m, E i j * q' j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hscale]
    have h1 : ε * (C - 1) * ∑ j : Fin m, E i j * q' j ≤ ε * (C - 1) := by
      have hnn : 0 ≤ ε * (C - 1) := mul_nonneg hε.le (by linarith)
      nlinarith [hEq'_le1 i]
    dsimp only [C']
    linarith
  -- Apply `E`-monotonicity and homogeneity of `f`!
  have hf_lower : ∀ j, c' * f q' j ≤ f q j := by
    have h1 := f_mono_of_E_le hV_nn hV_sum hE_nn hf (fun j => mul_pos hc'_pos (hq' j)) hq hE_lower
    rw [f_smul hV_nn hV_sum hE_sum hf hq' hc'_pos] at h1
    exact h1
  have hf_upper : ∀ j, f q j ≤ C' * f q' j := by
    have h1 := f_mono_of_E_le hV_nn hV_sum hE_nn hf hq (fun j => mul_pos hC'_pos (hq' j)) hE_upper
    rw [f_smul hV_nn hV_sum hE_sum hf hq' hC'_pos] at h1
    exact h1
  have hfq'_pos : ∀ j, 0 < f q' j := (hf q' hq').1
  have hinf_ge : c' ≤ Finset.univ.inf' hne (fun j => f q j / f q' j) := by
    rw [Finset.le_inf'_iff]
    intro j _
    exact (le_div_iff₀ (hfq'_pos j)).mpr (hf_lower j)
  have hsup_le : Finset.univ.sup' hne (fun j => f q j / f q' j) ≤ C' := by
    rw [Finset.sup'_le_iff]
    intro j _
    exact (div_le_iff₀ (hfq'_pos j)).mpr (hf_upper j)
  unfold simplexOsc
  have hdiv_le : Finset.univ.sup' hne (fun j => f q j / f q' j) /
      Finset.univ.inf' hne (fun j => f q j / f q' j) ≤ C' / c' :=
    div_le_div₀ hC'_pos.le hsup_le hc'_pos hinf_ge
  have halg : C' / c' - 1 ≤ (1 - ε) * (C / c - 1) := by
    have hlhs : C' / c' - 1 = (1 - ε) * (C - c) / c' := by
      rw [div_sub_one hc'_pos.ne']
      congr 1
      dsimp only [c', C']
      ring
    have hrhs : (1 - ε) * (C / c - 1) = (1 - ε) * (C - c) / c := by
      rw [div_sub_one hc_pos.ne', mul_div_assoc]
    rw [hlhs, hrhs]
    have hnum_nn : 0 ≤ (1 - ε) * (C - c) := mul_nonneg (by linarith) (by linarith)
    have hc_le_c' : c ≤ c' := by dsimp only [c']; nlinarith
    exact div_le_div_of_nonneg_left hnum_nn hc_pos hc_le_c'
  linarith

/-! ### Section 4: OP's 2×2 Counterexample -/

lemma counterexample_2x2 :
    let V2 : Fin 2 → Fin 2 → ℝ := fun i j => if i = j then 1 else 0
    let E2 : Fin 2 → Fin 2 → ℝ := fun i j => if i ≠ j then 1 else 0
    let swap2 : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun q i => q (1 - i)
    (∀ i j, 0 ≤ V2 i j) ∧ (∀ i, ∑ j : Fin 2, V2 i j = 1) ∧
    (∀ i j, 0 ≤ E2 i j) ∧ (∀ j, ∑ i : Fin 2, E2 i j = 1) ∧
    (∀ q : Fin 2 → ℝ, (∀ j, 0 < q j) → IsUniquePosMinimizer V2 E2 q (swap2 q)) ∧
    (∀ q : Fin 2 → ℝ, q 0 ≠ q 1 → ¬ ∃ L : Fin 2 → ℝ, Tendsto (fun t => swap2^[t] q) atTop (𝓝 L)) := by
  intro V2 E2 swap2
  have hV_nn : ∀ i j, 0 ≤ V2 i j := fun i j => by dsimp only [V2]; split_ifs <;> norm_num
  have hV_sum : ∀ i, ∑ j : Fin 2, V2 i j = 1 := fun i => by fin_cases i <;> simp [V2, Fin.sum_univ_two]
  have hE_nn : ∀ i j, 0 ≤ E2 i j := fun i j => by dsimp only [E2]; split_ifs <;> norm_num
  have hE_sum : ∀ j, ∑ i : Fin 2, E2 i j = 1 := fun j => by fin_cases j <;> simp [E2, Fin.sum_univ_two]
  have hmin_ratio : ∀ (p : Fin 2 → ℝ) (i : Fin 2), minRatio V2 p i = p i := by
    intro p i
    unfold minRatio
    have hset : {j : Fin 2 | 0 < V2 i j} = {i} := by
      ext j
      simp only [Set.mem_setOf_eq, Set.mem_singleton_iff, V2]
      by_cases h : i = j
      · subst h; simp
      · simp [h, Ne.symm h]
    rw [hset, Set.image_singleton, csInf_singleton]
    simp [V2]
  have hobj_eq : ∀ q p : Fin 2 → ℝ,
      obj V2 E2 q p = (p 0 + p 1) - (q 1 * Real.log (p 0) + q 0 * Real.log (p 1)) := by
    intro q p
    unfold obj
    simp only [Fin.sum_univ_two, hmin_ratio, E2]
    simp
  have hmin : ∀ q : Fin 2 → ℝ, (∀ j, 0 < q j) → IsUniquePosMinimizer V2 E2 q (swap2 q) := by
    intro q hq
    have hsw0 : swap2 q 0 = q 1 := rfl
    have hsw1 : swap2 q 1 = q 0 := rfl
    refine ⟨fun j => by fin_cases j <;> simp [swap2, hq 0, hq 1], ?_, ?_⟩
    · intro p hp
      rw [hobj_eq, hobj_eq, hsw0, hsw1]
      have h0 := Real.log_le_sub_one_of_pos (div_pos (hp 0) (hq 1))
      have h1 := Real.log_le_sub_one_of_pos (div_pos (hp 1) (hq 0))
      rw [Real.log_div (hp 0).ne' (hq 1).ne'] at h0
      rw [Real.log_div (hp 1).ne' (hq 0).ne'] at h1
      have hm0 : q 1 * (Real.log (p 0) - Real.log (q 1)) ≤ p 0 - q 1 := by
        have hmul : q 1 * (p 0 / q 1 - 1) = p 0 - q 1 := by
          rw [mul_sub, mul_div_cancel₀ _ (hq 1).ne', mul_one]
        linarith [mul_le_mul_of_nonneg_left h0 (hq 1).le]
      have hm1 : q 0 * (Real.log (p 1) - Real.log (q 0)) ≤ p 1 - q 0 := by
        have hmul : q 0 * (p 1 / q 0 - 1) = p 1 - q 0 := by
          rw [mul_sub, mul_div_cancel₀ _ (hq 0).ne', mul_one]
        linarith [mul_le_mul_of_nonneg_left h1 (hq 0).le]
      linarith
    · intro p hp hle
      rw [hobj_eq, hobj_eq, hsw0, hsw1] at hle
      have h0_eq : p 0 = q 1 := by
        by_contra hne0
        have hdiv0 : p 0 / q 1 ≠ 1 := fun h => hne0 ((div_eq_one_iff_eq (hq 1).ne').mp h)
        have hs0 := Real.log_lt_sub_one_of_pos (div_pos (hp 0) (hq 1)) hdiv0
        have h1 := Real.log_le_sub_one_of_pos (div_pos (hp 1) (hq 0))
        rw [Real.log_div (hp 0).ne' (hq 1).ne'] at hs0
        rw [Real.log_div (hp 1).ne' (hq 0).ne'] at h1
        have hm0 : q 1 * (Real.log (p 0) - Real.log (q 1)) < p 0 - q 1 := by
          have hmul : q 1 * (p 0 / q 1 - 1) = p 0 - q 1 := by
            rw [mul_sub, mul_div_cancel₀ _ (hq 1).ne', mul_one]
          linarith [mul_lt_mul_of_pos_left hs0 (hq 1)]
        have hm1 : q 0 * (Real.log (p 1) - Real.log (q 0)) ≤ p 1 - q 0 := by
          have hmul : q 0 * (p 1 / q 0 - 1) = p 1 - q 0 := by
            rw [mul_sub, mul_div_cancel₀ _ (hq 0).ne', mul_one]
          linarith [mul_le_mul_of_nonneg_left h1 (hq 0).le]
        linarith
      have h1_eq : p 1 = q 0 := by
        by_contra hne1
        have hdiv1 : p 1 / q 0 ≠ 1 := fun h => hne1 ((div_eq_one_iff_eq (hq 0).ne').mp h)
        have h0 := Real.log_le_sub_one_of_pos (div_pos (hp 0) (hq 1))
        have hs1 := Real.log_lt_sub_one_of_pos (div_pos (hp 1) (hq 0)) hdiv1
        rw [Real.log_div (hp 0).ne' (hq 1).ne'] at h0
        rw [Real.log_div (hp 1).ne' (hq 0).ne'] at hs1
        have hm0 : q 1 * (Real.log (p 0) - Real.log (q 1)) ≤ p 0 - q 1 := by
          have hmul : q 1 * (p 0 / q 1 - 1) = p 0 - q 1 := by
            rw [mul_sub, mul_div_cancel₀ _ (hq 1).ne', mul_one]
          linarith [mul_le_mul_of_nonneg_left h0 (hq 1).le]
        have hm1 : q 0 * (Real.log (p 1) - Real.log (q 0)) < p 1 - q 0 := by
          have hmul : q 0 * (p 1 / q 0 - 1) = p 1 - q 0 := by
            rw [mul_sub, mul_div_cancel₀ _ (hq 0).ne', mul_one]
          linarith [mul_lt_mul_of_pos_left hs1 (hq 0)]
        linarith
      funext j
      fin_cases j
      · exact h0_eq
      · exact h1_eq
  have hnonconv : ∀ q : Fin 2 → ℝ, q 0 ≠ q 1 →
      ¬ ∃ L : Fin 2 → ℝ, Tendsto (fun t => swap2^[t] q) atTop (𝓝 L) := by
    intro q hne ⟨L, hL⟩
    have hinv : ∀ r : Fin 2 → ℝ, swap2 (swap2 r) = r := fun r => by
      funext j; fin_cases j <;> rfl
    have heven : ∀ k : ℕ, swap2^[2 * k] q = q := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, Function.iterate_succ_apply',
          Function.iterate_succ_apply', ih, hinv]
    have hodd : ∀ k : ℕ, swap2^[2 * k + 1] q = swap2 q := by
      intro k
      rw [Function.iterate_succ_apply', heven k]
    have hL0 := (tendsto_pi_nhds.mp hL) 0
    have h2k : Tendsto (fun k : ℕ => 2 * k) atTop atTop :=
      tendsto_atTop_atTop.mpr fun b => ⟨b, fun a ha => by omega⟩
    have h2k1 : Tendsto (fun k : ℕ => 2 * k + 1) atTop atTop :=
      tendsto_atTop_atTop.mpr fun b => ⟨b, fun a ha => by omega⟩
    have hsub_even : Tendsto (fun k : ℕ => swap2^[2 * k] q 0) atTop (𝓝 (L 0)) := hL0.comp h2k
    have hsub_odd : Tendsto (fun k : ℕ => swap2^[2 * k + 1] q 0) atTop (𝓝 (L 0)) := hL0.comp h2k1
    have hconst_even : (fun k : ℕ => swap2^[2 * k] q 0) = fun _ => q 0 :=
      funext fun k => by rw [heven k]
    have hconst_odd : (fun k : ℕ => swap2^[2 * k + 1] q 0) = fun _ => q 1 :=
      funext fun k => by rw [hodd k]; rfl
    rw [hconst_even] at hsub_even
    rw [hconst_odd] at hsub_odd
    have hq0 : q 0 = L 0 := tendsto_nhds_unique tendsto_const_nhds hsub_even
    have hq1 : q 1 = L 0 := tendsto_nhds_unique tendsto_const_nhds hsub_odd
    exact hne (hq0.trans hq1.symm)
  exact ⟨hV_nn, hV_sum, hE_nn, hE_sum, hmin, hnonconv⟩

/-! ### Section 5: Assemble `OMA.S_mo_366817.main` -/

theorem main_proof :
    (∀ {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
      (V E : Fin n → Fin m → ℝ) (f : (Fin m → ℝ) → (Fin m → ℝ)),
      (∀ i j, 0 ≤ V i j) →
      (∀ i, ∑ j : Fin m, V i j = 1) →
      (∀ i j, 0 ≤ E i j) →
      (∀ j, ∑ i : Fin n, E i j = 1) →
      (∀ q : Fin m → ℝ, (∀ j, 0 < q j) → IsUniquePosMinimizer V E q (f q)) →
      (∀ q : Fin m → ℝ, (∀ j, 0 < q j) → ∑ j : Fin m, f q j = ∑ j : Fin m, q j) ∧
      (∀ (q : Fin m → ℝ) (c : ℝ), (∀ j, 0 < q j) → 0 < c →
        f (fun j => c * q j) = fun j => c * f q j) ∧
      (∀ q q' p p' : Fin m → ℝ,
        (∀ j, 0 ≤ q' j) → (∀ j, q j ≤ q' j) → (∀ j, 0 < p j) → (∀ j, 0 < p' j) →
        obj V E q (fun j => min (p j) (p' j)) + obj V E q' (fun j => max (p j) (p' j)) ≤
          obj V E q p + obj V E q' p') ∧
      (∀ q q' : Fin m → ℝ, (∀ j, 0 < q j) → (∀ j, q j ≤ q' j) → ∀ j, f q j ≤ f q' j) ∧
      (∀ ε : ℝ, 0 < ε → (∀ i j, ε ≤ E i j) →
        ε ≤ 1 ∧
        (∀ q q' : Fin m → ℝ,
          (∀ j, 0 < q j) → (∀ j, 0 < q' j) →
          ∑ j : Fin m, q j = 1 → ∑ j : Fin m, q' j = 1 →
          simplexOsc hm (f q) (f q') ≤ (1 - ε) * simplexOsc hm q q') ∧
        (∀ p0 : Fin m → ℝ, (∀ j, 0 < p0 j) → ∑ j : Fin m, p0 j = 1 →
          ∃ pStar : Fin m → ℝ,
            Tendsto (fun t => f^[t] p0) atTop (𝓝 pStar) ∧
            ∀ (t : ℕ) (j : Fin m),
              |f^[t] p0 j - pStar j| ≤ ((1 - ε) ^ t / ε) * simplexOsc hm (f p0) p0))) ∧
    (let V2 : Fin 2 → Fin 2 → ℝ := fun i j => if i = j then 1 else 0
     let E2 : Fin 2 → Fin 2 → ℝ := fun i j => if i ≠ j then 1 else 0
     let swap2 : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun q i => q (1 - i)
     (∀ i j, 0 ≤ V2 i j) ∧ (∀ i, ∑ j : Fin 2, V2 i j = 1) ∧
     (∀ i j, 0 ≤ E2 i j) ∧ (∀ j, ∑ i : Fin 2, E2 i j = 1) ∧
     (∀ q : Fin 2 → ℝ, (∀ j, 0 < q j) → IsUniquePosMinimizer V2 E2 q (swap2 q)) ∧
     (∀ q : Fin 2 → ℝ, q 0 ≠ q 1 → ¬ ∃ L : Fin 2 → ℝ, Tendsto (fun t => swap2^[t] q) atTop (𝓝 L))) := by
  refine ⟨?_, counterexample_2x2⟩
  intro n m hn hm V E f hV_nn hV_sum hE_nn hE_sum hf
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact fun q hq => sum_eq_of_minimizer hm hV_nn hV_sum hE_sum hq (hf q hq)
  · exact fun q c hq hc => f_smul hV_nn hV_sum hE_sum hf hq hc
  · intro q q' p p' hq'_nn hqq' hp hp'
    exact obj_submodular_of_E_le hV_nn hV_sum q q' p p'
      (fun i => Finset.sum_nonneg fun j _ => mul_nonneg (hE_nn i j) (hq'_nn j))
      (fun i => Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hqq' j) (hE_nn i j))
      hp hp'
  · intro q q' hq hqq'
    exact f_mono_of_E_le hV_nn hV_sum hE_nn hf hq (fun j => lt_of_lt_of_le (hq j) (hqq' j))
      (fun i => Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hqq' j) (hE_nn i j))
  · intro ε hε hE_ge
    have hε_le1 : ε ≤ 1 := by
      have h1 := hE_sum ⟨0, hm⟩
      have h2 : ε ≤ ∑ i : Fin n, E i ⟨0, hm⟩ :=
        (hE_ge ⟨0, hn⟩ ⟨0, hm⟩).trans
          (Finset.single_le_sum (fun i _ => hE_nn i ⟨0, hm⟩) (Finset.mem_univ (⟨0, hn⟩ : Fin n)))
      linarith
    have hcon : ∀ q q' : Fin m → ℝ,
        (∀ j, 0 < q j) → (∀ j, 0 < q' j) →
        ∑ j : Fin m, q j = 1 → ∑ j : Fin m, q' j = 1 →
        simplexOsc hm (f q) (f q') ≤ (1 - ε) * simplexOsc hm q q' :=
      fun q q' hq hq' hsq hsq' =>
        simplexOsc_contract hn hm hV_nn hV_sum hE_nn hE_sum hf hε hE_ge hq hq' hsq hsq'
    refine ⟨hε_le1, hcon, ?_⟩
    intro p0 hp0 hsum0
    have hiter_pos : ∀ t : ℕ, (∀ j, 0 < f^[t] p0 j) ∧ ∑ j : Fin m, f^[t] p0 j = 1 := by
      intro t
      induction t with
      | zero => exact ⟨hp0, hsum0⟩
      | succ t ih =>
        rw [Function.iterate_succ_apply']
        exact ⟨(hf _ ih.1).1, (sum_eq_of_minimizer hm hV_nn hV_sum hE_sum ih.1 (hf _ ih.1)).trans ih.2⟩
    have hosc_decay : ∀ t : ℕ,
        simplexOsc hm (f^[t + 1] p0) (f^[t] p0) ≤ (1 - ε) ^ t * simplexOsc hm (f p0) p0 := by
      intro t
      induction t with
      | zero => simp
      | succ t ih =>
        have h1 := hcon (f^[t + 1] p0) (f^[t] p0) (hiter_pos (t + 1)).1 (hiter_pos t).1
          (hiter_pos (t + 1)).2 (hiter_pos t).2
        have hlhs : f^[t + 1 + 1] p0 = f (f^[t + 1] p0) := Function.iterate_succ_apply' f (t + 1) p0
        have hrhs : f^[t + 1] p0 = f (f^[t] p0) := Function.iterate_succ_apply' f t p0
        calc simplexOsc hm (f^[t + 1 + 1] p0) (f^[t + 1] p0)
            = simplexOsc hm (f (f^[t + 1] p0)) (f (f^[t] p0)) := by rw [hlhs, hrhs]
          _ ≤ (1 - ε) * simplexOsc hm (f^[t + 1] p0) (f^[t] p0) := h1
          _ ≤ (1 - ε) * ((1 - ε) ^ t * simplexOsc hm (f p0) p0) :=
              mul_le_mul_of_nonneg_left ih (by linarith)
          _ = (1 - ε) ^ (t + 1) * simplexOsc hm (f p0) p0 := by rw [pow_succ']; ring
    have hdist_step : ∀ t : ℕ,
        dist (f^[t] p0) (f^[t + 1] p0) ≤ simplexOsc hm (f p0) p0 * (1 - ε) ^ t := by
      intro t
      have hosc_nn : 0 ≤ simplexOsc hm (f p0) p0 :=
        simplexOsc_nonneg hm (hiter_pos 1).1 hp0
      rw [dist_pi_le_iff (mul_nonneg hosc_nn (pow_nonneg (by linarith) t))]
      intro j
      rw [Real.dist_eq, abs_sub_comm]
      have h1 := abs_sub_le_simplexOsc hm (hiter_pos (t + 1)).1 (hiter_pos t).1
        (hiter_pos (t + 1)).2 (hiter_pos t).2 j
      exact h1.trans ((hosc_decay t).trans (by rw [mul_comm]))
    have h1sub_lt1 : 1 - ε < 1 := by linarith
    have hcauchy : CauchySeq (fun t => f^[t] p0) :=
      cauchySeq_of_le_geometric (1 - ε) (simplexOsc hm (f p0) p0) h1sub_lt1 hdist_step
    rcases cauchySeq_tendsto_of_complete hcauchy with ⟨pStar, hpStar⟩
    refine ⟨pStar, hpStar, fun t j => ?_⟩
    have hdist_lim := dist_le_of_le_geometric_of_tendsto (1 - ε) (simplexOsc hm (f p0) p0)
      h1sub_lt1 hdist_step hpStar t
    have hcoord : |f^[t] p0 j - pStar j| ≤ dist (f^[t] p0) pStar := by
      simpa [Real.dist_eq] using dist_le_pi_dist (f^[t] p0) pStar j
    have hsimp : simplexOsc hm (f p0) p0 * (1 - ε) ^ t / (1 - (1 - ε)) =
        ((1 - ε) ^ t / ε) * simplexOsc hm (f p0) p0 := by
      have : 1 - (1 - ε) = ε := by ring
      rw [this]; ring
    rw [hsimp] at hdist_lim
    exact hcoord.trans hdist_lim

end OMA.P_mo_366817

/-- Main theorem establishing `OMA.S_mo_366817.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_366817.main :=
  OMA.P_mo_366817.main_proof
