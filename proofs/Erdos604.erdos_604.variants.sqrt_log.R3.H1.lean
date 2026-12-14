import OMAReductions.R_Erdos604_erdos_604_variants_sqrt_log_R3
import Mathlib

/-!
# Proof of Step H1 for Erdős Problem 604 (√log variant, Reduction R3)

-- Credit: @bigdegenenergy

We prove `OMA.R_Erdos604_erdos_604_variants_sqrt_log_R3.H1`: for any finite planar set
`A : Finset ℝ²` in which every collinear subset has size at most `k`,
`A.card - 1 ≤ (k + 1) * A.sup (distinctDistancesFrom A)`.

The proof double-counts ordered isosceles triples `(x, (y, z)) ∈ A × A.offDiag` satisfying
`dist y x = dist z x`:
- Grouping by `(y, z) ∈ A.offDiag`, all points `x ∈ A` equidistant from `y` and `z` lie on the
  perpendicular bisector of `y` and `z`, which is a line in `ℝ²`, so at most `k` such `x` exist.
- Grouping by `x ∈ A` and applying Cauchy–Schwarz across distance fibers from `x` yields
  `(A.card - 1) ^ 2 ≤ M * (T_x + (A.card - 1))`, where `M = A.sup (distinctDistancesFrom A)`.
Summing over `x ∈ A` and cancelling `A.card * (A.card - 1)` for `A.card ≥ 2` gives the bound.
-/

open scoped EuclideanGeometry Finset

namespace OMA.Proof_Erdos604_R3_H1

/-- In `ℝ²`, the perpendicular bisector `{x : ℝ² | dist y x = dist z x}` of two distinct points
`y ≠ z` is collinear. -/
private lemma collinear_equidistant (y z : ℝ²) (hyz : y ≠ z) :
    Collinear ℝ {x : ℝ² | dist y x = dist z x} := by
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  let a : ℝ := z 0 - y 0
  let b : ℝ := z 1 - y 1
  have hab : a ^ 2 + b ^ 2 ≠ 0 := by
    intro h0
    have ha : a = 0 := by nlinarith
    have hb : b = 0 := by nlinarith
    apply hyz
    ext i
    fin_cases i
    · change y 0 = z 0
      dsimp [a] at ha
      linarith
    · change y 1 = z 1
      dsimp [b] at hb
      linarith
  let p0 : ℝ² := (2 : ℝ)⁻¹ • (y + z)
  let v : ℝ² := WithLp.toLp 2 ![-b, a]
  refine ⟨p0, v, fun x hx => ?_⟩
  have hsq : dist y x ^ 2 = dist z x ^ 2 := by
    have hx' : dist y x = dist z x := hx
    rw [hx']
  rw [EuclideanSpace.dist_sq_eq, EuclideanSpace.dist_sq_eq,
      Fin.sum_univ_two, Fin.sum_univ_two] at hsq
  simp only [Real.dist_eq, sq_abs] at hsq
  have horth : (x 0 - p0 0) * a + (x 1 - p0 1) * b = 0 := by
    have hp00 : p0 0 = (y 0 + z 0) / 2 := by simp [p0]; ring
    have hp01 : p0 1 = (y 1 + z 1) / 2 := by simp [p0]; ring
    rw [hp00, hp01]
    dsimp [a, b]
    linarith
  refine ⟨(-(x 0 - p0 0) * b + (x 1 - p0 1) * a) / (a ^ 2 + b ^ 2), ?_⟩
  ext i
  fin_cases i
  · change x 0 = ((-(x 0 - p0 0) * b + (x 1 - p0 1) * a) / (a ^ 2 + b ^ 2)) * (-b) + p0 0
    field_simp [hab]
    linear_combination a * horth
  · change x 1 = ((-(x 0 - p0 0) * b + (x 1 - p0 1) * a) / (a ^ 2 + b ^ 2)) * a + p0 1
    field_simp [hab]
    linear_combination b * horth

/-- For any finite set `s`, `s.offDiag.card + s.card = s.card ^ 2`. -/
private lemma card_offDiag_add_card {α : Type*} [DecidableEq α] (s : Finset α) :
    s.offDiag.card + s.card = s.card ^ 2 := by
  rw [Finset.offDiag_card, sq]
  exact Nat.sub_add_cancel (Nat.le_mul_self s.card)

end OMA.Proof_Erdos604_R3_H1

theorem OMA.solution : OMA.R_Erdos604_erdos_604_variants_sqrt_log_R3.H1 := by
  classical
  intro A k hk
  set n : ℕ := A.card with hn_def
  set M : ℕ := A.sup (distinctDistancesFrom A) with hM_def
  by_cases hn : n ≤ 1
  · have : n - 1 = 0 := by omega
    simp [this]
  -- Double sum of ordered isosceles triples `(x, (y, z)) ∈ A × A.offDiag` with `dist y x = dist z x`.
  let T_x : ℝ² → ℕ := fun x =>
    (A.offDiag.filter (fun p => dist p.1 x = dist p.2 x)).card
  let B_p : ℝ² × ℝ² → ℕ := fun p =>
    (A.filter (fun x => dist p.1 x = dist p.2 x)).card
  have hdouble : ∑ x ∈ A, T_x x = ∑ p ∈ A.offDiag, B_p p := by
    have hL : ∑ x ∈ A, T_x x =
        ∑ x ∈ A, ∑ p ∈ A.offDiag, (if dist p.1 x = dist p.2 x then 1 else 0) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      exact Finset.card_filter _ _
    have hR : ∑ p ∈ A.offDiag, B_p p =
        ∑ p ∈ A.offDiag, ∑ x ∈ A, (if dist p.1 x = dist p.2 x then 1 else 0) := by
      refine Finset.sum_congr rfl fun p _ => ?_
      exact Finset.card_filter _ _
    rw [hL, hR, Finset.sum_comm]
  -- Upper bound via perpendicular bisector collinearity.
  have hupper : ∑ p ∈ A.offDiag, B_p p ≤ n * (n - 1) * k := by
    have hterm : ∀ p ∈ A.offDiag, B_p p ≤ k := by
      intro p hp
      have hpne : p.1 ≠ p.2 := (Finset.mem_offDiag.mp hp).2.2
      have hsub : A.filter (fun x => dist p.1 x = dist p.2 x) ⊆ A := Finset.filter_subset _ _
      have hcol : Collinear ℝ ((A.filter (fun x => dist p.1 x = dist p.2 x) : Finset ℝ²) : Set ℝ²) := by
        refine (OMA.Proof_Erdos604_R3_H1.collinear_equidistant p.1 p.2 hpne).subset ?_
        intro x hx
        exact (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2
      exact hk _ hsub hcol
    calc
      ∑ p ∈ A.offDiag, B_p p ≤ ∑ _p ∈ A.offDiag, k := Finset.sum_le_sum hterm
      _ = A.offDiag.card * k := by rw [Finset.sum_const, smul_eq_mul]
      _ = n * (n - 1) * k := by
        rw [Finset.offDiag_card, ← hn_def, Nat.mul_sub_one]
  -- Lower bound per pin `x ∈ A` via Cauchy–Schwarz on distance fibers.
  have hpin_lower : ∀ x ∈ A, (n - 1) ^ 2 ≤ M * (T_x x + (n - 1)) := by
    intro x hx
    let D : Finset ℝ := (A.erase x).image (fun y => dist y x)
    let F : ℝ → Finset ℝ² := fun r => (A.erase x).filter (fun y => dist y x = r)
    have hDcard : D.card = distinctDistancesFrom A x := by
      unfold distinctDistancesFrom
      congr 1
      ext r
      simp [D]
    have hDleM : D.card ≤ M := by
      rw [hDcard]
      exact Finset.le_sup hx
    have hsumF : ∑ r ∈ D, (F r).card = n - 1 := by
      have hmaps : ∀ y ∈ A.erase x, dist y x ∈ D :=
        fun y hy => Finset.mem_image_of_mem _ hy
      have hfib := Finset.card_eq_sum_card_fiberwise hmaps
      rw [Finset.card_erase_of_mem hx, ← hn_def] at hfib
      exact hfib.symm
    have hcs : (∑ r ∈ D, (F r).card) ^ 2 ≤ D.card * ∑ r ∈ D, (F r).card ^ 2 := by
      have hcs_int :
          (∑ r ∈ D, ((F r).card : ℤ)) ^ 2 ≤
            (D.card : ℤ) * ∑ r ∈ D, ((F r).card : ℤ) ^ 2 :=
        sq_sum_le_card_mul_sum_sq
      exact_mod_cast hcs_int
    have hsum_sq : ∑ r ∈ D, (F r).card ^ 2 ≤ T_x x + (n - 1) := by
      have hsplit : ∑ r ∈ D, (F r).card ^ 2 =
          (∑ r ∈ D, (F r).offDiag.card) + ∑ r ∈ D, (F r).card := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun r _ =>
          (OMA.Proof_Erdos604_R3_H1.card_offDiag_add_card (F r)).symm
      rw [hsplit, hsumF]
      refine Nat.add_le_add_right ?_ (n - 1)
      have hdisj : Set.PairwiseDisjoint (D : Set ℝ) (fun r => (F r).offDiag) := by
        intro r1 _ r2 _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        have h1 : dist p.1 x = r1 := (Finset.mem_filter.mp (Finset.mem_offDiag.mp hp1).1).2
        have h2 : dist p.1 x = r2 := (Finset.mem_filter.mp (Finset.mem_offDiag.mp hp2).1).2
        exact hne (h1.symm.trans h2)
      have hsub : D.biUnion (fun r => (F r).offDiag) ⊆
          A.offDiag.filter (fun p => dist p.1 x = dist p.2 x) := by
        intro p hp
        obtain ⟨r, _, hpr⟩ := Finset.mem_biUnion.mp hp
        obtain ⟨hp1, hp2, hpne⟩ := Finset.mem_offDiag.mp hpr
        obtain ⟨hp1E, hd1⟩ := Finset.mem_filter.mp hp1
        obtain ⟨hp2E, hd2⟩ := Finset.mem_filter.mp hp2
        refine Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr ?_, hd1.trans hd2.symm⟩
        exact ⟨Finset.mem_of_mem_erase hp1E, Finset.mem_of_mem_erase hp2E, hpne⟩
      calc
        ∑ r ∈ D, (F r).offDiag.card = (D.biUnion (fun r => (F r).offDiag)).card :=
          (Finset.card_biUnion hdisj).symm
        _ ≤ T_x x := Finset.card_le_card hsub
    calc
      (n - 1) ^ 2 = (∑ r ∈ D, (F r).card) ^ 2 := by rw [hsumF]
      _ ≤ D.card * ∑ r ∈ D, (F r).card ^ 2 := hcs
      _ ≤ M * ∑ r ∈ D, (F r).card ^ 2 := Nat.mul_le_mul_right _ hDleM
      _ ≤ M * (T_x x + (n - 1)) := Nat.mul_le_mul_left M hsum_sq
  -- Sum the per-pin lower bound over `x ∈ A` and combine with `hupper`.
  have htotal : n * (n - 1) * (n - 1) ≤ n * (n - 1) * ((k + 1) * M) := by
    calc
      n * (n - 1) * (n - 1) = ∑ _x ∈ A, (n - 1) ^ 2 := by
        rw [Finset.sum_const, smul_eq_mul, ← hn_def, sq, mul_assoc]
      _ ≤ ∑ x ∈ A, M * (T_x x + (n - 1)) := Finset.sum_le_sum hpin_lower
      _ = M * ∑ x ∈ A, (T_x x + (n - 1)) := by rw [Finset.mul_sum]
      _ = M * ((∑ x ∈ A, T_x x) + n * (n - 1)) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, ← hn_def]
      _ = M * ((∑ p ∈ A.offDiag, B_p p) + n * (n - 1)) := by rw [hdouble]
      _ ≤ M * (n * (n - 1) * k + n * (n - 1)) :=
        Nat.mul_le_mul_left M (Nat.add_le_add_right hupper _)
      _ = n * (n - 1) * ((k + 1) * M) := by ring
  have hpos : 0 < n * (n - 1) := by
    have h1 : 0 < n := by omega
    have h2 : 0 < n - 1 := by omega
    exact Nat.mul_pos h1 h2
  exact Nat.le_of_mul_le_mul_left htotal hpos
