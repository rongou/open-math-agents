import OMAStatements.S_arxiv_2312_01319
import Mathlib.Topology.MetricSpace.Bounded

-- Reduction R1 of arxiv-2312.01319 (The Erdos similarity conjecture):
-- Unconditionally settles all unbounded sets of reals (and records that sets
-- containing a nontrivial open interval satisfy the sub-exponential sequence
-- hypothesis H1), then splits bounded infinite sets into H1 (sets containing a
-- sub-exponential convergent sequence, Falconer 1984 / Eigen 1985) and H2
-- (bounded infinite sets with no such sequence).
-- Credit: @dynamicwebpaige

namespace OMA.R_arxiv_2312_01319_R1

/-- Every unbounded set of real numbers fails to embed affinely into `[0, 1]`. -/
theorem case_unbounded (A : Set ℝ) (hA : ¬ Bornology.IsBounded A) :
    ∃ E : Set ℝ, MeasurableSet E ∧ 0 < MeasureTheory.volume E ∧
      ∀ c d : ℝ, d ≠ 0 → ¬ (fun x : ℝ => c + d * x) '' A ⊆ E := by
  refine ⟨Set.Icc (0 : ℝ) 1, measurableSet_Icc, ?_, ?_⟩
  · rw [Real.volume_Icc]
    norm_num
  · intro c d hd hsub
    apply hA
    rw [Metric.isBounded_iff_subset_closedBall (0 : ℝ)]
    refine ⟨(1 + |c|) / |d|, ?_⟩
    intro x hx
    have hmem : c + d * x ∈ Set.Icc (0 : ℝ) 1 := hsub ⟨x, hx, rfl⟩
    have habs1 : |c + d * x| ≤ 1 := abs_le.mpr ⟨by linarith [hmem.1], hmem.2⟩
    have hdx : |d * x| ≤ 1 + |c| := by
      have htri := abs_sub (c + d * x) c
      have heq : (c + d * x) - c = d * x := by ring
      rw [heq] at htri
      linarith
    have hmul : |d| * |x| ≤ 1 + |c| := by
      rwa [abs_mul] at hdx
    have hdpos : 0 < |d| := abs_pos.mpr hd
    have hnorm : |x| ≤ (1 + |c|) / |d| := (le_div_iff₀ hdpos).mpr (by linarith)
    simpa [Metric.mem_closedBall, Real.dist_eq, Real.norm_eq_abs] using hnorm

/-- Any set containing a nontrivial open interval `(a, b)` contains a
sub-exponential convergent sequence, and is therefore covered by `H1`. -/
theorem exists_subexp_seq_of_Ioo_subset {A : Set ℝ} {a b : ℝ} (hab : a < b)
    (hsub : Set.Ioo a b ⊆ A) :
    ∃ (L : ℝ) (x : ℕ → ℝ),
      (∀ n, x n ∈ A) ∧ (∀ n, x n ≠ L) ∧
      Filter.Tendsto x Filter.atTop (nhds L) ∧
      Filter.Tendsto (fun n => |x (n + 1) - x n| / |x n - L|) Filter.atTop (nhds 0) := by
  refine ⟨a, fun n => a + (b - a) / ((n : ℝ) + 2), ?_, ?_, ?_, ?_⟩
  · intro n
    apply hsub
    have hpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hgt1 : (1 : ℝ) < (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    refine ⟨?_, ?_⟩
    · have : (0 : ℝ) < (b - a) / ((n : ℝ) + 2) := div_pos (sub_pos.mpr hab) hpos
      linarith
    · have : (b - a) / ((n : ℝ) + 2) < b - a := by
        rw [div_lt_iff₀ hpos]
        nlinarith
      linarith
  · intro n
    have hpos : (0 : ℝ) < (b - a) / ((n : ℝ) + 2) :=
      div_pos (sub_pos.mpr hab) (by positivity)
    linarith
  · have h0 : Filter.Tendsto (fun n : ℕ => (b - a) / ((n : ℝ) + 2)) Filter.atTop (nhds 0) := by
      have h1 : Filter.Tendsto (fun n : ℕ => ((n : ℝ) + 2)) Filter.atTop Filter.atTop :=
        Filter.tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop
      exact tendsto_const_nhds.div_atTop h1
    simpa using h0.const_add a
  · have heq : (fun n : ℕ =>
        |(a + (b - a) / (((n + 1 : ℕ) : ℝ) + 2)) - (a + (b - a) / ((n : ℝ) + 2))| /
          |(a + (b - a) / ((n : ℝ) + 2)) - a|) =
        fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 3) := by
      funext n
      have hba : 0 < b - a := sub_pos.mpr hab
      have hn2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      have hn3 : (0 : ℝ) < (n : ℝ) + 3 := by positivity
      have hnum : (a + (b - a) / (((n + 1 : ℕ) : ℝ) + 2)) - (a + (b - a) / ((n : ℝ) + 2)) =
          -((b - a) / (((n : ℝ) + 2) * ((n : ℝ) + 3))) := by
        push_cast
        field_simp
        ring
      have hden : (a + (b - a) / ((n : ℝ) + 2)) - a = (b - a) / ((n : ℝ) + 2) := by ring
      rw [hnum, hden, abs_neg, abs_of_pos (by positivity), abs_of_pos (by positivity)]
      field_simp
    rw [heq]
    have h1 : Filter.Tendsto (fun n : ℕ => ((n : ℝ) + 3)) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_add_const_right _ 3 tendsto_natCast_atTop_atTop
    exact tendsto_const_nhds.div_atTop h1

def H1 : Prop :=
  ∀ A : Set ℝ,
    (∃ (L : ℝ) (x : ℕ → ℝ),
      (∀ n, x n ∈ A) ∧ (∀ n, x n ≠ L) ∧
      Filter.Tendsto x Filter.atTop (nhds L) ∧
      Filter.Tendsto (fun n => |x (n + 1) - x n| / |x n - L|) Filter.atTop (nhds 0)) →
    ∃ E : Set ℝ, MeasurableSet E ∧ 0 < MeasureTheory.volume E ∧
      ∀ c d : ℝ, d ≠ 0 → ¬ (fun x : ℝ => c + d * x) '' A ⊆ E

def H2 : Prop :=
  ∀ A : Set ℝ, A.Infinite → Bornology.IsBounded A →
    (¬ ∃ (L : ℝ) (x : ℕ → ℝ),
      (∀ n, x n ∈ A) ∧ (∀ n, x n ≠ L) ∧
      Filter.Tendsto x Filter.atTop (nhds L) ∧
      Filter.Tendsto (fun n => |x (n + 1) - x n| / |x n - L|) Filter.atTop (nhds 0)) →
    ∃ E : Set ℝ, MeasurableSet E ∧ 0 < MeasureTheory.volume E ∧
      ∀ c d : ℝ, d ≠ 0 → ¬ (fun x : ℝ => c + d * x) '' A ⊆ E

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2312_01319.main := by
  intro h1 h2 A hinf
  by_cases hbdd : Bornology.IsBounded A
  · by_cases hseq : ∃ (L : ℝ) (x : ℕ → ℝ),
        (∀ n, x n ∈ A) ∧ (∀ n, x n ≠ L) ∧
        Filter.Tendsto x Filter.atTop (nhds L) ∧
        Filter.Tendsto (fun n => |x (n + 1) - x n| / |x n - L|) Filter.atTop (nhds 0)
    · exact h1 A hseq
    · exact h2 A hinf hbdd hseq
  · exact case_unbounded A hbdd

end OMA.R_arxiv_2312_01319_R1
