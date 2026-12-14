import OMAStatements.S_arxiv_2610_22550

-- Problem: Variance under dilation around the mean
-- Upstream: formal-conjectures statements/arxiv-2610.22550.lean:0 (declaration OMA.S_arxiv_2610_22550.main)
-- Credit: @Faisven22

open OMA.S_arxiv_2610_22550

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_22550.main := by
  intro ι _ w x t hw
  have hmean : mean w (fun i => mean w x + t * (x i - mean w x)) = mean w x := by
    unfold mean
    set μ : ℝ := ∑ j : ι, w j * x j
    have h1 : (∑ i : ι, w i * (μ + t * (x i - μ))) =
        ∑ i : ι, (w i * μ + t * (w i * x i) - t * (w i * μ)) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_mul, hw]
    dsimp only [μ]
    ring
  unfold variance
  rw [hmean]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring
