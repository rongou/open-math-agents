import OMAReductions.R_wp_erdos_conjecture_on_arithmetic_progressions_R2

-- Proof of wp-erdos-conjecture-on-arithmetic-progressions.R2.H1
-- Credit: @bigdegenenergy

/-!
# Piecewise syndetic sets contain arbitrarily long arithmetic progressions

We prove `OMA.R_wp_erdos_conjecture_on_arithmetic_progressions_R2.H1`, showing that every
piecewise syndetic subset `A ⊆ ℕ` (with bounded gaps `< M` on arbitrarily long intervals
`[N, N + L)`) contains nonconstant arithmetic progressions of every length `k`.

The proof derives finitary van der Waerden's theorem directly from Mathlib's Hales–Jewett theorem
(`Combinatorics.Line.exists_mono_in_high_dimension`) on the alphabet `Fin k` with `Fin M` colors:
for a sufficiently high dimension `ι`, every point `x : ι → Fin k` has coordinate sum
`f x = ∑ j : ι, (x j).val < Fintype.card ι * k + 1`, so on a witness interval `[N, N + L)` we
color `x` by a gap `r < M` with `N + f x + r ∈ A`. A monochromatic combinatorial line then
projects under `f` to an arithmetic progression of length `k` and positive step `d` in `A`.
-/

theorem OMA.solution : OMA.R_wp_erdos_conjecture_on_arithmetic_progressions_R2.H1 := by
  intro A _ _ ⟨M, _, hPS⟩ k
  obtain ⟨ι, hFin, hHJ⟩ := Combinatorics.Line.exists_mono_in_high_dimension (Fin k) (Fin M)
  let : Fintype ι := hFin
  let f : (ι → Fin k) → ℕ := fun x => ∑ j : ι, (x j).val
  let L : ℕ := Fintype.card ι * k + 1
  have hf : ∀ x : ι → Fin k, f x < L := by
    intro x
    have hle : ∑ j : ι, (x j).val ≤ ∑ _ : ι, k :=
      Finset.sum_le_sum fun j _ => Nat.le_of_lt (x j).isLt
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul] at hle
    exact Nat.lt_succ_of_le hle
  obtain ⟨N, hN⟩ := hPS L
  let C : (ι → Fin k) → Fin M := fun x =>
    ⟨Classical.choose (hN (f x) (hf x)), (Classical.choose_spec (hN (f x) (hf x))).1⟩
  have hC : ∀ x : ι → Fin k, N + f x + (C x).val ∈ A := fun x =>
    (Classical.choose_spec (hN (f x) (hf x))).2
  obtain ⟨l, c, hl⟩ := hHJ C
  let b : ℕ := ∑ j : ι, match l.idxFun j with | none => 0 | some y => y.val
  let d : ℕ := (Finset.univ.filter fun j : ι => l.idxFun j = none).card
  have hd : 0 < d := by
    obtain ⟨j₀, hj₀⟩ := l.proper
    exact Finset.card_pos.mpr ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, hj₀⟩⟩
  have hfl : ∀ i : Fin k, f (l i) = b + i.val * d := by
    intro i
    have hterm : ∀ j : ι, (l i j).val =
        (match l.idxFun j with | none => 0 | some y => y.val) +
        (if l.idxFun j = none then i.val else 0) := by
      intro j
      change ((l.idxFun j).getD i).val = _
      cases hj : l.idxFun j with
      | none => simp
      | some y => simp
    calc
      f (l i) = ∑ j : ι, ((match l.idxFun j with | none => 0 | some y => y.val) +
          (if l.idxFun j = none then i.val else 0)) := by
        simp_rw [f, hterm]
      _ = b + ∑ j : ι, (if l.idxFun j = none then i.val else 0) := by
        rw [Finset.sum_add_distrib]
      _ = b + d * i.val := by
        rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
      _ = b + i.val * d := by
        rw [Nat.mul_comm]
  refine ⟨N + b + c.val, d, hd, fun i => ?_⟩
  have hmem := hC (l i)
  rw [hl i, hfl i] at hmem
  have heq : N + b + c.val + i.val * d = N + (b + i.val * d) + c.val := by omega
  rw [heq]
  exact hmem
