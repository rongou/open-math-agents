import OMAReductions.R_arxiv_2006_11634_R1

/-!
For the real fractional Collatz map of Brier, Géraud-Stewart and Naccache,
split the positive two-upper-branch descent problem into a bounded return and
a branch count on long excursions. As long as an orbit stays above 51, the
upper numerator is at most (154/51) times the current value. Five upper
branches in eight steps suffice even after reserving one full unit of descent.
The branch-count hypothesis concerns only seeds that survive the first twelve steps.
-/

namespace OMA.R_arxiv_2006_11634_R1_H1_R1

open OMA.S_arxiv_2006_11634

private theorem orbit_nonnegative (x : ℝ) (hx : 0 ≤ x) (t : ℕ) : 0 ≤ step^[t] x := by
  induction t with
  | zero => exact hx
  | succ n ih => rw [Function.iterate_succ_apply',step]; split <;> positivity

private theorem prefix_bound (x : ℝ) (u : ℕ → ℕ)
    (hu : ∀ i, u i = if 1/2 ≤ Int.fract (step^[i] x) then 1 else 0)
    (hl : ∀ i : ℕ, 51 ≤ step^[i] x) (n : ℕ) :
    (2 : ℝ)^n * step^[n] x ≤ x * (154/51 : ℝ)^(∑ i ∈ Finset.range n, u i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    let y := step^[n] x
    have hy : 51 ≤ y := hl n
    change (2 : ℝ)^n * y ≤ _ at ih
    rw [Function.iterate_succ_apply',pow_succ,Finset.sum_range_succ,hu n]
    change (2 : ℝ)^n * 2 * step y ≤ x * (154/51 : ℝ)^
      ((∑ i ∈ Finset.range n, u i) + (if 1/2 ≤ Int.fract y then 1 else 0))
    by_cases low : Int.fract y < 1/2
    · rw [if_neg (not_le.mpr low),Nat.add_zero,step,if_pos low]
      linarith only [ih]
    · rw [if_pos (le_of_not_gt low),pow_succ,step,if_neg low]
      calc
        (2 : ℝ)^n*2*((3*y+1)/2) = 2^n*(3*y+1) := by ring
        _ ≤ 2^n*((154/51)*y) := mul_le_mul_of_nonneg_left (by linarith only [hy]) (by positivity)
        _ = (2^n*y)*(154/51) := by ring
        _ ≤ (x*(154/51)^(∑ i ∈ Finset.range n, u i))*(154/51) :=
          mul_le_mul_of_nonneg_right ih (by norm_num)
        _ = _ := by ring

private theorem five_eighths (k : ℕ) (hk : 0 < k) :
    52 * (154/51 : ℝ)^(5*k) ≤ 51*(2 : ℝ)^(8*k) := by
  rw [pow_mul,pow_mul]
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
  induction r with
  | zero => norm_num
  | succ r ih =>
    calc
      52*((154/51 : ℝ)^5)^((r+1)+1) = (52*((154/51)^5)^(r+1))*((154/51)^5) := by ring
      _ ≤ (51*((2:ℝ)^8)^(r+1))*(2^8) :=
        mul_le_mul (ih (by omega)) (by norm_num) (by positivity) (by positivity)
      _ = _ := by
        change (51*((2:ℝ)^8)^(r+1))*(2^8) = 51*((2:ℝ)^8)^((r+1)+1)
        rw [pow_succ _ (r+1),mul_assoc]

/-- Bounded return below the cutoff, within the interval studied in arXiv:2006.11634. -/
def H1 : Prop :=
  ∀ x : ℝ, 5 ≤ x → x < 52 → 1/2 ≤ Int.fract x → 1/2 ≤ Int.fract (step x) →
    ∃ t : ℕ, step^[t] x ≤ 4

/-- Some prefix of length 8k uses the upper branch at most 5k times. -/
def H2 : Prop :=
  ∀ x : ℝ, 52 ≤ x → 1/2 ≤ Int.fract x → 1/2 ≤ Int.fract (step x) →
    (∀ t : ℕ, t ≤ 12 → x-1 < step^[t] x) →
    ∃ k : ℕ, 0 < k ∧
      (∑ i ∈ Finset.range (8*k), if 1/2 ≤ Int.fract (step^[i] x) then 1 else 0) ≤ 5*k

theorem main : H1 → H2 → OMA.R_arxiv_2006_11634_R1.H1 := by
  intro small sparsity x hx first second
  have hx0 : 0 ≤ x := by linarith
  by_contra! h
  have above (t : ℕ) : x-1 < step^[t] x := by
    have ht := h t
    rw [abs_of_nonneg hx0,abs_of_nonneg (orbit_nonnegative x hx0 t)] at ht
    linarith
  by_cases cut : x < 52
  · obtain ⟨t,ht⟩ := small x hx cut first second
    linarith [above t]
  have high : 52 ≤ x := le_of_not_gt cut
  obtain ⟨k,hk,hcount⟩ := sparsity x high first second (fun t _ => above t)
  let u (i : ℕ) : ℕ := if 1/2 ≤ Int.fract (step^[i] x) then 1 else 0
  change (∑ i ∈ Finset.range (8*k), u i) ≤ 5*k at hcount
  have bound := prefix_bound x u (fun _ => rfl) (fun i => by linarith [above i]) (8*k)
  have by_count := pow_le_pow_right₀ (by norm_num : 1 ≤ (154/51 : ℝ)) hcount
  have factor : 0 ≤ x/52 := by positivity
  have last : (x/52)*51 ≤ x-1 := by linarith
  have descend : (2 : ℝ)^(8*k)*step^[8*k] x ≤ 2^(8*k)*(x-1) := calc
    _ ≤ x*(154/51 : ℝ)^(5*k) := bound.trans (mul_le_mul_of_nonneg_left by_count hx0)
    _ = (x/52)*(52*(154/51 : ℝ)^(5*k)) := by ring
    _ ≤ (x/52)*(51*(2 : ℝ)^(8*k)) := mul_le_mul_of_nonneg_left (five_eighths k hk) factor
    _ = 2^(8*k)*((x/52)*51) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left last (by positivity)
  exact (not_le.mpr (above (8*k))) (le_of_mul_le_mul_left descend (by positivity))

end OMA.R_arxiv_2006_11634_R1_H1_R1
