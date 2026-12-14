import OMAStatements.S_mo_17632
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.Positivity

open Filter Topology

namespace OMA.P17632

private theorem bound {a : ℕ → ℝ} (ha : ∀ i, 0 ≤ a i) (hm : Antitone a)
    (n i : ℕ) : a i ^ (n + 2) ≤ a 0 ^ n * a i ^ 2 := by
  rw [pow_add]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (ha i) (hm (Nat.zero_le i)) n)
    (sq_nonneg _)

private theorem powers {a : ℕ → ℝ} (ha : ∀ i, 0 ≤ a i) (hm : Antitone a)
    (hs : Summable (fun i => a i ^ 2)) (n : ℕ) : Summable (fun i => a i ^ (n + 2)) :=
  Summable.of_nonneg_of_le (fun i => pow_nonneg (ha i) _) (bound ha hm n) (hs.mul_left _)

private theorem head_le {a b : ℕ → ℝ} (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (ham : Antitone a) (hbm : Antitone b) (has : Summable (fun i => a i ^ 2))
    (hbs : Summable (fun i => b i ^ 2))
    (he : ∀ n : ℕ, (∑' i, a i ^ (n + 2)) = ∑' i, b i ^ (n + 2)) : a 0 ≤ b 0 := by
  by_contra! h
  have hpos := (hb 0).trans_lt h
  let S := ∑' i, b i ^ 2
  have lim : Tendsto (fun n : ℕ => (b 0 / a 0) ^ n * S) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (div_nonneg (hb 0) hpos.le) ((div_lt_one hpos).2 h)).mul_const S
  refine (pow_pos hpos 2).not_ge (ge_of_tendsto' lim fun n => ?_)
  rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ (pow_pos hpos n), mul_comm, ← pow_add]
  calc
    a 0 ^ (n + 2) ≤ ∑' i, a i ^ (n + 2) :=
      (powers ha ham has n).le_tsum 0 (fun i _ => pow_nonneg (ha i) _)
    _ = ∑' i, b i ^ (n + 2) := he n
    _ ≤ b 0 ^ n * S := by
      rw [show S = ∑' i, b i ^ 2 from rfl, ← tsum_mul_left]
      exact (powers hb hbm hbs n).tsum_le_tsum (bound hb hbm n) (hbs.mul_left _)

end OMA.P17632

open OMA.P17632 in
theorem OMA.solution : type_of% @OMA.S_mo_17632.main := by
  intro a b ha hb ham hbm has hbs he
  have hp (n : ℕ) : (∑' i, a i ^ (n + 2)) = ∑' i, b i ^ (n + 2) :=
    he _ (Nat.le_add_left 2 n)
  clear he
  funext k
  induction k generalizing a b with
  | zero =>
    exact le_antisymm (head_le ha hb ham hbm has hbs hp)
      (head_le hb ha hbm ham hbs has fun n => (hp n).symm)
  | succ k ih =>
    have eq0 := le_antisymm (head_le ha hb ham hbm has hbs hp)
      (head_le hb ha hbm ham hbs has fun n => (hp n).symm)
    refine ih (a := fun i => a (i + 1)) (b := fun i => b (i + 1)) (fun i => ha _) (fun i => hb _)
      (fun _ _ h => ham (Nat.add_le_add_right h 1)) (fun _ _ h => hbm (Nat.add_le_add_right h 1))
      ((summable_nat_add_iff 1).2 has) ((summable_nat_add_iff 1).2 hbs) (fun n => ?_)
    have eq := hp n
    rw [(powers ha ham has n).tsum_eq_zero_add, (powers hb hbm hbs n).tsum_eq_zero_add, eq0] at eq
    exact add_left_cancel eq
