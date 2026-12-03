import OMAStatements.S_arxiv_2609_27836
import Mathlib

/-!
# Explicit control of the sliding-window gap upper bound
Credit: @hristovassilev. The original problem is arXiv:2609.27836.
For the reciprocal sequence v, the correction vₙ − n − log(vₙ) increases
by at most 1/((n+3)(n+4)) per step. This proves both numerical claims in
the published target and leaves only the assertions about Markov kernels.
-/

namespace OMA.R_arxiv_2609_27836_R1

open OMA.S_arxiv_2609_27836

private noncomputable def v : ℕ → ℝ
  | 0 => 4
  | n+1 => v n + 1 + 1 / (v n - 1)

private theorem bounds (n : ℕ) : (n : ℝ) + 4 ≤ v n ∧ v n ≤ 2*((n : ℝ)+2) := by
  induction n with
  | zero => norm_num [v]
  | succ n ih =>
    have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
    have hd : 0 < v n - 1 := by linarith [ih.1]
    have hle : 1 / (v n - 1) ≤ 1 := (div_le_iff₀ hd).2 (by linarith [ih.1])
    simp only [v, Nat.cast_succ]
    constructor <;> linarith [ih.1, ih.2, one_div_pos.mpr hd]

private theorem reciprocal (n : ℕ) : upperBound n = (v n)⁻¹ := by
  induction n with
  | zero => norm_num [upperBound,v]
  | succ n ih =>
    have hv : 0 < v n := by linarith [(bounds n).1, Nat.cast_nonneg (α := ℝ) n]
    have hd : 0 < v n - 1 := by linarith [(bounds n).1, Nat.cast_nonneg (α := ℝ) n]
    have hn : 0 < v n + 1 + 1/(v n-1) := by positivity
    simp only [upperBound, ih, v]
    field_simp [hv.ne', hd.ne', hn.ne']
    ring

private noncomputable def correction (n : ℕ) := v n - n - Real.log (v n)

private theorem increment (n : ℕ) :
    0 ≤ correction (n+1) - correction n ∧
    correction (n+1) - correction n ≤ 1/((n : ℝ)+3) - 1/((n : ℝ)+4) := by
  have hb := (bounds n).1
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
  have hv : 0 < v n := by linarith
  have hd : 0 < v n-1 := by linarith
  have hp : 0 < v n/(v n-1) := div_pos hv hd
  have ratio : v (n+1) / v n = v n / (v n-1) := by
    rw [v]; field_simp [hv.ne', hd.ne']; ring
  have hv' : 0 < v (n+1) := by rw [v]; positivity
  have logdiff := Real.log_div hv'.ne' hv.ne'
  rw [ratio] at logdiff
  have d : correction (n+1)-correction n = 1/(v n-1)-Real.log (v n/(v n-1)) := by
    unfold correction
    rw [Nat.cast_succ]
    linarith only [logdiff, show v (n+1) = v n + 1 + 1/(v n-1) by rfl]
  have hi := Real.log_le_sub_one_of_pos hp
  have lo := Real.one_sub_inv_le_log_of_pos hp
  have e1 : v n/(v n-1)-1 = 1/(v n-1) := by field_simp [hd.ne']; ring
  have e2 : 1-(v n/(v n-1))⁻¹ = 1/v n := by field_simp [hv.ne', hd.ne']; ring
  rw [e1] at hi
  rw [e2] at lo
  rw [d]
  constructor
  · linarith
  · calc
      _ ≤ 1/(v n-1) - 1/v n := by linarith
      _ = 1/((v n-1)*v n) := by field_simp [hv.ne', hd.ne']; ring
      _ ≤ 1/(((n:ℝ)+3)*((n:ℝ)+4)) := by
        apply one_div_le_one_div_of_le (by positivity)
        exact mul_le_mul (by linarith) hb (by positivity) hd.le
      _ = _ := by field_simp; ring

private theorem correction_bounds (n : ℕ) : correction 0 ≤ correction n ∧
    correction n ≤ correction 0 + 1/3 - 1/((n : ℝ)+3) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    obtain ⟨lo,hi⟩ := increment n
    rw [Nat.cast_succ, show (n:ℝ)+1+3 = n+4 by ring]
    constructor <;> linarith [ih.1, ih.2]

private theorem log_error (n : ℕ) :
    |(upperBound n)⁻¹ - ((n:ℝ)+2) - Real.log ((n:ℝ)+2)| ≤ 4 := by
  have hb := bounds n
  have hn : 0 ≤ (n:ℝ) := Nat.cast_nonneg _
  have hv : 0 < v n := by linarith [hb.1]
  have hp : 0 < (n:ℝ)+2 := by positivity
  have h1 : 1 ≤ v n / ((n:ℝ)+2) := (le_div_iff₀ hp).2 (by linarith [hb.1])
  have h2 : v n / ((n:ℝ)+2) ≤ 2 := (div_le_iff₀ hp).2 hb.2
  have hlog := Real.log_nonneg h1
  have hlog' := Real.log_le_sub_one_of_pos (div_pos hv hp)
  have hd := Real.log_div hv.ne' hp.ne'
  have h4 := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 4)
  have h4' := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)
  obtain ⟨lo,hi⟩ := correction_bounds n
  unfold correction at lo hi
  norm_num only [v, Nat.cast_zero, sub_zero] at lo hi
  rw [reciprocal, inv_inv, abs_le]
  constructor <;> linarith [show 0 ≤ 1/((n:ℝ)+3) by positivity]

def H1 : Prop := ∀ m : ℕ, 2 ≤ m → ∃ c : ℝ, IsGLB (normalizedRatios m) c ∧
  1/(1080*(m:ℝ)) ≤ c ∧ c ≤ upperBound (m-2)

def H2 : Prop := IsGLB (normalizedRatios 2) (1/4 : ℝ)

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2609_27836.main := by
  intro h1 h2
  refine ⟨?_, ⟨4, by norm_num, ?_⟩, h2⟩
  · intro m hm
    obtain ⟨c,hc,lo,hi⟩ := h1 m hm
    refine ⟨c,hc,lo,hi,?_⟩
    obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hm
    simp only [Nat.add_sub_cancel_left, Nat.cast_add, Nat.cast_ofNat, reciprocal, ← one_div]
    apply one_div_le_one_div_of_le (by positivity)
    linarith [(bounds n).1]
  · intro m hm
    obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hm
    simpa [add_comm, add_left_comm, add_assoc] using log_error n

end OMA.R_arxiv_2609_27836_R1
