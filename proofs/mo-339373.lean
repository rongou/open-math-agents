import OMAStatements.S_mo_339373
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Algebra.Order.Round

open OMA.S_mo_339373
open scoped BigOperators

private theorem fp (k : ℕ) : 0 < frequency k := by
  unfold frequency
  positivity

private noncomputable def rad (k : ℕ) : ℝ := Real.pi / (k.factorial : ℝ)

private noncomputable def ctr (k : ℕ) (y : ℝ) : ℝ :=
  ((round (frequency k * y / Real.pi - 1/2) : ℝ) + 1/2) * Real.pi / frequency k

private theorem phase (k : ℕ) (y : ℝ) :
    frequency k * ctr k y =
      (round (frequency k * y / Real.pi - 1/2) : ℝ) * Real.pi + Real.pi / 2 := by
  unfold ctr
  field_simp [(fp k).ne']
  <;> ring

private theorem near (k : ℕ) (y : ℝ) :
    |y - ctr k y| ≤ Real.pi / (2 * frequency k) := by
  have h := abs_sub_round (frequency k * y / Real.pi - 1/2)
  have hp := Real.pi_pos
  have hf := fp k
  have he : frequency k * (y - ctr k y) =
      Real.pi * (frequency k * y / Real.pi - 1/2 -
        (round (frequency k * y / Real.pi - 1/2) : ℝ)) := by
    rw [mul_sub, phase]
    field_simp
    <;> ring
  have hh := mul_le_mul_of_nonneg_left h hp.le
  have hh' : |Real.pi * (frequency k * y / Real.pi - 1/2 -
      (round (frequency k * y / Real.pi - 1/2) : ℝ))| ≤ Real.pi * (1/2) := by
    rw [abs_mul, abs_of_pos hp]
    exact hh
  rw [← he, abs_mul, abs_of_pos hf] at hh'
  rw [le_div_iff₀ (by positivity : 0 < 2 * frequency k)]
  linarith [hh']

private noncomputable def cs : ℕ → ℝ
  | 0 => ctr 2 0
  | n+1 => ctr (n+3) (cs n)

private theorem rad_step (k : ℕ) (hk : 2 ≤ k) :
    Real.pi / (2 * frequency (k+1)) + rad (k+1) ≤ rad k := by
  unfold frequency rad
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have hf : 0 < (k.factorial : ℝ) := by positivity
  have hK : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hp := Real.pi_pos
  have he : Real.pi / (2 * (((k : ℝ) + 1) * k.factorial / ((k : ℝ) + 1 + 1))) +
      Real.pi / (((k : ℝ) + 1) * k.factorial) =
      Real.pi / (k.factorial : ℝ) * ((k + 2 : ℝ) / 2 + 1) / (k + 1) := by
    field_simp
    <;> ring
  rw [he, div_le_iff₀ (by positivity : 0 < (k : ℝ) + 1)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith

private theorem good_arg : ∃ x : ℝ, ∀ k : ℕ, 2 ≤ k →
    Real.cos (frequency k * x)^2 ≤ Real.pi^2 / ((k : ℝ)+1)^2 := by
  let t : ℕ → Set ℝ := fun n => Metric.closedBall (cs n) (rad (n+2))
  have hr (k : ℕ) : 0 ≤ rad k := by unfold rad; positivity
  have hs (n : ℕ) : t (n+1) ⊆ t n := by
    intro x hx
    change dist x (cs (n+1)) ≤ rad (n+1+2) at hx
    change dist x (cs n) ≤ rad (n+2)
    have h := near (n+3) (cs n)
    have ht := rad_step (n+2) (by omega)
    have hh : dist (cs (n+1)) (cs n) ≤ Real.pi / (2 * frequency (n+3)) := by
      rw [dist_comm, Real.dist_eq]
      exact h
    have hd := dist_triangle x (cs (n+1)) (cs n)
    linarith
  obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed t hs
    (fun n => ⟨cs n, Metric.mem_closedBall_self (hr _)⟩)
    (isCompact_closedBall _ _) (fun n => Metric.isClosed_closedBall)
  refine ⟨x, fun k hk => ?_⟩
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, k = n+2 := ⟨k-2, by omega⟩
  have hx' := Set.mem_iInter.mp hx n
  change dist x (cs n) ≤ rad (n+2) at hx'
  rw [Real.dist_eq] at hx'
  have hphase : ∃ m : ℤ, frequency (n+2) * cs n = (m : ℝ) * Real.pi + Real.pi/2 := by
    cases n with
    | zero => exact ⟨_, phase 2 0⟩
    | succ n => exact ⟨_, phase (n+3) (cs n)⟩
  obtain ⟨m, hm⟩ := hphase
  let e := frequency (n+2) * (x - cs n)
  have he : |e| ≤ Real.pi / ((↑(n+2) : ℝ) + 1) := by
    dsimp [e]
    rw [abs_mul, abs_of_pos (fp _)]
    calc
      _ ≤ frequency (n+2) * rad (n+2) := mul_le_mul_of_nonneg_left hx' (fp _).le
      _ = _ := by unfold frequency rad; field_simp <;> ring
  have heq : frequency (n+2) * x = (e + Real.pi/2) + (m : ℝ)*Real.pi := by
    dsimp [e]
    rw [mul_sub, hm]
    ring
  rw [heq, Real.cos_add_int_mul_pi, Real.cos_add_pi_div_two, ← sq_abs, abs_mul, abs_neg_one_zpow,
    one_mul, abs_neg, sq_abs]
  have hsq := Real.sin_sq_le_sq (x := e)
  have hab := sq_le_sq.mpr (he.trans_eq (abs_of_nonneg (by positivity : 0 ≤ Real.pi / ((↑(n+2) : ℝ)+1))).symm)
  calc
    _ ≤ e^2 := hsq
    _ ≤ (Real.pi / ((↑(n+2) : ℝ)+1))^2 := hab
    _ = _ := by rw [div_pow]

theorem OMA.solution : type_of% @OMA.S_mo_339373.main := by
  left
  have hb (n : ℕ) (x : ℝ) : 0 ≤ connesSum n x := by
    exact Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hstep (n : ℕ) (x : ℝ) : connesSum (n+1) x =
      connesSum n x + Real.sin (frequency n * x)^2 := Finset.sum_range_succ _ _
  constructor
  · intro n x
    refine ⟨hb n x, ?_⟩
    have h2 : connesSum 2 x ≤ 2 - 7/16 := by
      simp [connesSum, Finset.sum_range_succ, frequency]
      rw [show (1+1 : ℝ)⁻¹ * x = x/2 by ring]
      have h := Real.cos_two_mul (x/2)
      rw [show 2 * (x/2) = x by ring] at h
      have h1 := Real.sin_sq_add_cos_sq x
      have h3 := Real.sin_sq_add_cos_sq (x/2)
      nlinarith [sq_nonneg (Real.cos x + 1/4)]
    rcases n with _ | _ | n
    · norm_num [connesSum]
    · simpa [connesSum, frequency] using Real.sin_sq_le_one x
    · simp only [show 2 ≤ n+1+1 by omega, if_true]
      induction n with
      | zero => exact_mod_cast h2
      | succ n ih =>
        rw [hstep, Nat.cast_succ]
        linarith [Real.sin_sq_le_one (frequency (n+1+1) * x)]
  · obtain ⟨x, hx⟩ := good_arg
    refine ⟨x, ?_⟩
    intro n
    have hstrong (j : ℕ) : (j+2 : ℝ) - (2 + Real.pi^2 * (1/2 - 1/(j+2))) ≤ connesSum (j+2) x := by
      induction j with
      | zero => norm_num; exact hb 2 x
      | succ j ih =>
        have h := hx (j+2) (by omega)
        have ht := Real.sin_sq_add_cos_sq (frequency (j+2) * x)
        have hj : 0 ≤ (j : ℝ) := by positivity
        have hh : Real.pi^2 / ((j : ℝ)+2+1)^2 ≤
            Real.pi^2 * (1/((j : ℝ)+2) - 1/((j : ℝ)+3)) := by
          field_simp
          nlinarith [mul_nonneg (sq_nonneg Real.pi) hj, sq_nonneg Real.pi]
        push_cast at h ⊢
        rw [show j+1+2 = (j+2)+1 by omega, hstep]
        ring_nf at h ht hh ih ⊢
        linarith
    rcases n with _ | _ | n
    · norm_num [connesSum]; nlinarith [sq_nonneg Real.pi]
    · have := hb 1 x
      push_cast
      nlinarith [sq_nonneg Real.pi]
    · have h := hstrong n
      push_cast at h ⊢
      have hp : 0 ≤ Real.pi^2 * (1 / ((n : ℝ)+2)) := by positivity
      linarith
