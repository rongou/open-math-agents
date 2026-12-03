import OMAStatements.S_mo_339557

open OMA.S_mo_339557
open Filter

namespace SeparationProof

private noncomputable def small (h : ℝ) (z : Point) : ℝ :=
  h / (2 * (h + 1 + |z.1| + |z.2|))

private noncomputable def normal (h : ℝ) (z : Point) : Point :=
  (-z.2 + small h z * z.1, z.1 + small h z * z.2)

private noncomputable def coefficient (h : ℝ) (z : Point) : ℝ :=
  small h z / (1 + small h z ^ 2)

private noncomputable def projected (h : ℝ) (z : Point) : Point :=
  (z.1 - coefficient h z * (normal h z).1, z.2 - coefficient h z * (normal h z).2)

private theorem denominator_pos (h : ℝ) (z : Point) (hh : 0 < h) :
    0 < 2 * (h + 1 + |z.1| + |z.2|) := by positivity

private theorem small_pos (h : ℝ) (z : Point) (hh : 0 < h) : 0 < small h z :=
  div_pos hh (denominator_pos h z hh)

private theorem coefficient_pos (h : ℝ) (z : Point) (hh : 0 < h) :
    0 < coefficient h z := by
  unfold coefficient
  exact div_pos (small_pos h z hh) (by positivity)

private theorem small_le_one (h : ℝ) (z : Point) (hh : 0 < h) : small h z ≤ 1 := by
  unfold small
  apply (div_le_iff₀ (denominator_pos h z hh)).2
  linarith [abs_nonneg z.1, abs_nonneg z.2]

private theorem projection_loss (h : ℝ) (z : Point) (hh : 0 < h) :
    z.1 - h / 2 ≤ (projected h z).1 := by
  let e := small h z
  let c := coefficient h z
  have h₀ : 0 ≤ e := (small_pos h z hh).le
  have h₁ : e ≤ 1 := small_le_one h z hh
  have hc : 0 ≤ c := (coefficient_pos h z hh).le
  have hce : c ≤ e := div_le_self h₀ (by linarith [sq_nonneg e])
  have hnormal : (normal h z).1 ≤ |z.1| + |z.2| := by
    change -z.2 + e * z.1 ≤ |z.1| + |z.2|
    have hx := (mul_le_mul_of_nonneg_left (le_abs_self z.1) h₀).trans
      (mul_le_mul_of_nonneg_right h₁ (abs_nonneg z.1))
    linarith [neg_le_abs z.2]
  have hsmall : e * (|z.1| + |z.2|) ≤ h / 2 := by
    dsimp only [e, small]
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ (denominator_pos h z hh)).2
    nlinarith [mul_nonneg hh.le (show 0 ≤ h + 1 by positivity)]
  have hbound : c * (normal h z).1 ≤ h / 2 :=
    (mul_le_mul_of_nonneg_left hnormal hc).trans
      ((mul_le_mul_of_nonneg_right hce (add_nonneg (abs_nonneg _) (abs_nonneg _))).trans hsmall)
  change z.1 - h / 2 ≤ z.1 - c * (normal h z).1
  linarith only [hbound]

private theorem projection_gain (h : ℝ) (x : Point) (hh : 0 < h) :
    x.1 + h / 2 ≤ (projected h (advance h x)).1 := by
  have hbound := projection_loss h (advance h x) hh
  change x.1 + h - h / 2 ≤ _ at hbound
  linarith only [hbound]

private theorem projection_correct (h : ℝ) (z : Point) (hh : 0 < h) (hz : z ≠ (0, 0)) :
    SeparatingProjection (normal h z) z (projected h z) := by
  let n := normal h z
  let p := projected h z
  let e := small h z
  let c := coefficient h z
  have hs : 0 < z.1 ^ 2 + z.2 ^ 2 := by
    by_cases hx : z.1 = 0
    · have hy : z.2 ≠ 0 := fun h => hz (Prod.ext hx h)
      exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hy)
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hx) (sq_nonneg _)
  have hi : dot n z = e * (z.1 ^ 2 + z.2 ^ 2) := by
    change (-z.2 + e * z.1) * z.1 + (z.1 + e * z.2) * z.2 = _
    ring
  have hn : dot n n = (1 + e ^ 2) * (z.1 ^ 2 + z.2 ^ 2) := by
    change (-z.2 + e * z.1) * (-z.2 + e * z.1) +
      (z.1 + e * z.2) * (z.1 + e * z.2) = _
    ring
  have hce : c * (1 + e ^ 2) = e :=
    div_mul_cancel₀ e (by positivity)
  have hboundary : dot n p = 0 := by
    have hid : dot n p = dot n z - c * dot n n := by
      change dot n (z.1 - c * n.1, z.2 - c * n.2) = _
      unfold dot
      ring
    rw [hid, hi, hn, ← mul_assoc, hce, sub_self]
  refine ⟨hi.symm ▸ mul_pos (small_pos h z hh) hs, hboundary, ?_⟩
  intro w hw
  have hgap : sqDistance w z - sqDistance p z =
      sqDistance w p - 2 * c * (dot n w - dot n p) := by
    change sqDistance w z - sqDistance (z.1 - c * n.1, z.2 - c * n.2) z =
      sqDistance w (z.1 - c * n.1, z.2 - c * n.2) -
        2 * c * (dot n w - dot n (z.1 - c * n.1, z.2 - c * n.2))
    unfold sqDistance dot
    ring
  rw [hboundary, sub_zero] at hgap
  have hsq : 0 ≤ sqDistance w p := by unfold sqDistance; positivity
  have hnonpos : 2 * c * dot n w ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity [coefficient_pos h z hh]) hw
  linarith only [hgap, hsq, hnonpos]

private noncomputable def walk (steps : ℕ → ℝ) : ℕ → Point
  | 0 => (0, 0)
  | n + 1 => projected (steps n) (advance (steps n) (walk steps n))

private theorem walk_prefix (steps : ℕ → ℝ) (hs : ∀ t, 0 < steps t) (n : ℕ) :
    (∑ j ∈ Finset.range n, steps j) / 2 ≤ (walk steps n).1 := by
  induction n with
  | zero => simp [walk]
  | succ n ih =>
    have h := projection_gain (steps n) (walk steps n) (hs n)
    rw [Finset.sum_range_succ, walk]
    linarith only [h, ih]

private noncomputable def stepAt (z : Point) : ℝ := 1 / (1 + max z.1 0)

private theorem stepAt_pos (z : Point) : 0 < stepAt z := by
  unfold stepAt
  exact one_div_pos.mpr (by linarith [le_max_right z.1 (0 : ℝ)])

private theorem stepAt_antitone {x z : Point} (h : x.1 ≤ z.1) : stepAt z ≤ stepAt x := by
  apply one_div_le_one_div_of_le (by linarith [le_max_right x.1 (0 : ℝ)])
  exact add_le_add (le_refl 1) (max_le_max h le_rfl)

private noncomputable def memoryWalk : ℕ → Point
  | 0 => (0, 0)
  | n + 1 =>
      let z := advance (stepAt (memoryWalk n)) (memoryWalk n)
      projected (stepAt z) z

private theorem memory_gain (n : ℕ) :
    (memoryWalk n).1 + stepAt (memoryWalk n) / 2 ≤ (memoryWalk (n + 1)).1 := by
  let z := advance (stepAt (memoryWalk n)) (memoryWalk n)
  have hz : (memoryWalk n).1 ≤ z.1 := by
    change (memoryWalk n).1 ≤ (memoryWalk n).1 + stepAt (memoryWalk n)
    linarith [stepAt_pos (memoryWalk n)]
  have hratio := stepAt_antitone hz
  have hloss := projection_loss (stepAt z) z (stepAt_pos z)
  change (memoryWalk n).1 + stepAt (memoryWalk n) - stepAt z / 2 ≤
    (memoryWalk (n + 1)).1 at hloss
  linarith only [hloss, hratio]

private theorem memory_monotone : Monotone (fun n => (memoryWalk n).1) :=
  monotone_nat_of_le_succ (fun n => by linarith only [memory_gain n, stepAt_pos (memoryWalk n)])

private theorem memory_diverges : Tendsto (fun n => (memoryWalk n).1) atTop atTop := by
  apply tendsto_atTop.2
  intro B
  have hen : ∃ n, B ≤ (memoryWalk n).1 := by
    by_contra! h
    let lower := stepAt (B, 0) / 2
    have hc : 0 < lower := by dsimp [lower]; linarith [stepAt_pos (B, 0)]
    have hfloor (n : ℕ) : (n : ℝ) * lower ≤ (memoryWalk n).1 := by
      induction n with
      | zero => simp [memoryWalk]
      | succ n ih =>
        have hb := stepAt_antitone (x := memoryWalk n) (z := (B, 0)) (h n).le
        have hs : 2 * lower ≤ stepAt (memoryWalk n) := by dsimp [lower]; linarith only [hb]
        push_cast
        linarith only [hs, ih, memory_gain n]
    obtain ⟨n, hn⟩ := exists_nat_gt (B / lower)
    have hh := (div_lt_iff₀ hc).mp hn
    linarith only [hh, hfloor n, h n]
  obtain ⟨n, hn⟩ := hen
  exact (eventually_ge_atTop n).mono (fun m hm => hn.trans (memory_monotone hm))

private theorem memory_steps_vanish :
    Tendsto (fun n => stepAt (memoryWalk n)) atTop (nhds 0) := by
  have hden : Tendsto (fun n => 1 + max (memoryWalk n).1 0) atTop atTop :=
    tendsto_atTop.2 (fun B =>
      (tendsto_atTop.1 memory_diverges (B - 1)).mono (fun n hn => by
        linarith only [hn, le_max_left (memoryWalk n).1 (0 : ℝ)]))
  simpa only [stepAt, one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp hden

theorem solution : type_of% @OMA.S_mo_339557.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x y
    unfold objective sqDistance
    nlinarith only [sq_nonneg (x.2 - y.2)]
  · intro x h
    simp [objective, dot]
  · intro steps hs
    refine ⟨walk steps, fun n => normal (steps n) (advance (steps n) (walk steps n)),
      rfl, ?_, ?_, ?_⟩
    · intro n
      have hsum : 0 ≤ ∑ i ∈ Finset.range n, steps i := Finset.sum_nonneg fun i _ => (hs i).le
      apply projection_correct (steps n) _ (hs n)
      intro hzero
      have hz : (walk steps n).1 + steps n = 0 := congrArg Prod.fst hzero
      linarith only [hs n, hsum, walk_prefix steps hs n, hz]
    · intro n
      exact projection_gain (steps n) (walk steps n) (hs n)
    · intro ht
      apply tendsto_atTop.2
      intro B
      filter_upwards [tendsto_atTop.1 ht (2 * B)] with n hn
      linarith only [hn, walk_prefix steps hs n]
  · refine ⟨fun z => normal (stepAt z) z, fun n => stepAt (memoryWalk n), memoryWalk,
      ?_, rfl, fun n => stepAt_pos _, memory_steps_vanish, ?_, memory_diverges⟩
    · intro z hz
      exact (projection_correct (stepAt z) z (stepAt_pos z) hz).1
    · intro n
      let z := advance (stepAt (memoryWalk n)) (memoryWalk n)
      apply projection_correct (stepAt z) z (stepAt_pos z)
      intro hz
      have hh : (memoryWalk n).1 + stepAt (memoryWalk n) = 0 := congrArg Prod.fst hz
      have hnonneg : 0 ≤ (memoryWalk n).1 := memory_monotone (Nat.zero_le n)
      linarith only [hh, hnonneg, stepAt_pos (memoryWalk n)]

end SeparationProof

theorem OMA.solution : type_of% @OMA.S_mo_339557.main := SeparationProof.solution

