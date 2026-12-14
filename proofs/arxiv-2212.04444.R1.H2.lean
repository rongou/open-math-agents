import OMAReductions.R_arxiv_2212_04444_R1

/-!
# First transition for odd planar frame potentials

The limit clause of Ben Av, Chen, Goldberger, Kang, and Okoudjou,
Conjecture 3.3, https://arxiv.org/abs/2212.04444.
For N = 2k + 1 and k ≥ 1 we prove 2 - 8/N ≤ transition k ≤ 2.
-/

open OMA.S_arxiv_2212_04444
open scoped BigOperators Topology

namespace FrameTransition

private noncomputable def momentX {N : ℕ} (X : Configuration N) : ℝ :=
  ∑ i, ((X i 0)^2 - (X i 1)^2)

private noncomputable def momentY {N : ℕ} (X : Configuration N) : ℝ :=
  ∑ i, 2 * X i 0 * X i 1

namespace FrameCore

private def x₂ {N : ℕ} (X : Configuration N) (i : Fin N) : ℝ :=
  (X i 0)^2 - (X i 1)^2

private def y₂ {N : ℕ} (X : Configuration N) (i : Fin N) : ℝ :=
  2 * X i 0 * X i 1

private def dot {N : ℕ} (X : Configuration N) (i j : Fin N) : ℝ :=
  X i 0 * X j 0 + X i 1 * X j 1

private def dot₂ {N : ℕ} (X : Configuration N) (i j : Fin N) : ℝ :=
  x₂ X i * x₂ X j + y₂ X i * y₂ X j

private theorem unit {N : ℕ} {X : Configuration N} (hX : UnitConfiguration X) (i : Fin N) :
    (X i 0)^2 + (X i 1)^2 = 1 := by
  simpa only [Fin.sum_univ_two] using hX i

private theorem unit₂ {N : ℕ} {X : Configuration N} (hX : UnitConfiguration X) (i : Fin N) :
    (x₂ X i)^2 + (y₂ X i)^2 = 1 := by
  calc
    _ = ((X i 0)^2 + (X i 1)^2)^2 := by unfold x₂ y₂; ring
    _ = _ := by rw [unit hX i]; norm_num

private theorem dot_sq_le_one {N : ℕ} {X : Configuration N} (hX : UnitConfiguration X)
    (i j : Fin N) : dot X i j ^ 2 ≤ 1 := by
  let c := X i 0 * X j 1 - X i 1 * X j 0
  calc
    _ ≤ dot X i j ^ 2 + c^2 := le_add_of_nonneg_right (sq_nonneg c)
    _ = ((X i 0)^2 + (X i 1)^2) * ((X j 0)^2 + (X j 1)^2) := by unfold dot c; ring
    _ = _ := by rw [unit hX i, unit hX j, one_mul]

private theorem dot₂_eq {N : ℕ} {X : Configuration N} (hX : UnitConfiguration X)
    (i j : Fin N) : dot₂ X i j = 2 * dot X i j ^ 2 - 1 := by
  calc
    _ = 2 * dot X i j ^ 2 - ((X i 0)^2 + (X i 1)^2) * ((X j 0)^2 + (X j 1)^2) := by
      unfold dot₂ dot x₂ y₂
      ring
    _ = _ := by rw [unit hX i, unit hX j, one_mul]

private noncomputable def momentSq {N : ℕ} (X : Configuration N) : ℝ :=
  momentX X ^ 2 + momentY X ^ 2

private noncomputable def defectSum {N : ℕ} (X : Configuration N) : ℝ :=
  ∑ i, ∑ j, dot X i j ^ 2 * (1 - dot X i j ^ 2)

private theorem defectSum_nonneg {N : ℕ} {X : Configuration N} (hX : UnitConfiguration X) :
    0 ≤ defectSum X := by
  unfold defectSum
  exact Finset.sum_nonneg fun i _ =>
    Finset.sum_nonneg fun j _ =>
      mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (dot_sq_le_one hX i j))

private theorem sum_dot₂ {N : ℕ} (X : Configuration N) (i : Fin N) :
    (∑ j, dot₂ X i j) = x₂ X i * momentX X + y₂ X i * momentY X := by
  change (∑ j, (x₂ X i * x₂ X j + y₂ X i * y₂ X j)) =
    x₂ X i * (∑ j, x₂ X j) + y₂ X i * (∑ j, y₂ X j)
  simp only [Finset.sum_add_distrib, Finset.mul_sum]

private theorem sum_sum_dot₂ {N : ℕ} (X : Configuration N) :
    (∑ i, ∑ j, dot₂ X i j) = momentSq X := by
  simp only [sum_dot₂, Finset.sum_add_distrib, ← Finset.sum_mul, momentSq, pow_two]
  rfl

/-- Every list of an odd number of sign choices has a nonzero signed sum.
Replacing bounded real numbers by their signs bounds the loss in their first moment. -/
private theorem odd_sign_defect (k : ℕ) (d : Fin (2*k+1) → ℝ)
    (hd : ∀ j, (d j)^2 ≤ 1) : 1 - (∑ j, d j)^2 ≤ 2 * ∑ j, (1 - (d j)^2) := by
  classical
  let bit (j : Fin (2*k+1)) : ℤ := if 0 ≤ d j then 1 else 0
  let sign (j : Fin (2*k+1)) : ℤ := 2 * bit j - 1
  let σ (j : Fin (2*k+1)) : ℝ := sign j
  have hcount : (∑ j, sign j) = 2 * (∑ j, bit j) - ((2*k+1 : ℕ) : ℤ) := by
    simp [sign, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hsign : 1 ≤ |∑ j, σ j| := by
    have hne : (∑ j, sign j) ≠ 0 := by
      intro hz
      push_cast at hcount
      omega
    have h : (1 : ℤ) ≤ |∑ j, sign j| := by
      rcases lt_or_gt_of_ne hne with hn | hp
      · rw [abs_of_neg hn]; omega
      · rw [abs_of_pos hp]; omega
    change (1 : ℝ) ≤ |∑ j, (sign j : ℝ)|
    exact_mod_cast h
  have herror (j : Fin (2*k+1)) : |σ j - d j| ≤ 1 - (d j)^2 := by
    have ha : |d j| ≤ 1 := by nlinarith [hd j, sq_abs (d j), abs_nonneg (d j)]
    have hs : (d j)^2 ≤ |d j| := by
      nlinarith [sq_abs (d j), mul_nonneg (abs_nonneg (d j)) (sub_nonneg.mpr ha)]
    by_cases h : 0 ≤ d j
    · have h' : d j ≤ 1 := abs_le.mp ha |>.2
      have hσ : σ j = 1 := by norm_num [σ, sign, bit, h]
      rw [hσ, abs_of_nonneg (sub_nonneg.mpr h')]
      rw [abs_of_nonneg h] at hs
      linarith
    · have h' : -1 ≤ d j := abs_le.mp ha |>.1
      have hσ : σ j = -1 := by simp [σ, sign, bit, h]
      rw [hσ, abs_of_nonpos (by linarith : -1 - d j ≤ 0)]
      rw [abs_of_neg (lt_of_not_ge h)] at hs
      linarith
  have herr := (Finset.abs_sum_le_sum_abs (fun j => σ j - d j) Finset.univ).trans
    (Finset.sum_le_sum fun j _ => herror j)
  rw [Finset.sum_sub_distrib] at herr
  have htri : |∑ j, σ j| ≤ |(∑ j, σ j) - ∑ j, d j| + |∑ j, d j| := by
    calc
      _ = |((∑ j, σ j) - (∑ j, d j)) + ∑ j, d j| := by rw [sub_add_cancel]
      _ ≤ _ := abs_add_le _ _
  have habs : 1 - |∑ j, d j| ≤ ∑ j, (1 - (d j)^2) := by linarith
  nlinarith only [habs, sq_abs (∑ j, d j), sq_nonneg (|∑ j, d j| - 1)]

private theorem defect_estimate (k : ℕ) {X : Configuration (2*k+1)} (hX : UnitConfiguration X) :
    ((2*k+1 : ℕ) : ℝ) * (1 - momentSq X) ≤ 8 * defectSum X := by
  have hrow (i : Fin (2*k+1)) :
      1 - momentSq X ≤ 8 * ∑ j, dot X i j ^ 2 * (1 - dot X i j ^ 2) := by
    have hs (j : Fin (2*k+1)) : (dot₂ X i j)^2 ≤ 1 := by
      rw [dot₂_eq hX]
      nlinarith only [dot_sq_le_one hX i j, sq_nonneg (dot X i j),
        mul_nonneg (sq_nonneg (dot X i j)) (sub_nonneg.mpr (dot_sq_le_one hX i j))]
    have hproj : (∑ j, dot₂ X i j)^2 ≤ momentSq X := by
      rw [sum_dot₂]
      let c := x₂ X i * momentY X - y₂ X i * momentX X
      calc
        _ ≤ (x₂ X i * momentX X + y₂ X i * momentY X)^2 + c^2 :=
          le_add_of_nonneg_right (sq_nonneg c)
        _ = ((x₂ X i)^2 + (y₂ X i)^2) * momentSq X := by unfold c momentSq; ring
        _ = _ := by rw [unit₂ hX i, one_mul]
    have hpoly (j : Fin (2*k+1)) :
        1 - (dot₂ X i j)^2 = 4 * (dot X i j ^ 2 * (1 - dot X i j ^ 2)) := by
      rw [dot₂_eq hX]
      ring
    have h := odd_sign_defect k (dot₂ X i) hs
    simp_rw [hpoly, ← Finset.mul_sum] at h
    linarith
  have h := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin (2*k+1)))) fun i _ => hrow i
  simpa only [defectSum, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] using h

private noncomputable def total (p : ℝ) {N : ℕ} (X : Configuration N) : ℝ :=
  ∑ i, ∑ j, Real.rpow |dot X i j| p

private theorem potential_add_card (p : ℝ) {N : ℕ} {X : Configuration N}
    (hX : UnitConfiguration X) : framePotential p X + (N : ℝ) = total p X := by
  have hc : (∑ _ : Fin N, (1 : ℝ)) = N := by simp
  unfold framePotential total
  simp only [Fin.sum_univ_two]
  change (∑ i, ∑ j ∈ Finset.univ.erase i, Real.rpow |dot X i j| p) + (N : ℝ) =
    ∑ i, ∑ j, Real.rpow |dot X i j| p
  rw [← hc, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  have hdiag : Real.rpow |dot X i i| p = 1 := by
    have h : dot X i i = 1 := by
      unfold dot
      rw [← pow_two, ← pow_two, unit hX i]
    rw [h, abs_one]
    exact Real.one_rpow _
  rw [← hdiag]
  exact Finset.sum_erase_add _ _ hi

private theorem dot_rpow_two {N : ℕ} (X : Configuration N) (i j : Fin N) :
    Real.rpow |dot X i j| 2 = dot X i j ^ 2 := by
  calc
    _ = |dot X i j| ^ (2 : ℕ) := Real.rpow_natCast _ _
    _ = _ := sq_abs _

private theorem total_two {N : ℕ} {X : Configuration N} (hX : UnitConfiguration X) :
    total 2 X = ((N : ℝ)^2 + momentSq X) / 2 := by
  have hpow (i j : Fin N) : Real.rpow |dot X i j| 2 = (1 + dot₂ X i j) / 2 := by
    rw [dot_rpow_two, dot₂_eq hX]
    ring
  have hterm (i : Fin N) :
      (∑ j, Real.rpow |dot X i j| 2) = ((N : ℝ) + ∑ j, dot₂ X i j) / 2 := by
    simp only [hpow, ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  simp only [total, hterm, ← Finset.sum_div, Finset.sum_add_distrib, sum_sum_dot₂]
  simp [nsmul_eq_mul, pow_two]

private theorem power_gain (t p : ℝ) (ht : 0 ≤ t) (htsq : t^2 ≤ 1) (hp : 0 < p)
    (hp' : p ≤ 2) : t^2 + ((2-p)/2) * (t^2 * (1-t^2)) ≤ Real.rpow t p := by
  by_cases hz : t = 0
  · simp [hz, Real.zero_rpow hp.ne']
  have ha : 0 < t^2 := (sq_pos_of_pos (lt_of_le_of_ne ht (Ne.symm hz)))
  let δ : ℝ := (2-p)/2
  have hδ₀ : 0 ≤ δ := by dsimp [δ]; linarith
  have hδ₁ : δ ≤ 1 := by dsimp [δ]; linarith
  have hb : (t^2 : ℝ) ^ δ ≤ 1 - δ * (1-t^2) := by
    have h := rpow_one_add_le_one_add_mul_self (s := t^2 - 1)
      (by linarith only [sq_nonneg t]) hδ₀ hδ₁
    rw [show 1 + (t^2 - 1) = t^2 by ring] at h
    convert h using 1 <;> ring
  have haq : t^2 ≤ (t^2 : ℝ) ^ (p/2) := by
    calc
      _ = (t^2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge ha htsq (by linarith)
  have hfactor : (t^2 : ℝ) ^ (p/2) * (t^2 : ℝ) ^ δ = t^2 := by
    rw [← Real.rpow_add ha, show p/2 + δ = 1 by unfold δ; ring, Real.rpow_one]
  have hg := mul_le_mul haq (show δ * (1-t^2) ≤ 1 - (t^2 : ℝ)^δ by linarith)
    (mul_nonneg hδ₀ (sub_nonneg.mpr htsq)) (Real.rpow_nonneg ha.le _)
  have hr : (t^2 : ℝ) ^ (p/2) * (1 - (t^2 : ℝ) ^ δ) =
      (t^2 : ℝ) ^ (p/2) - t^2 := by rw [mul_sub, mul_one, hfactor]
  rw [hr] at hg
  have hpow : (t^2 : ℝ) ^ (p/2) = Real.rpow t p := by
    rw [← Real.rpow_natCast_mul ht 2]
    congr 1 <;> push_cast <;> ring
  rw [hpow] at hg
  dsimp [δ] at hg
  calc
    _ = t^2 + t^2 * ((2-p)/2 * (1-t^2)) := by ring
    _ ≤ t^2 + (Real.rpow t p - t^2) := add_le_add_right hg _
    _ = _ := by ring

private theorem total_gain (p : ℝ) {N : ℕ} {X : Configuration N}
    (hX : UnitConfiguration X) (hp : 0 < p) (hp' : p ≤ 2) :
    total 2 X + ((2-p)/2) * defectSum X ≤ total p X := by
  have h (i j : Fin N) :
      Real.rpow |dot X i j| 2 + ((2-p)/2) * (dot X i j ^ 2 * (1 - dot X i j ^ 2))
        ≤ Real.rpow |dot X i j| p := by
    have hterm := power_gain |dot X i j| p (abs_nonneg _) (by rw [sq_abs]; exact dot_sq_le_one hX i j) hp hp'
    rw [sq_abs] at hterm
    simpa only [dot_rpow_two] using hterm
  have hsum : (∑ i, ∑ j, (Real.rpow |dot X i j| 2 +
      ((2-p)/2) * (dot X i j ^ 2 * (1 - dot X i j ^ 2)))) ≤ total p X := by
    unfold total
    exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h i j
  simpa only [total, defectSum, Finset.sum_add_distrib, ← Finset.mul_sum] using hsum

end FrameCore
private theorem axis_pointX (k : ℕ) (i : Fin (2*k+1)) :
    (repeatedAxes k i 0)^2 - (repeatedAxes k i 1)^2 =
      (if i.val ≤ k then (1:ℝ) else -1) := by
  by_cases h : i.val ≤ k <;> simp [repeatedAxes,h]

private theorem axis_pointY (k : ℕ) (i : Fin (2*k+1)) :
    2 * repeatedAxes k i 0 * repeatedAxes k i 1 = 0 := by
  by_cases h : i.val ≤ k <;> simp [repeatedAxes,h]

private theorem axis_unit (k : ℕ) : UnitConfiguration (repeatedAxes k) := by
  intro i
  by_cases h : i.val ≤ k <;> simp [repeatedAxes, h]

private theorem axis_momentX (k : ℕ) : momentX (repeatedAxes k) = 1 := by
  unfold momentX
  simp_rw [axis_pointX]
  rw [Fin.sum_univ_eq_sum_range (fun n => if n ≤ k then (1:ℝ) else -1)]
  rw [show 2*k+1=(k+1)+k by omega, Finset.sum_range_add]
  have hl (i : ℕ) (hi : i ∈ Finset.range (k+1)) :
      (if i ≤ k then (1:ℝ) else -1) = 1 :=
    if_pos (by have := Finset.mem_range.mp hi; omega)
  have hr (i : ℕ) : ¬ k+1+i ≤ k := by omega
  rw [Finset.sum_congr rfl hl]
  simp [hr, nsmul_eq_mul]

private theorem axis_momentY (k : ℕ) : momentY (repeatedAxes k) = 0 := by
  simp [momentY,axis_pointY]

private theorem axis_power (k : ℕ) {p : ℝ} (hp : 0 < p) :
    framePotential p (repeatedAxes k) = framePotential 2 (repeatedAxes k) := by
  unfold framePotential
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  by_cases hi : i.val ≤ k <;> by_cases hj : j.val ≤ k <;>
    simp [repeatedAxes, hi, hj, Real.zero_rpow hp.ne']

private theorem tight_exists (k : ℕ) (hk : 1 ≤ k) :
    ∃ X : Configuration (2*k+1), UnitConfiguration X ∧ momentX X = 0 ∧ momentY X = 0 := by
  let a : Fin (2*k+1) := ⟨0,by omega⟩
  let b : Fin (2*k+1) := ⟨1,by omega⟩
  have hab : a ≠ b := by intro h; have := congrArg Fin.val h; dsimp [a,b] at this; omega
  have ha : a.val ≤ k := by simp [a]
  have hb : b.val ≤ k := by simpa [b] using hk
  let X : Configuration (2*k+1) := fun i c =>
    if i = a then (if c = 0 then Real.sqrt 3 / 2 else 1/2)
    else if i = b then (if c = 0 then Real.sqrt 3 / 2 else -(1/2))
    else repeatedAxes k i c
  have sq : (Real.sqrt 3)^2 = 3 := Real.sq_sqrt (by norm_num)
  have hx (i : Fin (2*k+1)) : (X i 0)^2-(X i 1)^2 =
      ((repeatedAxes k i 0)^2-(repeatedAxes k i 1)^2) -
      (if i=a then (1/2:ℝ) else 0) - (if i=b then (1/2:ℝ) else 0) := by
    by_cases h : i=a
    · subst i; simp [X,hab,axis_pointX,ha] <;> nlinarith only [sq]
    by_cases h' : i=b
    · subst i; simp [X,hab.symm,axis_pointX,hb] <;> nlinarith only [sq]
    · simp [X,h,h']
  have hy (i : Fin (2*k+1)) : 2*X i 0*X i 1 =
      (if i=a then Real.sqrt 3/2 else 0) - (if i=b then Real.sqrt 3/2 else 0) := by
    by_cases h : i=a
    · subst i; simp [X,hab] <;> ring
    by_cases h' : i=b
    · subst i; simp [X,hab.symm] <;> ring
    · simp [X,h,h',axis_pointY]
  refine ⟨X, ?_, ?_, ?_⟩
  · intro i
    by_cases h : i = a
    · subst i; simp [X,Fin.sum_univ_two] <;> nlinarith only [sq]
    by_cases h' : i = b
    · subst i; simp [X,hab.symm,Fin.sum_univ_two] <;> nlinarith only [sq]
    · simpa only [X, if_neg h, if_neg h'] using axis_unit k i
  · unfold momentX
    simp_rw [hx]
    simp only [Finset.sum_sub_distrib]
    have haxis := axis_momentX k
    simp only [momentX, Finset.sum_sub_distrib] at haxis
    rw [haxis]
    simp <;> ring
  · unfold momentY
    simp_rw [hy]
    simp [Finset.sum_sub_distrib]
/-- The first transition lies in a uniform interval of width O(1/k). -/
private theorem transition_bounds (k : ℕ) (hk : 1 ≤ k) :
    2 - 8 / (((2*k+1 : ℕ) : ℝ)) ≤ transition k ∧ transition k ≤ 2 := by
  let S : Set ℝ := {p₀ | ∀ p : ℝ, 0 < p → p < p₀ →
    ∀ X : Configuration (2*k+1), UnitConfiguration X →
      framePotential p (repeatedAxes k) ≤ framePotential p X}
  change _ ≤ sSup S ∧ sSup S ≤ _
  let N : ℝ := ((2*k+1 : ℕ) : ℝ)
  have hN : 0 < N := by unfold N; positivity
  have axis₂ : framePotential 2 (repeatedAxes k) + N = (N^2+1) / 2 := by
    rw [FrameCore.potential_add_card 2 (axis_unit k), FrameCore.total_two (axis_unit k)]
    simp [FrameCore.momentSq, axis_momentX, axis_momentY, N]
  have hupper : ∀ b ∈ S, b ≤ 2 := by
    intro b hb
    by_contra! h
    obtain ⟨X, hX, hx, hy⟩ := tight_exists k hk
    have hX₂ : framePotential 2 X + N = N^2/2 := by
      rw [FrameCore.potential_add_card 2 hX, FrameCore.total_two hX]
      simp [FrameCore.momentSq, hx, hy, N]
    have hle := hb 2 (by norm_num) h X hX
    linarith only [axis₂, hX₂, hle]
  have hmem : 2 - 8/N ∈ S := by
    intro p hp hlim X hX
    have hp₂ : p ≤ 2 := by linarith [div_nonneg (show (0:ℝ) ≤ 8 by norm_num) hN.le]
    have hδ : 4/N ≤ (2-p)/2 := by
      linarith only [hlim, show 8/N = 2*(4/N) by ring]
    have hd := FrameCore.defectSum_nonneg hX
    have hpairs : N * (1 - FrameCore.momentSq X) ≤ 8 * FrameCore.defectSum X :=
      FrameCore.defect_estimate k hX
    have hg : (1 - FrameCore.momentSq X) / 2 ≤ ((2-p)/2) * FrameCore.defectSum X := by
      calc
        _ ≤ (4 * FrameCore.defectSum X) / N := by
          apply (le_div_iff₀ hN).2
          nlinarith only [hpairs]
        _ = (4/N) * FrameCore.defectSum X := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hδ hd
    have hX₂ : FrameCore.total 2 X = (N^2 + FrameCore.momentSq X)/2 :=
      FrameCore.total_two hX
    have hXₚ : framePotential p X + N = FrameCore.total p X :=
      FrameCore.potential_add_card p hX
    rw [axis_power k hp]
    linarith only [hg, FrameCore.total_gain p hX hp hp₂, hX₂, hXₚ, axis₂]
  exact ⟨le_csSup ⟨2, hupper⟩ hmem, csSup_le ⟨2 - 8/N, hmem⟩ hupper⟩

end FrameTransition

theorem OMA.solution : OMA.R_arxiv_2212_04444_R1.H2 := by
  change Filter.Tendsto OMA.S_arxiv_2212_04444.transition Filter.atTop (𝓝 (2 : ℝ))
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨m, hm⟩ := exists_nat_gt (8 / ε)
  apply Filter.eventually_atTop.mpr
  refine ⟨max m 1, ?_⟩
  intro k hk
  have hmk : m ≤ k := le_trans (le_max_left _ _) hk
  have hk₁ : 1 ≤ k := le_trans (le_max_right _ _) hk
  have hN : 0 < (((2*k+1 : ℕ) : ℝ)) := by positivity
  have hn : (8 : ℝ) / ε < (((2*k+1 : ℕ) : ℝ)) := by
    have hcast : (m : ℝ) ≤ (((2*k+1 : ℕ) : ℝ)) := by exact_mod_cast (show m ≤ 2*k+1 by omega)
    exact lt_of_lt_of_le hm hcast
  have hr : (8 : ℝ) / (((2*k+1 : ℕ) : ℝ)) < ε := by
    apply (div_lt_iff₀ hN).2
    have h := (div_lt_iff₀ hε).1 hn
    nlinarith only [h]
  obtain ⟨hl, hu⟩ := FrameTransition.transition_bounds k hk₁
  rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hu)]
  linarith only [hl, hr]
