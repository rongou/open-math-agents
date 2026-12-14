import OMAReductions.R_erdos_132_R1_H1_R1_H3_R1
import Mathlib

namespace OMAP_dc46e94548

-- Step erdos-132.R1.H1.R1.H3: hypothesis H3 of reduction erdos-132.R1.H1.R1 (the convex polygons
-- with the least possible number of distances, and the points that can sit next to them). The two
-- clauses of H3 are proved here in one file, without a further reduction:
-- * first clause (an odd number of points, at least 9): E59.clauseA of PART 10, from the odd
--   rigidity theorem E51.R_odd_regular of PART 1 (the equality case of Altman's theorem, E. Altman,
--   Amer. Math. Monthly 70 (1963));
-- * second clause (an even number of points, at least 8): E59.clauseB of PART 10, from the even
--   rigidity theorem E133.rEven of PART 9 (P. Fishburn, Comput. Geom. 5 (1995), Theorem 2), which
--   uses PART 1 to PART 8.
-- Two definitions of PART 2, DoubleDiameterChordal and REvenChordal (the even case stated without
-- angles), are proved in no part of this file; the last theorem does not use them.
--
-- The file was put together in experiment E-155 of the Erdős Problem 132 workstream from two files
-- of the workstream. A definition or a lemma that the two files had in common, or that one of them
-- had twice, is in this file once. The file has ten parts. Their headings are at lines 116, 1857,
-- 2595, 3388, 4386, 4590, 5443, 6543, 7375 and 7556 (PART 1 has the heading of its source, E-51).
-- * PART 1 to PART 9 (lines 115 to 7553) are lines 68 to 7604 of the file
--   erdos-132.R1.H1.R1.H3.R1.H3.lean, version 2, of the archive
--   lean/E-133/v2/desk/erdos-132.R1.H1.R1.H3.R1.H3.zip (sha256 of the file:
--   430d1899594910ff25560f047b2ca68b6bcd56d2d19787487c65030d61822572), which has ten parts. Its
--   PART 8 (namespace E87, experiment E-87: Pt, cross2, pt_ext and ec_dist_sq of PART 1 and
--   geo_two_dist_side of PART 7 once more) is left out, and so are the lemmas geo_dist_sq,
--   geo_cross_cyc and geo_pt_ext of PART 7 (they are ec_dist_sq, cross2_cyc and pt_ext of PART 1),
--   the lemma two_dist_side of its PART 9 (it is geo_two_dist_side of PART 7) and the lemma
--   lt_of_rk_lt of its PART 10 (it is the lemma of that name of PART 6 with one more hypothesis).
--   The proofs that used them name the lemmas that stay, and the comments that spoke of them are
--   changed. Its PART 9 and PART 10 are PART 8 and PART 9 here. Where a comment of these parts said
--   that a statement is open, is missing or is not proved, it spoke of the file that the part was
--   written for. In this file such a comment names the part that proves the statement, or says that
--   no part does, and the case that those files called open is called the second case, or the
--   second half of the even case (58 comment lines are changed in this way). Nothing else is
--   changed. That text is put together from these files of the workstream:
--   - PART 1 (namespace E51; experiment E-51) is lean/E-51/OddRigidity.lean, with
--     lean/E-82/EquichordalCircle.lean (experiment E-82) as its section 7.
--   - PART 2 (namespace E71; experiment E-71) is the rest of lean/E-71/EvenRigidityE1.lean.
--   - PART 3, PART 5 and PART 6 (namespace E101; experiment E-101) are, with PART 1, PART 2 and
--     PART 4, the file NoTriple.lean of the archive lean/E-101/NoTriple.zip; PART 3 and PART 5 are
--     also in lean/E-101/EvenIIFromM.lean.
--   - PART 4 (the arc circle lemma, namespace E51; experiment E-88) is taken from
--     lean/E-88/ArcWindow.lean.
--   - PART 7 (namespace E51, names that begin with geo; experiment E-134) is
--     lean/E-134/GeometricLemmas.lean, version 2, without its head and its first part; its lemmas
--     geo_pentagon_dots and geo_pentagon_far are texts of lean/E-87/GeomTools.lean (experiment
--     E-87).
--   - PART 8 (namespace E133; experiment E-133) is part C of lean/E-133/FarVertices.lean, and PART
--     9 (namespace E133; experiment E-133) was written for the file StatementM.lean, version 2, of
--     the archive lean/E-133/v2/StatementM.zip.
-- * PART 10 (namespace E59; experiment E-59; lines 7555 to 8611) is lines 19 to 1147 of the file
--   lean/E-59/desk/with-reuse-note/erdos-132.R1.H1.R1.H3.R1.lean (sha256
--   a623ef39a392d9067c36b821fc56e43a3fedebd356a2c752400bd77a3e2bb58b). That file was written as a
--   reduction of this step with three hypotheses H1, H2, H3. Here the three are theorems: H1 is
--   E51.R_odd_regular of PART 1 for at least 9 points, H2 is E71.evenI of PART 2 and H3 is
--   E133.evenII of PART 9. So the definitions H1, H2, H3 are left out, clauseA names
--   E51.R_odd_regular and clauseB names E133.rEven of PART 9 where they had a hypothesis, the lemma
--   rEven_of_parts is left out (its conclusion is E133.rEven), and the lemmas pt_ext and
--   dist_sq_coord are left out (they are pt_ext and ec_dist_sq of PART 1). The description is
--   changed where it spoke of the hypotheses, and the heading of PART 10 was written in experiment
--   E-155. Nothing else is changed.
-- * The last theorem (experiment E-155) is the theorem main of that file with its three hypotheses
--   filled in.
--
-- Text that goes back to files of this repository, as they are on its main branch (commit
-- 8dd61ff2f9db594fab2f88716f637824ea06d46d). A program compared this file with every Lean file of
-- that commit and looked for runs of 5 or more lines and for texts of 300 or more characters that
-- are the same. It found one place:
-- * Lines 8522 to 8530, the statement of E59.clauseB (PART 10), are lines 65 to 73 of
--   reductions/erdos-132.R1.H1.R1.lean: the second clause of the definition H3, which is the step
--   that is proved here, word for word. What differs: the brackets around the clause are not there,
--   the lines begin two blanks further to the right, and := by follows.
-- Shorter text that this file has in common with the erdos-132 files of that commit (found by
-- programs that compare lines, names of declarations and statements):
-- * Lines 8498 to 8502, the statement of E59.clauseA (PART 10), are lines 60 to 64 of
--   reductions/erdos-132.R1.H1.R1.lean: the first clause of the definition H3, word for word,
--   without the bracket before it and the sign ∧ after it.
-- * Lines 7616 and 7617, the two lines that begin with open in the namespace E59 (PART 10), are
--   lines 39 and 40 of that file; with them the two statements are read as that file reads them.
-- * The hypothesis of strictly convex position is written as in reductions/erdos-132.R1.H1.R1.lean
--   and, where it has the name hconv (PART 1, PART 2), as in proofs/erdos-132.R1.H1.R1.H1.lean.
-- * In section 1 of PART 1 the definitions Pt (line 141) and cross2 (line 145) and the lemmas
--   pt_ext (lines 149 to 153) and cross2_rev (lines 159 to 161) are Pt, cross2, pt_ext and
--   cross2_swap_neg of proofs/erdos-132.R1.H1.R1.H1.lean (its lines 7, 24 to 25, 18 to 22 and 41 to
--   44). What differs: the word private is not there, theorem stands for lemma, cross2_rev has
--   another name, and cross2 and the statement of cross2_rev are each on one line. cross2_cyc
--   (lines 155 to 157) is cross2_cyclic of that file (its lines 36 to 39) with its two sides
--   exchanged. The statement of pt_ext is also that of eq_of_coord_eq of
--   proofs/erdos-132.R1.H1.R2.H1.lean.
-- * strict_triangle (lines 171 to 180; section 1 of PART 1) has the statement of
--   strict_triangle_of_cross2_ne_zero of that file with the three points as implicit arguments, and
--   ec_dist_sq (lines 1407 to 1408; section 7 of PART 1) has the statement of dist_sq_eq of that
--   file and of proofs/erdos-132.R1.H1.R2.H1.lean; the proofs are different. dist_seg_left (lines
--   185 to 187; section 1 of PART 1) states the fact of dist_homothety_center of that file in
--   another form, with another proof.
-- * exists_ccw_enum (lines 1279 to 1291; section 4 of PART 1) has the name of a lemma of that file;
--   its statement and its proof are different.
-- * In PART 2 the definitions REvenChordal, REven, DoubleDiameterChordal, DoubleDiameterRegular and
--   the theorem evenI, in PART 5 the theorems evenII_bridge and evenII_of_M, and in PART 9 the
--   theorems evenII_of_runLemma and evenII begin with the premises of the second clause of the
--   definition H3 of reductions/erdos-132.R1.H1.R1.lean.
-- * Six lines of proofs also occur in files of this repository: the tactic line simp only [cross2,
--   PiLp.sub_apply] (PART 1, PART 7), a line of four (by omega) (PART 1, PART 6), the line rw
--   [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] (PART 1), two lines that end a
--   statement of PART 1, and the line unfold OMA.S_erdos_132.pairMultiplicity (PART 10, in
--   one_le_pairMultiplicity and in mult_le_of_two).
-- * In PART 10, one_le_pairMultiplicity (lines 8292 to 8304) states the same fact as mult_pos of
--   proofs/erdos-132.R1.H2.R1.H2.R1.H1.lean and proves it by the same steps.
-- * In PART 10, two_circle_card (lines 8318 to 8329) has the statement of circle_inter_le_two of
--   proofs/erdos-132.R1.H2.R1.H2.R2.H1.lean, with other names and another proof.
-- * Apart from these lines, PART 3, PART 4, PART 6 and PART 8 have no line of 30 characters or
--   more, no declaration name and no similar statement in common with an erdos-132 file of this
--   repository.

/-!
# E-51: the odd case of the equality theorem for convex polygons

Erdős Problem 132 workstream, experiment E-51. Proof file for `Statements.lean` (same folder).
The definitions `Pt`, `cross2`, `CcwPolygon`, `Equichordal`, `IsCcwEnum`, `IsRegularArc` and every
statement that this file shares with `Statements.lean` are the same text as there.

Written proof that is followed: `library/05-convex-position/altman-proof.md` (Fact Q, Lemma 1')
and `library/05-convex-position/equality-cases.md` (Lemma W, Theorem O), with the corrections of
the review E-32.

Main results: `CcwPolygon.odd_equichordal` (section 3), `exists_ccw_enum` (section 4), `R_odd`
(section 5), `equichordal_circle` (section 7), `equichordal_isRegular` and `R_odd_regular`
(section 8).

Sections 1 to 6 and 8 were written in experiment E-51. Section 7, the circle lemma
`equichordal_circle` with its helper lemmas `ec_*`, was written in the helper experiment E-82:
it is the text of `lean/E-82/EquichordalCircle.lean` (sha256 `ef8466da9abc4337...`) from its
heading `1. Tools` to its end, with only the three headings renumbered.
-/

namespace E51

open scoped Classical

/-- A point of the plane, as in the statement of Erdős Problem 132 on the desk. -/
abbrev Pt := EuclideanSpace ℝ (Fin 2)

/-- The cross product of two plane vectors. `cross2 (b - a) (c - a)` is twice the signed area of
the triangle `a b c`; it is positive when `a, b, c` are in counterclockwise order. -/
def cross2 (u v : Pt) : ℝ := u 0 * v 1 - u 1 * v 0

/-! ## 1. Points -/

theorem pt_ext {p q : Pt} (h0 : p 0 = q 0) (h1 : p 1 = q 1) : p = q := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

theorem cross2_cyc (a b c : Pt) : cross2 (c - b) (a - b) = cross2 (b - a) (c - a) := by
  simp only [cross2, PiLp.sub_apply]
  ring

theorem cross2_rev (a b c : Pt) : cross2 (b - c) (a - c) = -cross2 (b - a) (c - a) := by
  simp only [cross2, PiLp.sub_apply]
  ring

theorem cross2_self (u : Pt) : cross2 u u = 0 := by
  simp only [cross2]
  ring

theorem cross2_zero_left (u : Pt) : cross2 0 u = 0 := by
  simp [cross2]

/-- Strict triangle inequality for three points that are not collinear. -/
theorem strict_triangle {a b c : Pt} (h : cross2 (b - a) (c - a) ≠ 0) :
    dist a c < dist a b + dist b c := by
  refine lt_of_le_of_ne (dist_triangle a b c) ?_
  intro heq
  apply h
  have hw : Wbtw ℝ a b c := dist_add_dist_eq_iff.mp heq.symm
  obtain ⟨t, -, rfl⟩ := hw
  simp only [cross2, AffineMap.lineMap_apply_module, PiLp.sub_apply, PiLp.add_apply,
    PiLp.smul_apply, smul_eq_mul]
  ring

theorem dist_add_smul (a u : Pt) {t : ℝ} (ht : 0 ≤ t) : dist a (a + t • u) = t * ‖u‖ := by
  rw [dist_eq_norm, sub_add_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht]

theorem dist_seg_left (a c : Pt) {t : ℝ} (ht : 0 ≤ t) :
    dist a (a + t • (c - a)) = t * dist a c := by
  rw [dist_add_smul a _ ht, dist_comm a c, dist_eq_norm]

theorem dist_seg_right (a c : Pt) {t : ℝ} (ht : t ≤ 1) :
    dist (a + t • (c - a)) c = (1 - t) * dist a c := by
  have h : a + t • (c - a) - c = (1 - t) • (a - c) := by module
  rw [dist_eq_norm, h, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith), dist_eq_norm]

/-- Fact Q (quadrilateral inequality), first pair of opposite sides. If `a, b, c, d` are the
vertices of a strictly convex quadrilateral in counterclockwise order, the two opposite sides
`ab`, `cd` together are shorter than the two diagonals together. -/
theorem factQ {a b c d : Pt}
    (habc : 0 < cross2 (b - a) (c - a)) (hacd : 0 < cross2 (c - a) (d - a))
    (habd : 0 < cross2 (b - a) (d - a)) (hbcd : 0 < cross2 (c - b) (d - b)) :
    dist a b + dist c d < dist a c + dist b d := by
  obtain ⟨X, hX⟩ : ∃ X, X = cross2 (b - a) (d - a) := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = cross2 (b - a) (c - a) := ⟨_, rfl⟩
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = cross2 (c - a) (d - a) := ⟨_, rfl⟩
  have hW : cross2 (c - b) (d - b) = Y + Z - X := by
    rw [hX, hY, hZ]
    simp only [cross2, PiLp.sub_apply]
    ring
  rw [← hX] at habd
  rw [← hY] at habc
  rw [← hZ] at hacd
  rw [hW] at hbcd
  have hD : 0 < Y + Z := by linarith
  have hD' : Y + Z ≠ 0 := ne_of_gt hD
  have hl0 : 0 < X / (Y + Z) := div_pos habd hD
  have hl1 : X / (Y + Z) < 1 := by
    rw [div_lt_one hD]
    linarith
  have hk0 : 0 < Y / (Y + Z) := div_pos habc hD
  have hk1 : Y / (Y + Z) < 1 := by
    rw [div_lt_one hD]
    linarith
  -- the point where the diagonals cross
  obtain ⟨p, hp⟩ : ∃ p : Pt, p = a + (X / (Y + Z)) • (c - a) := ⟨_, rfl⟩
  have hp2 : p = b + (Y / (Y + Z)) • (d - b) := by
    have k0 : (Y + Z) * (a 0 - b 0) + X * (c 0 - a 0) - Y * (d 0 - b 0) = 0 := by
      rw [hX, hY, hZ]
      simp only [cross2, PiLp.sub_apply]
      ring
    have k1 : (Y + Z) * (a 1 - b 1) + X * (c 1 - a 1) - Y * (d 1 - b 1) = 0 := by
      rw [hX, hY, hZ]
      simp only [cross2, PiLp.sub_apply]
      ring
    rw [hp]
    apply pt_ext
    · simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
      field_simp
      linear_combination k0
    · simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
      field_simp
      linear_combination k1
  have h1 : dist a b < dist a p + dist p b := by
    apply strict_triangle
    rw [hp]
    have h : cross2 (a + (X / (Y + Z)) • (c - a) - a) (b - a) = -(X / (Y + Z) * Y) := by
      rw [hY]
      simp only [cross2, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
      ring
    rw [h]
    have h' : 0 < X / (Y + Z) * Y := mul_pos hl0 habc
    exact ne_of_lt (by linarith)
  have h2 : dist c d ≤ dist c p + dist p d := dist_triangle c p d
  have e1 : dist a p = X / (Y + Z) * dist a c := by
    rw [hp]
    exact dist_seg_left a c hl0.le
  have e2 : dist p c = (1 - X / (Y + Z)) * dist a c := by
    rw [hp]
    exact dist_seg_right a c hl1.le
  have e3 : dist b p = Y / (Y + Z) * dist b d := by
    rw [hp2]
    exact dist_seg_left b d hk0.le
  have e4 : dist p d = (1 - Y / (Y + Z)) * dist b d := by
    rw [hp2]
    exact dist_seg_right b d hk1.le
  rw [dist_comm p b, e3, e1] at h1
  rw [dist_comm c p, e2, e4] at h2
  linarith

/-- Fact Q, second pair of opposite sides (`bc` and `da`). -/
theorem factQ' {a b c d : Pt}
    (habc : 0 < cross2 (b - a) (c - a)) (hacd : 0 < cross2 (c - a) (d - a))
    (habd : 0 < cross2 (b - a) (d - a)) (hbcd : 0 < cross2 (c - b) (d - b)) :
    dist b c + dist a d < dist a c + dist b d := by
  have h := factQ (a := b) (b := c) (c := d) (d := a) hbcd
    (by rw [cross2_cyc]; exact habd) (by rw [cross2_cyc]; exact habc)
    (by rw [cross2_cyc]; exact hacd)
  rw [dist_comm d a, dist_comm c a] at h
  linarith

/-- The metric core of the five-point lemma. `Q = t + μ (a - t) = s + α (w - s)` is the point
where the segment `a t` meets the line `s w`, and `R = t + ν (e - t) = s + β (w - s)` the point
where the segment `t e` meets it. -/
theorem five_point_aux {a s t w e : Pt} {μ ν α β : ℝ}
    (hμ : 0 < μ) (hμν : μ ≤ ν) (hα : 0 ≤ α) (hαβ : α ≤ β) (hβ : β ≤ 1)
    (hQ : t + μ • (a - t) = s + α • (w - s))
    (hR : t + ν • (e - t) = s + β • (w - s))
    (hnc : cross2 (s + α • (w - s) - s) (t - s) ≠ 0)
    (hdist : dist a t ≤ dist a e) :
    dist s t < dist s w := by
  by_contra hcon
  push Not at hcon
  have hν : 0 < ν := lt_of_lt_of_le hμ hμν
  have h1 : dist s t < dist s (s + α • (w - s)) + dist (s + α • (w - s)) t :=
    strict_triangle hnc
  have h2 : dist s (s + α • (w - s)) = α * dist s w := dist_seg_left s w hα
  have h3 : dist (s + α • (w - s)) t = μ * dist a t := by
    rw [← hQ, dist_comm (t + μ • (a - t)) t, dist_add_smul t _ hμ.le, dist_eq_norm]
  have h4 : ‖ν • (e - t) - μ • (a - t)‖ = (β - α) * dist s w := by
    have h : ν • (e - t) - μ • (a - t) = (β - α) • (w - s) := by
      have l : (t + ν • (e - t)) - (t + μ • (a - t)) = ν • (e - t) - μ • (a - t) := by abel
      have r : (s + β • (w - s)) - (s + α • (w - s)) = (β - α) • (w - s) := by module
      rw [← l, hQ, hR, r]
    rw [h, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith), dist_comm s w, dist_eq_norm]
  have h5 : ν * dist a e ≤ (β - α) * dist s w + (ν - μ) * dist a t := by
    have e1 : ν • (e - a) = (ν • (e - t) - μ • (a - t)) + (μ - ν) • (a - t) := by module
    have e2 : ν * dist a e = ‖ν • (e - a)‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hν, dist_comm a e, dist_eq_norm]
    have e3 : ‖(μ - ν) • (a - t)‖ = (ν - μ) * dist a t := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonpos (by linarith), dist_eq_norm]
      ring
    rw [e2, e1, ← h4, ← e3]
    exact norm_add_le _ _
  have k1 : 0 ≤ (1 - β) * dist s w := mul_nonneg (by linarith) dist_nonneg
  have k2 : 0 ≤ ν * (dist a e - dist a t) := mul_nonneg hν.le (by linarith)
  rw [h2, h3] at h1
  nlinarith [k1, k2, h1, h5, hcon]

/-- The five-point lemma (Lemma 1' (1) of `library/05-convex-position/altman-proof.md`, the
referee's argument in Altman 1972), for both orientations: `σ` is `1` for the counterclockwise
order `a, s, t, w, e` and `-1` for the clockwise order. `w = e` is allowed, `a = s` is not.
With `h X = σ * cross2 (X - s) (w - s)` (the height of `X` over the line `s w`, positive at `t`):
`a` is strictly below the line, `e` is weakly below it and not lower than `a`.
If `a` is not farther from `t` than from `e`, then `s t` is shorter than `s w`. -/
theorem five_point {a s t w e : Pt} {σ : ℝ}
    (hstw : 0 < σ * cross2 (t - s) (w - s))
    (hasw : 0 < σ * cross2 (s - a) (w - a))
    (hswe : 0 ≤ σ * cross2 (w - s) (e - s))
    (hae : σ * cross2 (a - s) (w - s) ≤ σ * cross2 (e - s) (w - s))
    (hate : 0 ≤ σ * cross2 (t - a) (e - a))
    (htwe : 0 ≤ σ * cross2 (w - t) (e - t))
    (hast : 0 < σ * cross2 (s - a) (t - a))
    (hdist : dist a t ≤ dist a e) :
    dist s t < dist s w := by
  obtain ⟨T, hT⟩ : ∃ T, T = σ * cross2 (t - s) (w - s) := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A, A = σ * cross2 (a - s) (w - s) := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E, E = σ * cross2 (e - s) (w - s) := ⟨_, rfl⟩
  obtain ⟨U, hU⟩ : ∃ U, U = σ * cross2 (s - a) (t - a) := ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ V, V = σ * cross2 (t - s) (e - s) := ⟨_, rfl⟩
  have hTpos : 0 < T := by
    rw [hT]
    exact hstw
  have hAneg : A < 0 := by
    have h : A = -(σ * cross2 (s - a) (w - a)) := by
      rw [hA]
      simp only [cross2, PiLp.sub_apply]
      ring
    linarith
  have hEle : E ≤ 0 := by
    have h : E = -(σ * cross2 (w - s) (e - s)) := by
      rw [hE]
      simp only [cross2, PiLp.sub_apply]
      ring
    linarith
  have hAE : A ≤ E := by
    rw [hA, hE]
    exact hae
  have hUpos : 0 < U := by
    rw [hU]
    exact hast
  have hTA : 0 < T - A := by linarith
  have hTE : 0 < T - E := by linarith
  have id1 : V * (T - A) - U * (T - E) = T * (σ * cross2 (t - a) (e - a)) := by
    rw [hV, hT, hA, hU, hE]
    simp only [cross2, PiLp.sub_apply]
    ring
  have id2 : T - E - V = σ * cross2 (w - t) (e - t) := by
    rw [hV, hT, hE]
    simp only [cross2, PiLp.sub_apply]
    ring
  have q0 : (T - A) * (t 0 - s 0) + T * (a 0 - t 0) = U * (w 0 - s 0) := by
    rw [hT, hA, hU]
    simp only [cross2, PiLp.sub_apply]
    ring
  have q1 : (T - A) * (t 1 - s 1) + T * (a 1 - t 1) = U * (w 1 - s 1) := by
    rw [hT, hA, hU]
    simp only [cross2, PiLp.sub_apply]
    ring
  have r0 : (T - E) * (t 0 - s 0) + T * (e 0 - t 0) = V * (w 0 - s 0) := by
    rw [hT, hE, hV]
    simp only [cross2, PiLp.sub_apply]
    ring
  have r1 : (T - E) * (t 1 - s 1) + T * (e 1 - t 1) = V * (w 1 - s 1) := by
    rw [hT, hE, hV]
    simp only [cross2, PiLp.sub_apply]
    ring
  have hTA' : T - A ≠ 0 := ne_of_gt hTA
  have hTE' : T - E ≠ 0 := ne_of_gt hTE
  refine five_point_aux (μ := T / (T - A)) (ν := T / (T - E)) (α := U / (T - A))
    (β := V / (T - E)) (div_pos hTpos hTA) ?_ (div_pos hUpos hTA).le ?_ ?_ ?_ ?_ ?_ hdist
  · rw [div_le_div_iff₀ hTA hTE]
    nlinarith
  · rw [div_le_div_iff₀ hTA hTE]
    have h : 0 ≤ T * (σ * cross2 (t - a) (e - a)) := mul_nonneg hTpos.le hate
    linarith
  · rw [div_le_one hTE]
    linarith
  · apply pt_ext
    · simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
      field_simp
      linear_combination q0
    · simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
      field_simp
      linear_combination q1
  · apply pt_ext
    · simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
      field_simp
      linear_combination r0
    · simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
      field_simp
      linear_combination r1
  · have h : cross2 (s + (U / (T - A)) • (w - s) - s) (t - s) =
        -(U / (T - A) * cross2 (t - s) (w - s)) := by
      simp only [cross2, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
      ring
    rw [h]
    have hc : cross2 (t - s) (w - s) ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hstw
      exact lt_irrefl _ hstw
    exact neg_ne_zero.mpr (mul_ne_zero (ne_of_gt (div_pos hUpos hTA)) hc)

/-! ## 2. Polygons as periodic sequences -/

/-- A strictly convex polygon with `n` vertices, listed counterclockwise by a sequence of
period `n`: any three vertices whose indices increase inside one period are in counterclockwise
order. -/
structure CcwPolygon (n : ℕ) (v : ℕ → Pt) : Prop where
  per : ∀ i, v (i + n) = v i
  ccw : ∀ i j k, i < j → j < k → k < i + n → 0 < cross2 (v j - v i) (v k - v i)

/-- The length of a chord depends only on its span. This is regularity, stated without angles. -/
def Equichordal (v : ℕ → Pt) : Prop :=
  ∀ i k, dist (v i) (v (i + k)) = dist (v 0) (v k)

theorem CcwPolygon.per_mul {n : ℕ} {v : ℕ → Pt} (hv : CcwPolygon n v) (i m : ℕ) :
    v (i + m * n) = v i := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h : i + (m + 1) * n = i + m * n + n := by ring
    rw [h, hv.per, ih]

theorem CcwPolygon.add_mod {n : ℕ} {v : ℕ → Pt} (hv : CcwPolygon n v) (x k : ℕ) :
    v (x + k) = v (x + k % n) := by
  have h := hv.per_mul (x + k % n) (k / n)
  have e : x + k % n + k / n * n = x + k := by
    have h' := Nat.mod_add_div k n
    rw [Nat.mul_comm n (k / n)] at h'
    omega
  rw [e] at h
  exact h

/-- Two vertices inside one period are different. -/
theorem CcwPolygon.ne {n : ℕ} {v : ℕ → Pt} (hv : CcwPolygon n v) (hn : 3 ≤ n)
    {i j : ℕ} (hij : i < j) (hj : j < i + n) : v i ≠ v j := by
  intro h
  rcases Nat.lt_or_ge (j + 1) (i + n) with h1 | h1
  · have h2 := hv.ccw i j (j + 1) hij (by omega) h1
    rw [h, sub_self, cross2_zero_left] at h2
    exact lt_irrefl _ h2
  · have h2 := hv.ccw i (i + 1) j (by omega) (by omega) hj
    rw [← h, sub_self] at h2
    simp [cross2] at h2

/-- Fact Q for a polygon: sides `v i v j` and `v k v l` against the diagonals. -/
theorem CcwPolygon.factQ {n : ℕ} {v : ℕ → Pt} (hv : CcwPolygon n v)
    {i j k l : ℕ} (hij : i < j) (hjk : j < k) (hkl : k < l) (hl : l < i + n) :
    dist (v i) (v j) + dist (v k) (v l) < dist (v i) (v k) + dist (v j) (v l) :=
  E51.factQ (hv.ccw i j k hij hjk (by omega)) (hv.ccw i k l (by omega) hkl hl)
    (hv.ccw i j l hij (by omega) hl) (hv.ccw j k l hjk hkl (by omega))

/-- Fact Q for a polygon: sides `v j v k` and `v i v l` against the diagonals. -/
theorem CcwPolygon.factQ' {n : ℕ} {v : ℕ → Pt} (hv : CcwPolygon n v)
    {i j k l : ℕ} (hij : i < j) (hjk : j < k) (hkl : k < l) (hl : l < i + n) :
    dist (v j) (v k) + dist (v i) (v l) < dist (v i) (v k) + dist (v j) (v l) :=
  E51.factQ' (hv.ccw i j k hij hjk (by omega)) (hv.ccw i k l (by omega) hkl hl)
    (hv.ccw i j l hij (by omega) hl) (hv.ccw j k l hjk hkl (by omega))

/-- Altman's Lemma 1 in the form (4) of `altman-proof.md`. In the cap `v a, ..., v b`
(`b < a + n`), let `s < t < w` and `s < u < w` be indices of the cap with `(s, w) ≠ (a, b)`.
If `v a v b` is at least as long as `v a v t` and `v u v b`, then one of the two sub-chords
`v s v t`, `v u v w` is shorter than the chord `v s v w`. -/
theorem CcwPolygon.lemma1 {n : ℕ} {v : ℕ → Pt} (hv : CcwPolygon n v)
    {a b s t u w : ℕ} (has : a ≤ s) (hst : s < t) (htw : t < w) (hsu : s < u) (huw : u < w)
    (hwb : w ≤ b) (hb : b < a + n) (hne : ¬(s = a ∧ w = b))
    (hat : dist (v a) (v t) ≤ dist (v a) (v b))
    (hub : dist (v u) (v b) ≤ dist (v a) (v b)) :
    min (dist (v s) (v t)) (dist (v u) (v w)) < dist (v s) (v w) := by
  have hw1 : ∀ i j k, i < j → j ≤ k → k < i + n → 0 ≤ cross2 (v j - v i) (v k - v i) := by
    intro i j k hij hjk hk
    rcases Nat.eq_or_lt_of_le hjk with rfl | hjk'
    · rw [cross2_self]
    · exact (hv.ccw i j k hij hjk' hk).le
  have hw2 : ∀ i j k, i ≤ j → j < k → k < i + n → 0 ≤ cross2 (v j - v i) (v k - v i) := by
    intro i j k hij hjk hk
    rcases Nat.eq_or_lt_of_le hij with rfl | hij'
    · rw [sub_self, cross2_zero_left]
    · exact (hv.ccw i j k hij' hjk hk).le
  rcases le_or_gt (cross2 (v a - v s) (v w - v s)) (cross2 (v b - v s) (v w - v s)) with hH | hH
  · -- the vertex `v b` is not lower than `v a` over the line `v s v w`: the first sub-chord
    have has' : a < s := by
      rcases Nat.eq_or_lt_of_le has with rfl | h
      · exfalso
        have hwb' : w < b := by omega
        have h1 := hv.ccw a w b (by omega) hwb' hb
        have h2 : cross2 (v b - v a) (v w - v a) = -cross2 (v w - v a) (v b - v a) := by
          simp only [cross2, PiLp.sub_apply]
          ring
        rw [sub_self, cross2_zero_left, h2] at hH
        linarith
      · exact h
    refine min_lt_of_left_lt ?_
    refine five_point (σ := 1) (a := v a) (s := v s) (t := v t) (w := v w) (e := v b)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ hat
    · rw [one_mul]
      exact hv.ccw s t w hst htw (by omega)
    · rw [one_mul]
      exact hv.ccw a s w has' (by omega) (by omega)
    · rw [one_mul]
      exact hw1 s w b (by omega) hwb (by omega)
    · rw [one_mul, one_mul]
      exact hH
    · rw [one_mul]
      exact (hv.ccw a t b (by omega) (by omega) hb).le
    · rw [one_mul]
      exact hw1 t w b htw hwb (by omega)
    · rw [one_mul]
      exact hv.ccw a s t has' hst (by omega)
  · -- the vertex `v a` is higher than `v b`: the second sub-chord, by the mirror image
    have hwb' : w < b := by
      rcases Nat.eq_or_lt_of_le hwb with rfl | h
      · exfalso
        have has' : a < s := by omega
        have h1 := hv.ccw a s w has' (by omega) hb
        have h2 : cross2 (v a - v s) (v w - v s) = -cross2 (v s - v a) (v w - v a) := by
          simp only [cross2, PiLp.sub_apply]
          ring
        rw [cross2_self, h2] at hH
        linarith
      · exact h
    refine min_lt_of_right_lt ?_
    rw [dist_comm (v u) (v w), dist_comm (v s) (v w)]
    refine five_point (σ := -1) (a := v b) (s := v w) (t := v u) (w := v s) (e := v a)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · rw [cross2_rev (v s) (v u) (v w)]
      have h := hv.ccw s u w hsu huw (by omega)
      linarith
    · rw [cross2_rev (v s) (v w) (v b)]
      have h := hv.ccw s w b (by omega) hwb' (by omega)
      linarith
    · rw [cross2_rev (v a) (v s) (v w)]
      have h := hw2 a s w has (by omega) (by omega)
      linarith
    · rw [cross2_rev (v s) (v b) (v w), cross2_rev (v s) (v a) (v w)]
      linarith
    · rw [cross2_rev (v a) (v u) (v b)]
      have h := hv.ccw a u b (by omega) (by omega) hb
      linarith
    · rw [cross2_rev (v a) (v s) (v u)]
      have h := hw2 a s u has hsu (by omega)
      linarith
    · rw [cross2_rev (v u) (v w) (v b)]
      have h := hv.ccw u w b huw hwb' (by omega)
      linarith
    · rw [dist_comm (v b) (v u), dist_comm (v b) (v a)]
      exact hub

/-! ## 3. Ranks, caps, and the odd rigidity for sequences -/

/-- The number of elements of `S` that are smaller than `x`. -/
noncomputable def rk (S : Finset ℝ) (x : ℝ) : ℕ := (S.filter (fun s => s < x)).card

theorem rk_lt_of_lt {S : Finset ℝ} {x y : ℝ} (hx : x ∈ S) (hxy : x < y) :
    rk S x < rk S y := by
  unfold rk
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · refine ⟨x, ?_, ?_⟩
    · rw [Finset.mem_filter]
      exact ⟨hx, hxy⟩
    · rw [Finset.mem_filter]
      exact fun h => lt_irrefl _ h.2
  · intro s hs
    rw [Finset.mem_filter] at hs ⊢
    exact ⟨hs.1, lt_trans hs.2 hxy⟩

theorem rk_lt_card {S : Finset ℝ} {x : ℝ} (hx : x ∈ S) : rk S x < S.card := by
  unfold rk
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)]
  refine ⟨x, hx, ?_⟩
  rw [Finset.mem_filter]
  exact fun h => lt_irrefl _ h.2

theorem eq_of_rk_eq {S : Finset ℝ} {x y : ℝ} (hx : x ∈ S) (hy : y ∈ S)
    (h : rk S x = rk S y) : x = y := by
  rcases lt_trichotomy x y with h1 | h1 | h1
  · exact absurd h (ne_of_lt (rk_lt_of_lt hx h1))
  · exact h1
  · exact absurd h.symm (ne_of_lt (rk_lt_of_lt hy h1))

theorem le_of_rk_le {S : Finset ℝ} {x y : ℝ} (hy : y ∈ S) (h : rk S x ≤ rk S y) : x ≤ y := by
  by_contra hlt
  push Not at hlt
  exact absurd (rk_lt_of_lt hy hlt) (not_lt.mpr h)

/-- Proposition L (1), in terms of ranks. In a cap `v a, ..., v b` whose side `v a v b` is a
longest chord of the cap, a chord of span `k + 1` between inner vertices has at least `k`
smaller distances. -/
theorem CcwPolygon.cap_inner {n : ℕ} {v : ℕ → Pt} (hv : CcwPolygon n v) {S : Finset ℝ}
    (hS : ∀ i j, i < j → j < i + n → dist (v i) (v j) ∈ S)
    {a b : ℕ} (hb : b < a + n)
    (hmax : ∀ i j, a ≤ i → i < j → j ≤ b → dist (v i) (v j) ≤ dist (v a) (v b)) :
    ∀ k x y, a < x → y = x + k + 1 → y < b → k ≤ rk S (dist (v x) (v y)) := by
  intro k
  induction k with
  | zero =>
    intro x y _ _ _
    exact Nat.zero_le _
  | succ k ih =>
    intro x y hax hy hyb
    have h1 := hv.lemma1 (a := a) (b := b) (s := x) (t := x + k + 1) (u := x + 1) (w := y)
      (le_of_lt hax) (by omega) (by omega) (by omega) (by omega) (by omega) hb (by omega)
      (hmax a (x + k + 1) le_rfl (by omega) (by omega))
      (hmax (x + 1) b (by omega) (by omega) le_rfl)
    have hA := ih x (x + k + 1) hax rfl (by omega)
    have hB := ih (x + 1) y (by omega) (by omega) hyb
    have hSA : dist (v x) (v (x + k + 1)) ∈ S := hS _ _ (by omega) (by omega)
    have hSB : dist (v (x + 1)) (v y) ∈ S := hS _ _ (by omega) (by omega)
    rcases min_lt_iff.mp h1 with h | h
    · have h2 := rk_lt_of_lt hSA h
      omega
    · have h2 := rk_lt_of_lt hSB h
      omega

/-- Proposition L (1), the side: a cap with `q` inner vertices whose side is a longest chord of
the cap has a side with at least `q - 1` smaller distances. -/
theorem CcwPolygon.cap_side {n : ℕ} {v : ℕ → Pt} (hv : CcwPolygon n v) {S : Finset ℝ}
    (hS : ∀ i j, i < j → j < i + n → dist (v i) (v j) ∈ S)
    {a b : ℕ} (hab : a < b) (hb : b < a + n)
    (hmax : ∀ i j, a ≤ i → i < j → j ≤ b → dist (v i) (v j) ≤ dist (v a) (v b)) :
    b ≤ a + rk S (dist (v a) (v b)) + 2 := by
  by_contra hcon
  push Not at hcon
  have hin := hv.cap_inner hS hb hmax (b - a - 3) (a + 1) (b - 1) (by omega) (by omega)
    (by omega)
  have hQ := hv.factQ' (i := a) (j := a + 1) (k := b - 1) (l := b) (by omega) (by omega)
    (by omega) hb
  have h1 := hmax a (b - 1) le_rfl (by omega) (by omega)
  have h2 := hmax (a + 1) b (by omega) (by omega) le_rfl
  have hlt : dist (v (a + 1)) (v (b - 1)) < dist (v a) (v b) := by linarith
  have hmem : dist (v (a + 1)) (v (b - 1)) ∈ S := hS _ _ (by omega) (by omega)
  have h3 := rk_lt_of_lt hmem hlt
  omega

/-- Lemma W (a) of `equality-cases.md`. A cap with `q` inner vertices whose side is a longest
chord of the cap, in a polygon with at most `q` distances: the two chords that leave out one
end vertex are as long as the side. -/
theorem CcwPolygon.cap_rigid {n : ℕ} {v : ℕ → Pt} (hv : CcwPolygon n v) {S : Finset ℝ}
    (hS : ∀ i j, i < j → j < i + n → dist (v i) (v j) ∈ S)
    {a b : ℕ} (hab : a + 1 < b) (hb : b < a + n) (hcard : a + S.card + 1 ≤ b)
    (hmax : ∀ i j, a ≤ i → i < j → j ≤ b → dist (v i) (v j) ≤ dist (v a) (v b)) :
    dist (v a) (v (b - 1)) = dist (v a) (v b) ∧
      dist (v (a + 1)) (v b) = dist (v a) (v b) := by
  have hσ : dist (v a) (v b) ∈ S := hS _ _ (by omega) hb
  have hσr := rk_lt_card hσ
  have hα := hmax a (b - 1) le_rfl (by omega) (by omega)
  have hβ := hmax (a + 1) b (by omega) (by omega) le_rfl
  have hαS : dist (v a) (v (b - 1)) ∈ S := hS _ _ (by omega) (by omega)
  have hβS : dist (v (a + 1)) (v b) ∈ S := hS _ _ (by omega) (by omega)
  have key : ∀ x ∈ S, x < dist (v a) (v b) →
      (a + 2 < b → dist (v (a + 1)) (v (b - 1)) < x) → False := by
    intro x hx hlt hι
    have h1 := rk_lt_of_lt hx hlt
    rcases Nat.lt_or_ge (a + 2) b with h3 | h3
    · have hin := hv.cap_inner hS hb hmax (b - a - 3) (a + 1) (b - 1) (by omega) (by omega)
        (by omega)
      have hιS : dist (v (a + 1)) (v (b - 1)) ∈ S := hS _ _ (by omega) (by omega)
      have h2 := rk_lt_of_lt hιS (hι h3)
      omega
    · omega
  have hQ : a + 2 < b → dist (v (a + 1)) (v (b - 1)) + dist (v a) (v b) <
      dist (v a) (v (b - 1)) + dist (v (a + 1)) (v b) := fun h3 =>
    hv.factQ' (i := a) (j := a + 1) (k := b - 1) (l := b) (by omega) (by omega) (by omega) hb
  constructor
  · by_contra hne
    have hlt : dist (v a) (v (b - 1)) < dist (v a) (v b) := lt_of_le_of_ne hα hne
    exact key _ hαS hlt (fun h3 => by
      have h4 := hQ h3
      linarith)
  · by_contra hne
    have hlt : dist (v (a + 1)) (v b) < dist (v a) (v b) := lt_of_le_of_ne hβ hne
    exact key _ hβS hlt (fun h3 => by
      have h4 := hQ h3
      linarith)

/-- The combinatorial core of Theorem O (`library/05-convex-position/equality-cases.md`, §4):
a strictly convex polygon with `2 N + 1` vertices whose distances lie in a set of at most `N`
numbers is equichordal. The proof uses only `CcwPolygon.factQ'` and `CcwPolygon.lemma1`. -/
theorem CcwPolygon.odd_equichordal {N : ℕ} {v : ℕ → Pt} (hv : CcwPolygon (2 * N + 1) v)
    (hN : 1 ≤ N) (S : Finset ℝ)
    (hS : ∀ i j, i < j → j < i + (2 * N + 1) → dist (v i) (v j) ∈ S)
    (hcard : S.card ≤ N) :
    Equichordal v := by
  -- a largest chord
  obtain ⟨d1, ⟨i0, j0, hij0, hj0, hd0⟩, hmax⟩ : ∃ d1 : ℝ,
      (∃ i j, i < j ∧ j < i + (2 * N + 1) ∧ dist (v i) (v j) = d1) ∧
      ∀ i j, i < j → j < i + (2 * N + 1) → dist (v i) (v j) ≤ d1 := by
    obtain ⟨T, hT⟩ : ∃ T : Finset ℝ, T = S.filter
        (fun x => ∃ i j, i < j ∧ j < i + (2 * N + 1) ∧ dist (v i) (v j) = x) := ⟨_, rfl⟩
    have hne : T.Nonempty := by
      refine ⟨dist (v 0) (v 1), ?_⟩
      rw [hT, Finset.mem_filter]
      exact ⟨hS 0 1 (by omega) (by omega), 0, 1, by omega, by omega, rfl⟩
    obtain ⟨m, hm, hmle⟩ := T.exists_max_image id hne
    rw [hT, Finset.mem_filter] at hm
    refine ⟨m, hm.2, ?_⟩
    intro i j hij hj
    have h : dist (v i) (v j) ∈ T := by
      rw [hT, Finset.mem_filter]
      exact ⟨hS i j hij hj, i, j, hij, hj, rfl⟩
    exact hmle _ h
  have hd1S : d1 ∈ S := by
    rw [← hd0]
    exact hS i0 j0 hij0 hj0
  have hrk1 : rk S d1 + 1 ≤ N := by
    have h := rk_lt_card hd1S
    omega
  have hcapmax : ∀ a b, b < a + (2 * N + 1) → dist (v a) (v b) = d1 →
      ∀ i j, a ≤ i → i < j → j ≤ b → dist (v i) (v j) ≤ dist (v a) (v b) := by
    intro a b hb hd i j hai hij hjb
    rw [hd]
    exact hmax i j hij (by omega)
  -- Step 1: a chord of length `d1` has span at most `N + 1`
  have hspan : ∀ a b, a < b → b < a + (2 * N + 1) → dist (v a) (v b) = d1 →
      b ≤ a + N + 1 := by
    intro a b hab hb hd
    have h := hv.cap_side hS hab hb (hcapmax a b hb hd)
    rw [hd] at h
    omega
  have hgood0 : ∃ j, dist (v j) (v (j + N + 1)) = d1 := by
    have h1 := hspan i0 j0 hij0 hj0 hd0
    have hd0' : dist (v j0) (v (i0 + (2 * N + 1))) = d1 := by
      rw [hv.per, dist_comm]
      exact hd0
    have h2 := hspan j0 (i0 + (2 * N + 1)) (by omega) (by omega) hd0'
    rcases Nat.lt_or_ge j0 (i0 + N + 1) with h | h
    · refine ⟨j0, ?_⟩
      have e : j0 + N + 1 = i0 + (2 * N + 1) := by omega
      rw [e]
      exact hd0'
    · refine ⟨i0, ?_⟩
      have e : i0 + N + 1 = j0 := by omega
      rw [e]
      exact hd0
  -- Lemma W (a) for the cap over a chord of span `N + 1` and length `d1`
  have hW : ∀ j, dist (v j) (v (j + N + 1)) = d1 →
      dist (v j) (v (j + N)) = d1 ∧ dist (v (j + 1)) (v (j + N + 1)) = d1 := by
    intro j hj
    have h := hv.cap_rigid hS (a := j) (b := j + N + 1) (by omega) (by omega) (by omega)
      (hcapmax j (j + N + 1) (by omega) hj)
    rw [hj] at h
    have e : j + N + 1 - 1 = j + N := by omega
    rw [e] at h
    exact h
  -- Step 2: every chord of span `N + 1` has length `d1`
  have hstep : ∀ j, dist (v j) (v (j + N + 1)) = d1 →
      dist (v (j + N)) (v (j + N + N + 1)) = d1 := by
    intro j hj
    have h := (hW j hj).1
    have e : j + N + N + 1 = j + (2 * N + 1) := by omega
    rw [e, hv.per, dist_comm]
    exact h
  have hdown : ∀ j, dist (v (j + 1)) (v (j + 1 + N + 1)) = d1 →
      dist (v j) (v (j + N + 1)) = d1 := by
    intro j hj
    have h := hstep _ (hstep _ hj)
    have e1 : j + 1 + N + N = j + (2 * N + 1) := by omega
    have e2 : j + 1 + N + N + N + 1 = j + N + 1 + (2 * N + 1) := by omega
    rw [e2, e1, hv.per, hv.per] at h
    exact h
  have hall : ∀ j, dist (v j) (v (j + N + 1)) = d1 := by
    obtain ⟨j1, hj1⟩ := hgood0
    have hup : ∀ m, dist (v (j1 + m * (2 * N + 1))) (v (j1 + m * (2 * N + 1) + N + 1)) = d1 := by
      intro m
      have e : j1 + m * (2 * N + 1) + N + 1 = j1 + N + 1 + m * (2 * N + 1) := by ring
      rw [e, hv.per_mul, hv.per_mul]
      exact hj1
    have hdn : ∀ d j, dist (v (j + d)) (v (j + d + N + 1)) = d1 →
        dist (v j) (v (j + N + 1)) = d1 := by
      intro d
      induction d with
      | zero =>
        intro j h
        simpa using h
      | succ d ih =>
        intro j h
        apply ih
        apply hdown
        have e : j + d + 1 = j + (d + 1) := by ring
        rw [e]
        exact h
    intro j
    apply hdn (j1 + j * (2 * N)) j
    have e : j + (j1 + j * (2 * N)) = j1 + j * (2 * N + 1) := by ring
    rw [e]
    exact hup j
  have htop : ∀ i, dist (v i) (v (i + N)) = d1 := fun i => (hW i (hall i)).1
  -- Step 3: lower bounds for the ranks
  have hlow : ∀ k, 1 ≤ k → k ≤ N → ∀ i, k ≤ rk S (dist (v i) (v (i + k))) + 1 := by
    intro k hk hkN i
    rcases Nat.lt_or_ge k N with hlt | hge
    · have h := hv.cap_inner hS (a := i + 2 * N) (b := i + 2 * N + N + 1) (by omega)
        (hcapmax (i + 2 * N) (i + 2 * N + N + 1) (by omega) (hall _))
        (k - 1) (i + (2 * N + 1)) (i + k + (2 * N + 1)) (by omega) (by omega) (by omega)
      rw [hv.per, hv.per] at h
      omega
    · have hk' : k = N := by omega
      subst hk'
      have h := hv.cap_side hS (a := i) (b := i + k + 1) (by omega) (by omega)
        (hcapmax i (i + k + 1) (by omega) (hall i))
      rw [hall i] at h
      rw [htop i]
      omega
  -- Step 4: downward induction on the span
  have hmain : ∀ m k, k + m = N → 1 ≤ k → ∀ i, rk S (dist (v i) (v (i + k))) + 1 = k := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro k hkm hk i
      have hlo := hlow k hk (by omega) i
      rcases Nat.eq_zero_or_pos m with hm | hm
      · have hkN : k = N := by omega
        subst hkN
        rw [htop i] at hlo ⊢
        omega
      · have h1 : ∀ x, rk S (dist (v x) (v (x + (k + 1)))) + 1 = k + 1 :=
          ih (m - 1) (by omega) (k + 1) (by omega) (by omega)
        obtain ⟨p, hp⟩ : ∃ p, p = i + 2 * N := ⟨_, rfl⟩
        have hA := h1 p
        have hB := h1 (p + 1)
        have hAS : dist (v p) (v (p + (k + 1))) ∈ S := hS _ _ (by omega) (by omega)
        have hBS : dist (v (p + 1)) (v (p + 1 + (k + 1))) ∈ S := hS _ _ (by omega) (by omega)
        have hAB : dist (v p) (v (p + (k + 1))) = dist (v (p + 1)) (v (p + 1 + (k + 1))) :=
          eq_of_rk_eq hAS hBS (by omega)
        have hC : dist (v p) (v (p + (k + 1))) ≤ dist (v p) (v (p + (k + 2))) := by
          rcases Nat.lt_or_ge (k + 1) N with h | h
          · have h3 := ih (m - 2) (by omega) (k + 2) (by omega) (by omega) p
            exact le_of_rk_le (hS _ _ (by omega) (by omega)) (by omega)
          · have e : p + (k + 2) = p + N + 1 := by omega
            rw [e, hall p]
            exact hmax _ _ (by omega) (by omega)
        have hQ := hv.factQ' (i := p) (j := p + 1) (k := p + 1 + k) (l := p + (k + 2))
          (by omega) (by omega) (by omega) (by omega)
        have eA : dist (v p) (v (p + 1 + k)) = dist (v p) (v (p + (k + 1))) := by
          rw [show p + 1 + k = p + (k + 1) by omega]
        have eB : dist (v (p + 1)) (v (p + (k + 2))) =
            dist (v (p + 1)) (v (p + 1 + (k + 1))) := by
          rw [show p + (k + 2) = p + 1 + (k + 1) by omega]
        rw [eA, eB] at hQ
        have hX : dist (v (p + 1)) (v (p + 1 + k)) < dist (v p) (v (p + (k + 1))) := by
          linarith
        have hXS : dist (v (p + 1)) (v (p + 1 + k)) ∈ S := hS _ _ (by omega) (by omega)
        have h5 := rk_lt_of_lt hXS hX
        have eX : dist (v (p + 1)) (v (p + 1 + k)) = dist (v i) (v (i + k)) := by
          rw [show p + 1 + k = i + k + (2 * N + 1) by omega,
            show p + 1 = i + (2 * N + 1) by omega, hv.per, hv.per]
        rw [eX] at h5
        omega
  have hspanEq : ∀ k, 1 ≤ k → k ≤ N → ∀ i j,
      dist (v i) (v (i + k)) = dist (v j) (v (j + k)) := by
    intro k hk hkN i j
    apply eq_of_rk_eq (hS _ _ (by omega) (by omega)) (hS _ _ (by omega) (by omega))
    have h1 := hmain (N - k) k (by omega) hk i
    have h2 := hmain (N - k) k (by omega) hk j
    omega
  have hsmall : ∀ r, r < 2 * N + 1 → ∀ i j,
      dist (v i) (v (i + r)) = dist (v j) (v (j + r)) := by
    intro r hr i j
    rcases Nat.eq_zero_or_pos r with h0 | hpos
    · subst h0
      simp
    · rcases Nat.lt_or_ge N r with hbig | hsm
      · have hc : ∀ x, dist (v x) (v (x + r)) =
            dist (v (x + r)) (v (x + r + (2 * N + 1 - r))) := by
          intro x
          have e : x + r + (2 * N + 1 - r) = x + (2 * N + 1) := by omega
          rw [e, hv.per, dist_comm]
        rw [hc i, hc j]
        exact hspanEq (2 * N + 1 - r) (by omega) (by omega) _ _
      · exact hspanEq r hpos hsm i j
  intro i k
  rw [hv.add_mod i k]
  have h0 : v k = v (k % (2 * N + 1)) := by
    have h := hv.add_mod 0 k
    simpa using h
  rw [h0]
  have h := hsmall (k % (2 * N + 1)) (Nat.mod_lt _ (by omega)) i 0
  simpa using h

/-! ## 4. From a finite set in convex position to a sequence -/

theorem cross2_swap (u v : Pt) : cross2 v u = -cross2 u v := by
  simp only [cross2]
  ring

theorem cross2_zero_right (u : Pt) : cross2 u 0 = 0 := by
  simp [cross2]

/-- Three plane vectors are linearly dependent, with cross products as coefficients. -/
theorem cross2_three (A B D : Pt) :
    cross2 A D • B = cross2 B D • A + cross2 A B • D := by
  apply pt_ext
  · simp only [cross2, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  · simp only [cross2, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring

theorem exists_smul_of_cross2_eq_zero {A B : Pt} (hA : A ≠ 0) (h : cross2 A B = 0) :
    ∃ t : ℝ, B = t • A := by
  have hN : 0 < A 0 ^ 2 + A 1 ^ 2 := by
    by_contra hcon
    have hle : A 0 ^ 2 + A 1 ^ 2 ≤ 0 := not_lt.mp hcon
    have h0 : A 0 ^ 2 = 0 := by nlinarith [sq_nonneg (A 0), sq_nonneg (A 1)]
    have h1 : A 1 ^ 2 = 0 := by nlinarith [sq_nonneg (A 0), sq_nonneg (A 1)]
    have h0' : A 0 = 0 := by simpa using h0
    have h1' : A 1 = 0 := by simpa using h1
    exact hA (pt_ext (by simpa using h0') (by simpa using h1'))
  have hN' : A 0 ^ 2 + A 1 ^ 2 ≠ 0 := ne_of_gt hN
  simp only [cross2] at h
  refine ⟨(A 0 * B 0 + A 1 * B 1) / (A 0 ^ 2 + A 1 ^ 2), ?_⟩
  apply pt_ext
  · simp only [PiLp.smul_apply, smul_eq_mul]
    rw [div_mul_eq_mul_div, eq_div_iff hN']
    linear_combination (-(A 1)) * h
  · simp only [PiLp.smul_apply, smul_eq_mul]
    rw [div_mul_eq_mul_div, eq_div_iff hN']
    linear_combination (A 0) * h

/-- A point of a set in strictly convex position is strictly separated from the other points by
a linear functional. -/
theorem exists_sep (C : Finset Pt)
    (hconv : ∀ c ∈ C, c ∉ convexHull ℝ (↑(C.erase c) : Set Pt)) {p : Pt} (hp : p ∈ C) :
    ∃ f : Pt →L[ℝ] ℝ, ∀ a ∈ C.erase p, 0 < f (a - p) := by
  have hfin : (↑(C.erase p) : Set Pt).Finite := Finset.finite_toSet _
  obtain ⟨f, u, hfu, hu⟩ := geometric_hahn_banach_point_closed
    (convex_convexHull ℝ (↑(C.erase p) : Set Pt)) (hfin.isClosed_convexHull ℝ) (hconv p hp)
  refine ⟨f, fun a ha => ?_⟩
  have h := hu a (subset_convexHull ℝ _ (Finset.mem_coe.mpr ha))
  rw [map_sub]
  linarith

/-- In a set in strictly convex position, two points seen from a third one are not in the same
direction. -/
theorem cross_ne_zero_of_convex {C : Finset Pt}
    (hconv : ∀ c ∈ C, c ∉ convexHull ℝ (↑(C.erase c) : Set Pt)) {p a b : Pt} (f : Pt →L[ℝ] ℝ)
    (hp : p ∈ C) (ha : a ∈ C) (hb : b ∈ C) (hab : a ≠ b)
    (hfa : 0 < f (a - p)) (hfb : 0 < f (b - p)) :
    cross2 (a - p) (b - p) ≠ 0 := by
  intro h0
  have hA : a - p ≠ 0 := by
    intro h
    rw [h, map_zero] at hfa
    exact lt_irrefl _ hfa
  have hap : a ≠ p := fun h => hA (by rw [h, sub_self])
  have hbp : b ≠ p := by
    intro h
    rw [h, sub_self, map_zero] at hfb
    exact lt_irrefl _ hfb
  obtain ⟨t, ht⟩ := exists_smul_of_cross2_eq_zero hA h0
  have hft : f (b - p) = t * f (a - p) := by
    rw [ht, map_smul, smul_eq_mul]
  have htpos : 0 < t := by
    by_contra hcon
    have hle : t ≤ 0 := not_lt.mp hcon
    nlinarith
  rcases lt_trichotomy t 1 with h1 | h1 | h1
  · apply hconv b hb
    have hseg : b ∈ segment ℝ p a := by
      refine ⟨1 - t, t, by linarith, htpos.le, by ring, ?_⟩
      have e : b = p + t • (a - p) := by
        rw [← ht]
        abel
      rw [e]
      module
    exact segment_subset_convexHull
      (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hbp.symm, hp⟩))
      (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hab, ha⟩)) hseg
  · rw [h1, one_smul] at ht
    exact hab (sub_left_inj.mp ht).symm
  · apply hconv a ha
    have hseg : a ∈ segment ℝ p b := by
      refine ⟨1 - t⁻¹, t⁻¹, ?_, (inv_pos.mpr htpos).le, by ring, ?_⟩
      · have h2 : t⁻¹ < 1 := inv_lt_one_of_one_lt₀ h1
        linarith
      · have e : a = p + t⁻¹ • (b - p) := by
          rw [ht, smul_smul, inv_mul_cancel₀ (ne_of_gt htpos), one_smul]
          abel
        rw [e]
        module
    exact segment_subset_convexHull
      (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hap.symm, hp⟩))
      (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hab.symm, hb⟩)) hseg

/-- In an open half plane the relation `0 < cross2 A B` is transitive. -/
theorem cross_trans (f : Pt →L[ℝ] ℝ) {A B D : Pt} (hA : 0 < f A) (hB : 0 < f B) (hD : 0 < f D)
    (hAB : 0 < cross2 A B) (hBD : 0 < cross2 B D) : 0 < cross2 A D := by
  have h := congrArg f (cross2_three A B D)
  simp only [map_add, map_smul, smul_eq_mul] at h
  have h1 : 0 < cross2 B D * f A + cross2 A B * f D := add_pos (mul_pos hBD hA) (mul_pos hAB hD)
  rw [← h] at h1
  exact pos_of_mul_pos_left h1 hB.le

/-- The number of points of `T` that come before `a` in the angular order around `p`. -/
noncomputable def ark (p : Pt) (T : Finset Pt) (a : Pt) : ℕ :=
  (T.filter (fun x => 0 < cross2 (x - p) (a - p))).card

theorem ark_lt {p : Pt} {T : Finset Pt} (f : Pt →L[ℝ] ℝ) (hf : ∀ a ∈ T, 0 < f (a - p))
    {a b : Pt} (ha : a ∈ T) (hb : b ∈ T) (hab : 0 < cross2 (a - p) (b - p)) :
    ark p T a < ark p T b := by
  unfold ark
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · refine ⟨a, ?_, ?_⟩
    · rw [Finset.mem_filter]
      exact ⟨ha, hab⟩
    · rw [Finset.mem_filter, cross2_self]
      exact fun h => lt_irrefl _ h.2
  · intro x hx
    rw [Finset.mem_filter] at hx ⊢
    exact ⟨hx.1, cross_trans f (hf x hx.1) (hf a ha) (hf b hb) hx.2 hab⟩

theorem ark_lt_card {p : Pt} {T : Finset Pt} {a : Pt} (ha : a ∈ T) : ark p T a < T.card := by
  unfold ark
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)]
  refine ⟨a, ha, ?_⟩
  rw [Finset.mem_filter, cross2_self]
  exact fun h => lt_irrefl _ h.2

/-- A convex combination of three points of a convex set. -/
theorem convex_three {s : Set Pt} (hs : Convex ℝ s) {x y z : Pt} (hx : x ∈ s) (hy : y ∈ s)
    (hz : z ∈ s) {α β γ : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (h1 : α + β + γ = 1) :
    α • x + β • y + γ • z ∈ s := by
  rcases eq_or_lt_of_le (add_nonneg hβ hγ) with h0 | hpos
  · have hβ0 : β = 0 := by linarith
    have hγ0 : γ = 0 := by linarith
    have hα1 : α = 1 := by linarith
    rw [hβ0, hγ0, hα1]
    simpa using hx
  · have hne : β + γ ≠ 0 := ne_of_gt hpos
    have hq : (β / (β + γ)) • y + (γ / (β + γ)) • z ∈ s :=
      hs hy hz (div_nonneg hβ hpos.le) (div_nonneg hγ hpos.le)
        (by rw [← add_div, div_self hne])
    have h := hs hx hq hα hpos.le (by linarith)
    have e1 : (β + γ) * (β / (β + γ)) = β := by field_simp
    have e2 : (β + γ) * (γ / (β + γ)) = γ := by field_simp
    rw [smul_add, smul_smul, smul_smul, e1, e2, ← add_assoc] at h
    exact h

/-- Three points `a, b, c` of a set in strictly convex position that are in angular order around
a fourth point `p` of the set form a counterclockwise triangle: otherwise `b` would be in the
triangle `p a c`. -/
theorem ccw_of_angular {C : Finset Pt}
    (hconv : ∀ c ∈ C, c ∉ convexHull ℝ (↑(C.erase c) : Set Pt)) {p a b c : Pt}
    (hp : p ∈ C) (ha : a ∈ C) (hb : b ∈ C) (hc : c ∈ C)
    (hab : 0 < cross2 (a - p) (b - p)) (hbc : 0 < cross2 (b - p) (c - p))
    (hac : 0 < cross2 (a - p) (c - p)) :
    0 < cross2 (b - a) (c - a) := by
  by_contra hcon
  have hle : cross2 (b - a) (c - a) ≤ 0 := not_lt.mp hcon
  have hexp : cross2 (b - a) (c - a) =
      cross2 (a - p) (b - p) + cross2 (b - p) (c - p) - cross2 (a - p) (c - p) := by
    simp only [cross2, PiLp.sub_apply]
    ring
  have hbp : b ≠ p := by
    intro h
    rw [h, sub_self, cross2_zero_right] at hab
    exact lt_irrefl _ hab
  have hba : b ≠ a := by
    intro h
    rw [h, cross2_self] at hab
    exact lt_irrefl _ hab
  have hbc' : b ≠ c := by
    intro h
    rw [h, cross2_self] at hbc
    exact lt_irrefl _ hbc
  have hvec := cross2_three (a - p) (b - p) (c - p)
  obtain ⟨X, hX⟩ : ∃ X, X = cross2 (a - p) (b - p) := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = cross2 (b - p) (c - p) := ⟨_, rfl⟩
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = cross2 (a - p) (c - p) := ⟨_, rfl⟩
  rw [← hX, ← hY, ← hZ] at hvec hexp
  rw [← hX] at hab
  rw [← hY] at hbc
  rw [← hZ] at hac
  have hZ' : Z ≠ 0 := ne_of_gt hac
  have h0 := congrArg (fun q : Pt => q 0) hvec
  have h1 := congrArg (fun q : Pt => q 1) hvec
  simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul] at h0 h1
  have hb_eq : b = (1 - Y / Z - X / Z) • p + (Y / Z) • a + (X / Z) • c := by
    apply pt_ext
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      field_simp
      linear_combination h0
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      field_simp
      linear_combination h1
  have hsum : (Y + X) / Z ≤ 1 := (div_le_one hac).mpr (by linarith)
  rw [add_div] at hsum
  have key : (1 - Y / Z - X / Z) • p + (Y / Z) • a + (X / Z) • c ∈
      convexHull ℝ (↑(C.erase b) : Set Pt) :=
    convex_three (convex_convexHull ℝ _)
      (subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hbp.symm, hp⟩)))
      (subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hba.symm, ha⟩)))
      (subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hbc'.symm, hc⟩)))
      (by linarith) (div_pos hbc hac).le (div_pos hab hac).le (by ring)
  rw [← hb_eq] at key
  exact hconv b hb key

/-- The enumeration: `p` first, then the points of `T` by their angular rank around `p`. -/
noncomputable def enumW (p : Pt) (T : Finset Pt) (i : ℕ) : Pt :=
  if h : ∃ a, a ∈ T ∧ ark p T a + 1 = i then h.choose else p

theorem enumW_spec {p : Pt} {T : Finset Pt} {i : ℕ} (h : ∃ a, a ∈ T ∧ ark p T a + 1 = i) :
    enumW p T i ∈ T ∧ ark p T (enumW p T i) + 1 = i := by
  unfold enumW
  rw [dif_pos h]
  exact h.choose_spec

theorem enumW_zero (p : Pt) (T : Finset Pt) : enumW p T 0 = p := by
  unfold enumW
  rw [dif_neg]
  rintro ⟨a, -, h⟩
  omega

/-- A finite set in strictly convex position has a counterclockwise enumeration on the window
`0, ..., C.card - 1`. -/
theorem exists_window (C : Finset Pt)
    (hconv : ∀ c ∈ C, c ∉ convexHull ℝ (↑(C.erase c) : Set Pt)) (h3 : 3 ≤ C.card) :
    ∃ w : ℕ → Pt, (∀ i, i < C.card → w i ∈ C) ∧ (∀ c ∈ C, ∃ i, i < C.card ∧ w i = c) ∧
      ∀ i j k, i < j → j < k → k < C.card → 0 < cross2 (w j - w i) (w k - w i) := by
  obtain ⟨p, hp⟩ : ∃ p, p ∈ C := Finset.card_pos.mp (by omega)
  obtain ⟨f, hf⟩ := exists_sep C hconv hp
  obtain ⟨T, hT⟩ : ∃ T, T = C.erase p := ⟨_, rfl⟩
  have hcardT : T.card + 1 = C.card := by
    rw [hT, Finset.card_erase_of_mem hp]
    omega
  rw [← hT] at hf
  have hTC : ∀ a ∈ T, a ∈ C := by
    intro a ha
    rw [hT] at ha
    exact Finset.mem_of_mem_erase ha
  have hcross : ∀ a ∈ T, ∀ b ∈ T, ark p T a < ark p T b → 0 < cross2 (a - p) (b - p) := by
    intro a ha b hb hlt
    have hab : a ≠ b := by
      intro h
      rw [h] at hlt
      exact lt_irrefl _ hlt
    have hne := cross_ne_zero_of_convex hconv f hp (hTC a ha) (hTC b hb) hab (hf a ha) (hf b hb)
    rcases lt_or_gt_of_ne hne with h | h
    · have h' : 0 < cross2 (b - p) (a - p) := by
        rw [cross2_swap]
        linarith
      have h2 := ark_lt f hf hb ha h'
      omega
    · exact h
  have hinj : ∀ a ∈ T, ∀ b ∈ T, ark p T a = ark p T b → a = b := by
    intro a ha b hb heq
    by_contra hab
    have hne := cross_ne_zero_of_convex hconv f hp (hTC a ha) (hTC b hb) hab (hf a ha) (hf b hb)
    rcases lt_or_gt_of_ne hne with h | h
    · have h' : 0 < cross2 (b - p) (a - p) := by
        rw [cross2_swap]
        linarith
      have h2 := ark_lt f hf hb ha h'
      omega
    · have h2 := ark_lt f hf ha hb h
      omega
  have himg : T.image (ark p T) = Finset.range T.card := by
    apply Finset.eq_of_subset_of_card_le
    · intro i hi
      rw [Finset.mem_image] at hi
      obtain ⟨a, ha, rfl⟩ := hi
      rw [Finset.mem_range]
      exact ark_lt_card ha
    · have hinj' : Set.InjOn (ark p T) ↑T := by
        intro a ha b hb hab
        exact hinj a (Finset.mem_coe.mp ha) b (Finset.mem_coe.mp hb) hab
      simp only [Finset.card_range, Finset.card_image_of_injOn hinj', le_refl]
  have hsurj : ∀ i, i < T.card → ∃ a, a ∈ T ∧ ark p T a = i := by
    intro i hi
    have h : i ∈ T.image (ark p T) := by
      rw [himg]
      exact Finset.mem_range.mpr hi
    rw [Finset.mem_image] at h
    obtain ⟨a, ha, hai⟩ := h
    exact ⟨a, ha, hai⟩
  have hspec : ∀ i, 1 ≤ i → i < C.card →
      enumW p T i ∈ T ∧ ark p T (enumW p T i) + 1 = i := by
    intro i h1 hi
    obtain ⟨a, ha, hai⟩ := hsurj (i - 1) (by omega)
    exact enumW_spec ⟨a, ha, by omega⟩
  refine ⟨enumW p T, ?_, ?_, ?_⟩
  · intro i hi
    rcases Nat.eq_zero_or_pos i with h0 | h0
    · rw [h0, enumW_zero]
      exact hp
    · exact hTC _ (hspec i h0 hi).1
  · intro c hc
    by_cases hcp : c = p
    · exact ⟨0, by omega, by rw [enumW_zero, hcp]⟩
    · have hcT : c ∈ T := by
        rw [hT]
        exact Finset.mem_erase.mpr ⟨hcp, hc⟩
      have hlt := ark_lt_card (p := p) hcT
      have hs := hspec (ark p T c + 1) (by omega) (by omega)
      exact ⟨ark p T c + 1, by omega, hinj _ hs.1 _ hcT (by omega)⟩
  · intro i j k hij hjk hk
    have hj := hspec j (by omega) (by omega)
    have hkk := hspec k (by omega) hk
    have hjk' : 0 < cross2 (enumW p T j - p) (enumW p T k - p) :=
      hcross _ hj.1 _ hkk.1 (by omega)
    rcases Nat.eq_zero_or_pos i with h0 | h0
    · rw [h0, enumW_zero]
      exact hjk'
    · have hi := hspec i h0 (by omega)
      have hij' := hcross _ hi.1 _ hj.1 (by omega)
      have hik' := hcross _ hi.1 _ hkk.1 (by omega)
      exact ccw_of_angular hconv hp (hTC _ hi.1) (hTC _ hj.1) (hTC _ hkk.1) hij' hjk' hik'

/-- A sequence that is counterclockwise on the window `0, ..., n - 1` gives a polygon when it is
continued with period `n`. -/
theorem ccw_of_window {n : ℕ} {w : ℕ → Pt} (hn : 0 < n)
    (hw : ∀ i j k, i < j → j < k → k < n → 0 < cross2 (w j - w i) (w k - w i)) :
    CcwPolygon n (fun i => w (i % n)) := by
  constructor
  · intro i
    simp only [Nat.add_mod_right]
  · intro i j k hij hjk hk
    have hdm := Nat.div_add_mod i n
    have hr := Nat.mod_lt i hn
    obtain ⟨q, hq⟩ : ∃ q, q = i / n := ⟨_, rfl⟩
    obtain ⟨r, hr'⟩ : ∃ r, r = i % n := ⟨_, rfl⟩
    rw [← hq, ← hr'] at hdm
    rw [← hr'] at hr
    obtain ⟨J, hJ, hJ1, hJ2⟩ : ∃ J, j = n * q + J ∧ r < J ∧ J < r + n :=
      ⟨j - n * q, by omega, by omega, by omega⟩
    obtain ⟨K, hK, hK1, hK2⟩ : ∃ K, k = n * q + K ∧ J < K ∧ K < r + n :=
      ⟨k - n * q, by omega, by omega, by omega⟩
    have ei : i % n = r := hr'.symm
    have ej : j % n = J % n := by rw [hJ, Nat.mul_add_mod]
    have ek : k % n = K % n := by rw [hK, Nat.mul_add_mod]
    show 0 < cross2 (w (j % n) - w (i % n)) (w (k % n) - w (i % n))
    rw [ei, ej, ek]
    rcases Nat.lt_or_ge J n with hJn | hJn
    · rw [Nat.mod_eq_of_lt hJn]
      rcases Nat.lt_or_ge K n with hKn | hKn
      · rw [Nat.mod_eq_of_lt hKn]
        exact hw r J K hJ1 hK1 hKn
      · have e : K % n = K - n := by
          rw [Nat.mod_eq_sub_mod hKn, Nat.mod_eq_of_lt (by omega)]
        rw [e, cross2_cyc (w (K - n)) (w r) (w J)]
        exact hw (K - n) r J (by omega) hJ1 hJn
    · have eJ : J % n = J - n := by
        rw [Nat.mod_eq_sub_mod hJn, Nat.mod_eq_of_lt (by omega)]
      have eK : K % n = K - n := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [eJ, eK, cross2_cyc (w (K - n)) (w r) (w (J - n)),
        cross2_cyc (w (J - n)) (w (K - n)) (w r)]
      exact hw (J - n) (K - n) r (by omega) (by omega) hr

/-- `v` lists the points of `C` counterclockwise, once per period `C.card`. -/
structure IsCcwEnum (C : Finset Pt) (v : ℕ → Pt) : Prop where
  poly : CcwPolygon C.card v
  mem : ∀ i, v i ∈ C
  surj : ∀ c ∈ C, ∃ i, i < C.card ∧ v i = c

/-- A finite set in strictly convex position with at least three points has a counterclockwise
enumeration. -/
theorem exists_ccw_enum (C : Finset Pt)
    (hconv : ∀ c ∈ C, c ∉ convexHull ℝ (↑(C.erase c) : Set Pt)) (h3 : 3 ≤ C.card) :
    ∃ v : ℕ → Pt, IsCcwEnum C v := by
  obtain ⟨w, hmem, hsurj, hccw⟩ := exists_window C hconv h3
  refine ⟨fun i => w (i % C.card), ccw_of_window (by omega) hccw, ?_, ?_⟩
  · intro i
    exact hmem _ (Nat.mod_lt _ (by omega))
  · intro c hc
    obtain ⟨i, hi, hic⟩ := hsurj c hc
    refine ⟨i, hi, ?_⟩
    show w (i % C.card) = c
    rw [Nat.mod_eq_of_lt hi]
    exact hic

/-! ## 5. (R-odd), without angles -/

/-- (R-odd) for every counterclockwise enumeration. -/
theorem R_odd_enum (C : Finset Pt) (hodd : Odd C.card) (h3 : 3 ≤ C.card)
    (hD : (C.offDiag.image (fun p => dist p.1 p.2)).card ≤ C.card / 2)
    {v : ℕ → Pt} (hv : IsCcwEnum C v) :
    Equichordal v := by
  obtain ⟨N, hN⟩ := hodd
  have hpoly : CcwPolygon (2 * N + 1) v := by
    rw [← hN]
    exact hv.poly
  refine hpoly.odd_equichordal (by omega) (C.offDiag.image (fun p => dist p.1 p.2)) ?_ (by omega)
  intro i j hij hj
  rw [Finset.mem_image]
  refine ⟨(v i, v j), ?_, rfl⟩
  rw [Finset.mem_offDiag]
  exact ⟨hv.mem i, hv.mem j, hpoly.ne (by omega) hij hj⟩

/-- **(R-odd).** A finite planar set in strictly convex position with an odd number
`2 m + 1 ≥ 3` of points and at most `m` distinct distances is equichordal in its
counterclockwise order: `|v_i v_{i+k}| = |v_0 v_k|` for all `i` and `k`.
(Altman's equality case; Theorem O of `equality-cases.md`.) -/
theorem R_odd (C : Finset Pt)
    (hconv : ∀ c ∈ C, c ∉ convexHull ℝ (↑(C.erase c) : Set Pt))
    (hodd : Odd C.card) (h3 : 3 ≤ C.card)
    (hD : (C.offDiag.image (fun p => dist p.1 p.2)).card ≤ C.card / 2) :
    ∃ v : ℕ → Pt, IsCcwEnum C v ∧ Equichordal v := by
  obtain ⟨v, hv⟩ := exists_ccw_enum C hconv h3
  exact ⟨v, hv, R_odd_enum C hodd h3 hD hv⟩

/-! ## 6. The circle lemma: what follows from it

The statement of the circle lemma (`equichordal_circle` of `Statements.lean`) is the proposition
`CircleLemma`. The two results that follow from it are first proved with `CircleLemma` as a
hypothesis. The circle lemma itself is proved in section 7, and section 8 removes the
hypothesis. -/

/-- `C` consists of the vertices number `0, 1, ..., k - 1` of a regular `N`-gon: with centre `c`,
radius `ρ > 0` and phase `θ`, the vertex number `j` is
`(c 0 + ρ cos (θ + 2 π j / N), c 1 + ρ sin (θ + 2 π j / N))`.
`IsRegularArc N N C` says that `C` is the vertex set of a regular `N`-gon;
`IsRegularArc (N + 1) N C` says that `C` is a regular `(N + 1)`-gon with one vertex removed. -/
def IsRegularArc (N k : ℕ) (C : Finset Pt) : Prop :=
  ∃ c : Pt, ∃ ρ θ : ℝ, 0 < ρ ∧ ∀ p : Pt, p ∈ C ↔ ∃ j, j < k ∧
    p 0 = c 0 + ρ * Real.cos (θ + 2 * Real.pi * j / N) ∧
    p 1 = c 1 + ρ * Real.sin (θ + 2 * Real.pi * j / N)

/-- The statement of the circle lemma (`equichordal_circle` of `Statements.lean`): an
equichordal strictly convex polygon with `n ≥ 3` vertices is a regular `n`-gon, and the
counterclockwise enumeration `v` is the standard one. -/
def CircleLemma : Prop :=
  ∀ (n : ℕ) (v : ℕ → Pt), 3 ≤ n → CcwPolygon n v → Equichordal v →
    ∃ c : Pt, ∃ ρ θ : ℝ, 0 < ρ ∧ ∀ i : ℕ,
      v i 0 = c 0 + ρ * Real.cos (θ + 2 * Real.pi * i / n) ∧
      v i 1 = c 1 + ρ * Real.sin (θ + 2 * Real.pi * i / n)

/-- A set whose counterclockwise enumeration is the standard enumeration of a regular polygon
is the vertex set of that polygon. -/
theorem isRegularArc_of_circle {C : Finset Pt} {v : ℕ → Pt} (hv : IsCcwEnum C v)
    (hcirc : ∃ c : Pt, ∃ ρ θ : ℝ, 0 < ρ ∧ ∀ i : ℕ,
      v i 0 = c 0 + ρ * Real.cos (θ + 2 * Real.pi * i / C.card) ∧
      v i 1 = c 1 + ρ * Real.sin (θ + 2 * Real.pi * i / C.card)) :
    IsRegularArc C.card C.card C := by
  obtain ⟨c, ρ, θ, hρ, h⟩ := hcirc
  refine ⟨c, ρ, θ, hρ, fun p => ⟨fun hp => ?_, fun hp => ?_⟩⟩
  · obtain ⟨i, hi, rfl⟩ := hv.surj p hp
    exact ⟨i, hi, (h i).1, (h i).2⟩
  · obtain ⟨j, hj, h0, h1⟩ := hp
    have e : p = v j := pt_ext (by rw [h0, (h j).1]) (by rw [h1, (h j).2])
    rw [e]
    exact hv.mem j

/-- The circle lemma, set form, from `CircleLemma`. -/
theorem equichordal_isRegular_of_circleLemma (hcl : CircleLemma) {C : Finset Pt} {v : ℕ → Pt}
    (h3 : 3 ≤ C.card) (hv : IsCcwEnum C v) (heq : Equichordal v) :
    IsRegularArc C.card C.card C :=
  isRegularArc_of_circle hv (hcl C.card v h3 hv.poly heq)

/-- **(R-odd), with coordinates, from `CircleLemma`.** A finite planar set in strictly convex
position with an odd number `2 m + 1 ≥ 3` of points and at most `m` distinct distances is the
vertex set of a regular polygon. -/
theorem R_odd_regular_of_circleLemma (hcl : CircleLemma) (C : Finset Pt)
    (hconv : ∀ c ∈ C, c ∉ convexHull ℝ (↑(C.erase c) : Set Pt))
    (hodd : Odd C.card) (h3 : 3 ≤ C.card)
    (hD : (C.offDiag.image (fun p => dist p.1 p.2)).card ≤ C.card / 2) :
    IsRegularArc C.card C.card C := by
  obtain ⟨v, hv, heq⟩ := R_odd C hconv hodd h3 hD
  exact equichordal_isRegular_of_circleLemma hcl h3 hv heq

/-! ## 7. The circle lemma (experiment E-82)

A strictly convex counterclockwise polygon in which the length of a chord depends only on its
span is a regular polygon, listed counterclockwise. Proof:
1. all sides have one length, all chords of span 2 have one length and all triangles
   `v i, v (i+1), v (i+2)` are counterclockwise, so one rotation `(p, -q; q, p)` with `q > 0`
   takes each edge vector to the next one (`ec_real_rotation`);
2. the rotation has a fixed point `c`, and `v (i+1) - c` is the rotation of `v i - c`
   (`ec_real_centre`);
3. so `v i = c + ρ (cos (θ + i φ), sin (θ + i φ))` with `0 < φ ≤ π` (`ec_real_angles`);
4. `v n = v 0` gives `sin (n φ / 2) = 0`, and the counterclockwise triangles `v 0, v j, v (j+1)`
   give `sin (j φ / 2) sin ((j+1) φ / 2) > 0`, hence `j φ / 2 < π` for `j < n`, hence
   `n φ / 2 = π` (`ec_real_close`). -/

/-! ### 7.1 Tools -/

/-- The squared distance of two points in coordinates. -/
theorem ec_dist_sq (p q : Pt) : dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]

/-- A unit vector is `(cos θ, sin θ)` for some `θ`. -/
theorem ec_exists_angle {x y : ℝ} (h : x ^ 2 + y ^ 2 = 1) :
    ∃ θ : ℝ, Real.cos θ = x ∧ Real.sin θ = y := by
  have hx : |x| ≤ 1 := (sq_le_one_iff_abs_le_one x).mp (by nlinarith [sq_nonneg y])
  obtain ⟨hx1, hx2⟩ := abs_le.mp hx
  rcases le_total 0 y with hy | hy
  · refine ⟨Real.arccos x, Real.cos_arccos hx1 hx2, ?_⟩
    have e : 1 - x ^ 2 = y ^ 2 := by linarith
    rw [Real.sin_arccos, e, Real.sqrt_sq hy]
  · refine ⟨-Real.arccos x, ?_, ?_⟩
    · rw [Real.cos_neg, Real.cos_arccos hx1 hx2]
    · have e : 1 - x ^ 2 = (-y) ^ 2 := by
        rw [neg_sq]
        linarith
      rw [Real.sin_neg, Real.sin_arccos, e, Real.sqrt_sq (by linarith), neg_neg]

/-- `sin 2A + sin 2B - sin 2(A+B) = 4 sin A sin B sin (A+B)`. -/
theorem ec_trig (A B : ℝ) :
    Real.sin (2 * A) + Real.sin (2 * B) - Real.sin (2 * (A + B)) =
      4 * Real.sin A * Real.sin B * Real.sin (A + B) := by
  rw [Real.sin_two_mul, Real.sin_two_mul, Real.sin_two_mul, Real.sin_add, Real.cos_add]
  linear_combination (-2 * Real.sin A * Real.cos A) * Real.sin_sq_add_cos_sq B +
    (-2 * Real.sin B * Real.cos B) * Real.sin_sq_add_cos_sq A

/-- Twice the signed area of the triangle with vertices at the angles `θ`, `θ + 2B`,
`θ + 2(A+B)` of a circle of radius `ρ`. -/
theorem ec_cross_formula (c0 c1 ρ θ A B : ℝ) :
    (c0 + ρ * Real.cos (θ + 2 * B) - (c0 + ρ * Real.cos θ)) *
        (c1 + ρ * Real.sin (θ + 2 * (A + B)) - (c1 + ρ * Real.sin θ)) -
      (c1 + ρ * Real.sin (θ + 2 * B) - (c1 + ρ * Real.sin θ)) *
        (c0 + ρ * Real.cos (θ + 2 * (A + B)) - (c0 + ρ * Real.cos θ))
      = ρ ^ 2 * (4 * Real.sin A * Real.sin B * Real.sin (A + B)) := by
  have h1 : Real.sin (θ + 2 * (A + B) - (θ + 2 * B)) + Real.sin (θ + 2 * B - θ)
      - Real.sin (θ + 2 * (A + B) - θ) = 4 * Real.sin A * Real.sin B * Real.sin (A + B) := by
    have h := ec_trig A B
    have e1 : θ + 2 * (A + B) - (θ + 2 * B) = 2 * A := by ring
    have e2 : θ + 2 * B - θ = 2 * B := by ring
    have e3 : θ + 2 * (A + B) - θ = 2 * (A + B) := by ring
    rw [e1, e2, e3]
    exact h
  rw [Real.sin_sub, Real.sin_sub, Real.sin_sub] at h1
  linear_combination (ρ ^ 2) * h1

/-- If `(a, b)` has squared length `s2 > 0` and `(a', b')` has inner product `P` and cross
product `Q` with it, then `(a', b')` is the image of `(a, b)` under the matrix
`(P, -Q; Q, P) / s2`. -/
theorem ec_rot_step {a b a' b' s2 P Q : ℝ} (hs : 0 < s2)
    (h1 : a ^ 2 + b ^ 2 = s2) (hP : a * a' + b * b' = P) (hQ : a * b' - b * a' = Q) :
    a' = P / s2 * a - Q / s2 * b ∧ b' = Q / s2 * a + P / s2 * b := by
  have hne : s2 ≠ 0 := hs.ne'
  have e1 : a' * s2 = P * a - Q * b := by linear_combination a * hP - b * hQ - a' * h1
  have e2 : b' * s2 = Q * a + P * b := by linear_combination a * hQ + b * hP - b' * h1
  constructor
  · have h : a' = (P * a - Q * b) / s2 := by
      rw [eq_div_iff hne]
      exact e1
    rw [h]
    ring
  · have h : b' = (Q * a + P * b) / s2 := by
      rw [eq_div_iff hne]
      exact e2
    rw [h]
    ring

/-! ### 7.2 The four steps, for two real sequences `x`, `y` (the coordinates of the vertices) -/

/-- Step 1: one rotation takes each edge vector to the next one. -/
theorem ec_real_rotation (x y : ℕ → ℝ)
    (hS : ∀ i, (x (i + 1) - x i) ^ 2 + (y (i + 1) - y i) ^ 2
      = (x 1 - x 0) ^ 2 + (y 1 - y 0) ^ 2)
    (hD : ∀ i, (x (i + 2) - x i) ^ 2 + (y (i + 2) - y i) ^ 2
      = (x 2 - x 0) ^ 2 + (y 2 - y 0) ^ 2)
    (hC : ∀ i, 0 < (x (i + 1) - x i) * (y (i + 2) - y (i + 1))
      - (y (i + 1) - y i) * (x (i + 2) - x (i + 1))) :
    ∃ p q : ℝ, 0 < q ∧ p ^ 2 + q ^ 2 = 1 ∧ 0 < (x 1 - x 0) ^ 2 + (y 1 - y 0) ^ 2 ∧ ∀ i,
      x (i + 2) - x (i + 1) = p * (x (i + 1) - x i) - q * (y (i + 1) - y i) ∧
      y (i + 2) - y (i + 1) = q * (x (i + 1) - x i) + p * (y (i + 1) - y i) := by
  have hC0 : 0 < (x 1 - x 0) * (y 2 - y 1) - (y 1 - y 0) * (x 2 - x 1) := by
    have h0 := hC 0
    simp only [zero_add] at h0
    exact h0
  have hs2raw : 0 < (x 1 - x 0) ^ 2 + (y 1 - y 0) ^ 2 := by
    by_contra hcon
    have ha : x 1 - x 0 = 0 := by
      have h : (x 1 - x 0) ^ 2 ≤ 0 := by nlinarith [sq_nonneg (y 1 - y 0)]
      exact (pow_eq_zero_iff two_ne_zero).mp (le_antisymm h (sq_nonneg _))
    have hb : y 1 - y 0 = 0 := by
      have h : (y 1 - y 0) ^ 2 ≤ 0 := by nlinarith [sq_nonneg (x 1 - x 0)]
      exact (pow_eq_zero_iff two_ne_zero).mp (le_antisymm h (sq_nonneg _))
    rw [ha, hb] at hC0
    simp at hC0
  obtain ⟨s2, hs2def⟩ : ∃ s2 : ℝ, (x 1 - x 0) ^ 2 + (y 1 - y 0) ^ 2 = s2 := ⟨_, rfl⟩
  obtain ⟨D, hDdef⟩ : ∃ D : ℝ, (x 2 - x 0) ^ 2 + (y 2 - y 0) ^ 2 = D := ⟨_, rfl⟩
  obtain ⟨Q, hQdef⟩ : ∃ Q : ℝ, (x 1 - x 0) * (y 2 - y 1) - (y 1 - y 0) * (x 2 - x 1) = Q :=
    ⟨_, rfl⟩
  have hs2 : 0 < s2 := by
    rw [← hs2def]
    exact hs2raw
  have hQpos : 0 < Q := by
    rw [← hQdef]
    exact hC0
  have hS' : ∀ i, (x (i + 1) - x i) ^ 2 + (y (i + 1) - y i) ^ 2 = s2 :=
    fun i => (hS i).trans hs2def
  have hD' : ∀ i, (x (i + 2) - x i) ^ 2 + (y (i + 2) - y i) ^ 2 = D :=
    fun i => (hD i).trans hDdef
  -- the inner product of consecutive edges is constant
  have hP : ∀ i, (x (i + 1) - x i) * (x (i + 2) - x (i + 1))
      + (y (i + 1) - y i) * (y (i + 2) - y (i + 1)) = (D - 2 * s2) / 2 := by
    intro i
    have h1 := hS' i
    have h2 : (x (i + 2) - x (i + 1)) ^ 2 + (y (i + 2) - y (i + 1)) ^ 2 = s2 := hS' (i + 1)
    have h3 := hD' i
    linear_combination (1 / 2 : ℝ) * h3 - (1 / 2 : ℝ) * h1 - (1 / 2 : ℝ) * h2
  -- the square of the cross product of consecutive edges is constant (Lagrange's identity)
  have hL : ∀ i, ((x (i + 1) - x i) * (y (i + 2) - y (i + 1))
      - (y (i + 1) - y i) * (x (i + 2) - x (i + 1))) ^ 2
      = s2 ^ 2 - ((D - 2 * s2) / 2) ^ 2 := by
    intro i
    have h1 := hS' i
    have h2 : (x (i + 2) - x (i + 1)) ^ 2 + (y (i + 2) - y (i + 1)) ^ 2 = s2 := hS' (i + 1)
    have h3 := hP i
    linear_combination ((x (i + 2) - x (i + 1)) ^ 2 + (y (i + 2) - y (i + 1)) ^ 2) * h1
      + s2 * h2
      - ((x (i + 1) - x i) * (x (i + 2) - x (i + 1))
          + (y (i + 1) - y i) * (y (i + 2) - y (i + 1)) + (D - 2 * s2) / 2) * h3
  have hL0 : Q ^ 2 = s2 ^ 2 - ((D - 2 * s2) / 2) ^ 2 := by
    have h0 := hL 0
    simp only [zero_add] at h0
    rw [hQdef] at h0
    exact h0
  -- so the cross product itself is constant, being positive
  have hQ : ∀ i, (x (i + 1) - x i) * (y (i + 2) - y (i + 1))
      - (y (i + 1) - y i) * (x (i + 2) - x (i + 1)) = Q := by
    intro i
    have hpos := hC i
    have hsq : ((x (i + 1) - x i) * (y (i + 2) - y (i + 1))
        - (y (i + 1) - y i) * (x (i + 2) - x (i + 1))) ^ 2 = Q ^ 2 := by
      rw [hL i, hL0]
    have habs := (sq_eq_sq_iff_abs_eq_abs _ _).mp hsq
    rw [abs_of_pos hpos, abs_of_pos hQpos] at habs
    exact habs
  have hne : s2 ≠ 0 := hs2.ne'
  refine ⟨(D - 2 * s2) / 2 / s2, Q / s2, div_pos hQpos hs2, ?_, hs2raw, ?_⟩
  · have h0' : ((D - 2 * s2) / 2) ^ 2 + Q ^ 2 = s2 ^ 2 := by linarith
    rw [div_pow ((D - 2 * s2) / 2) s2, div_pow Q s2, ← add_div, h0',
      div_self (pow_ne_zero 2 hne)]
  · intro i
    exact ec_rot_step hs2 (hS' i) (hP i) (hQ i)

/-- Step 2: the fixed point of the rotation. -/
theorem ec_real_centre (x y : ℕ → ℝ) {p q : ℝ} (hq : 0 < q) (hpq : p ^ 2 + q ^ 2 = 1)
    (h01 : 0 < (x 1 - x 0) ^ 2 + (y 1 - y 0) ^ 2)
    (hrot : ∀ i,
      x (i + 2) - x (i + 1) = p * (x (i + 1) - x i) - q * (y (i + 1) - y i) ∧
      y (i + 2) - y (i + 1) = q * (x (i + 1) - x i) + p * (y (i + 1) - y i)) :
    ∃ c0 c1 ρ : ℝ, 0 < ρ ∧ (x 0 - c0) ^ 2 + (y 0 - c1) ^ 2 = ρ ^ 2 ∧ ∀ i,
      x (i + 1) - c0 = p * (x i - c0) - q * (y i - c1) ∧
      y (i + 1) - c1 = q * (x i - c0) + p * (y i - c1) := by
  have hp1 : p < 1 := by nlinarith [mul_pos hq hq]
  have hΔ : 0 < 2 - 2 * p := by linarith
  have hΔne : 2 - 2 * p ≠ 0 := hΔ.ne'
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = ((p - 1) * (x 1 - x 0) + q * (y 1 - y 0)) / (2 - 2 * p) :=
    ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w : ℝ, w = (-q * (x 1 - x 0) + (p - 1) * (y 1 - y 0)) / (2 - 2 * p) :=
    ⟨_, rfl⟩
  have hu' : u * (2 - 2 * p) = (p - 1) * (x 1 - x 0) + q * (y 1 - y 0) := by
    rw [hu, div_mul_cancel₀ _ hΔne]
  have hw' : w * (2 - 2 * p) = -q * (x 1 - x 0) + (p - 1) * (y 1 - y 0) := by
    rw [hw, div_mul_cancel₀ _ hΔne]
  have hb0 : x 1 - x 0 = (p - 1) * u - q * w := by
    have h : (x 1 - x 0) * (2 - 2 * p) = ((p - 1) * u - q * w) * (2 - 2 * p) := by
      linear_combination (-(p - 1)) * hu' + q * hw' - (x 1 - x 0) * hpq
    exact mul_right_cancel₀ hΔne h
  have hb1 : y 1 - y 0 = q * u + (p - 1) * w := by
    have h : (y 1 - y 0) * (2 - 2 * p) = (q * u + (p - 1) * w) * (2 - 2 * p) := by
      linear_combination (-q) * hu' - (p - 1) * hw' - (y 1 - y 0) * hpq
    exact mul_right_cancel₀ hΔne h
  have hρ2 : 0 < u ^ 2 + w ^ 2 := by
    by_contra hcon
    have hu0 : u = 0 := by
      have h : u ^ 2 ≤ 0 := by nlinarith [sq_nonneg w]
      exact (pow_eq_zero_iff two_ne_zero).mp (le_antisymm h (sq_nonneg _))
    have hw0 : w = 0 := by
      have h : w ^ 2 ≤ 0 := by nlinarith [sq_nonneg u]
      exact (pow_eq_zero_iff two_ne_zero).mp (le_antisymm h (sq_nonneg _))
    have ha : x 1 - x 0 = 0 := by
      rw [hb0, hu0, hw0]
      ring
    have hb : y 1 - y 0 = 0 := by
      rw [hb1, hu0, hw0]
      ring
    rw [ha, hb] at h01
    simp at h01
  refine ⟨x 0 - u, y 0 - w, Real.sqrt (u ^ 2 + w ^ 2), Real.sqrt_pos.mpr hρ2, ?_, ?_⟩
  · rw [Real.sq_sqrt hρ2.le]
    ring
  · intro i
    induction i with
    | zero =>
      simp only [zero_add]
      constructor
      · linear_combination hb0
      · linear_combination hb1
    | succ i ih =>
      obtain ⟨ih0, ih1⟩ := ih
      obtain ⟨hr0, hr1⟩ := hrot i
      have e2 : i + 1 + 1 = i + 2 := rfl
      rw [e2]
      constructor
      · linear_combination hr0 + ih0
      · linear_combination hr1 + ih1

/-- Step 3: the vertices in polar form around the centre, with a step angle in `(0, π]`. -/
theorem ec_real_angles (x y : ℕ → ℝ) {p q c0 c1 ρ : ℝ} (hq : 0 < q) (hpq : p ^ 2 + q ^ 2 = 1)
    (hρ : 0 < ρ) (h0 : (x 0 - c0) ^ 2 + (y 0 - c1) ^ 2 = ρ ^ 2)
    (hrec : ∀ i,
      x (i + 1) - c0 = p * (x i - c0) - q * (y i - c1) ∧
      y (i + 1) - c1 = q * (x i - c0) + p * (y i - c1)) :
    ∃ θ φ : ℝ, 0 < φ ∧ φ ≤ Real.pi ∧ ∀ i : ℕ,
      x i = c0 + ρ * Real.cos (θ + i * φ) ∧ y i = c1 + ρ * Real.sin (θ + i * φ) := by
  have hp : |p| ≤ 1 := (sq_le_one_iff_abs_le_one p).mp (by nlinarith [sq_nonneg q])
  obtain ⟨hp1, hp2⟩ := abs_le.mp hp
  have hcφ : Real.cos (Real.arccos p) = p := Real.cos_arccos hp1 hp2
  have hsφ : Real.sin (Real.arccos p) = q := by
    have e : 1 - p ^ 2 = q ^ 2 := by linarith
    rw [Real.sin_arccos, e, Real.sqrt_sq hq.le]
  have hφpos : 0 < Real.arccos p := by
    rw [Real.arccos_pos]
    nlinarith [mul_pos hq hq]
  have hρne : ρ ≠ 0 := hρ.ne'
  have hunit : ((x 0 - c0) / ρ) ^ 2 + ((y 0 - c1) / ρ) ^ 2 = 1 := by
    rw [div_pow, div_pow, ← add_div, h0, div_self (pow_ne_zero 2 hρne)]
  obtain ⟨θ, hcθ, hsθ⟩ := ec_exists_angle hunit
  refine ⟨θ, Real.arccos p, hφpos, Real.arccos_le_pi p, ?_⟩
  intro i
  induction i with
  | zero =>
    simp only [Nat.cast_zero, zero_mul, add_zero]
    rw [hcθ, hsθ, mul_div_cancel₀ _ hρne, mul_div_cancel₀ _ hρne]
    constructor
    · ring
    · ring
  | succ i ih =>
    obtain ⟨ih0, ih1⟩ := ih
    obtain ⟨hr0, hr1⟩ := hrec i
    have e : θ + ((i + 1 : ℕ) : ℝ) * Real.arccos p
        = (θ + (i : ℝ) * Real.arccos p) + Real.arccos p := by
      push_cast
      ring
    rw [e, Real.cos_add (θ + (i : ℝ) * Real.arccos p) (Real.arccos p),
      Real.sin_add (θ + (i : ℝ) * Real.arccos p) (Real.arccos p), hcφ, hsφ]
    constructor
    · linear_combination hr0 + p * ih0 - q * ih1
    · linear_combination hr1 + q * ih0 + p * ih1

/-- Step 4: the polygon closes after exactly one turn, so the step angle is `2 π / n`. -/
theorem ec_real_close (x y : ℕ → ℝ) {n : ℕ} (hn : 3 ≤ n) {c0 c1 ρ θ φ : ℝ} (hρ : 0 < ρ)
    (hφ0 : 0 < φ) (hφπ : φ ≤ Real.pi)
    (hform : ∀ i : ℕ,
      x i = c0 + ρ * Real.cos (θ + i * φ) ∧ y i = c1 + ρ * Real.sin (θ + i * φ))
    (hper : x n = x 0 ∧ y n = y 0)
    (hccw : ∀ j, 1 ≤ j → j + 1 < n →
      0 < (x j - x 0) * (y (j + 1) - y 0) - (y j - y 0) * (x (j + 1) - x 0)) :
    (n : ℝ) * φ = 2 * Real.pi := by
  have hρne : ρ ≠ 0 := hρ.ne'
  have hx0 : x 0 = c0 + ρ * Real.cos θ := by
    have h := (hform 0).1
    simp only [Nat.cast_zero, zero_mul, add_zero] at h
    exact h
  have hy0 : y 0 = c1 + ρ * Real.sin θ := by
    have h := (hform 0).2
    simp only [Nat.cast_zero, zero_mul, add_zero] at h
    exact h
  -- (a) `sin (n φ / 2) = 0`, from `v n = v 0`
  have hsin0 : Real.sin ((n : ℝ) * φ / 2) = 0 := by
    obtain ⟨hx, hy⟩ := hper
    rw [(hform n).1, hx0] at hx
    rw [(hform n).2, hy0] at hy
    have hc : Real.cos (θ + (n : ℝ) * φ) = Real.cos θ :=
      mul_left_cancel₀ hρne (add_left_cancel hx)
    have hs : Real.sin (θ + (n : ℝ) * φ) = Real.sin θ :=
      mul_left_cancel₀ hρne (add_left_cancel hy)
    have h1 : Real.cos (θ + (n : ℝ) * φ - θ) = 1 := by
      rw [Real.cos_sub, hc, hs]
      linarith [Real.sin_sq_add_cos_sq θ]
    have e2 : θ + (n : ℝ) * φ - θ = 2 * ((n : ℝ) * φ / 2) := by ring
    rw [e2, Real.cos_two_mul] at h1
    have h2 : Real.sin ((n : ℝ) * φ / 2) ^ 2 = 0 := by
      linarith [Real.sin_sq_add_cos_sq ((n : ℝ) * φ / 2)]
    exact (pow_eq_zero_iff two_ne_zero).mp h2
  -- (b) the triangles `v 0, v j, v (j+1)`
  have hA0 : 0 < φ / 2 := by linarith
  have hAπ : φ / 2 < Real.pi := by linarith [Real.pi_pos]
  have hsA : 0 < Real.sin (φ / 2) := Real.sin_pos_of_pos_of_lt_pi hA0 hAπ
  have hprod : ∀ j : ℕ, 1 ≤ j → j + 1 < n →
      0 < Real.sin ((j : ℝ) * φ / 2) * Real.sin (φ / 2 + (j : ℝ) * φ / 2) := by
    intro j hj1 hjn
    have h := hccw j hj1 hjn
    have hxj : x j = c0 + ρ * Real.cos (θ + 2 * ((j : ℝ) * φ / 2)) := by
      have e : θ + 2 * ((j : ℝ) * φ / 2) = θ + (j : ℝ) * φ := by ring
      rw [e]
      exact (hform j).1
    have hyj : y j = c1 + ρ * Real.sin (θ + 2 * ((j : ℝ) * φ / 2)) := by
      have e : θ + 2 * ((j : ℝ) * φ / 2) = θ + (j : ℝ) * φ := by ring
      rw [e]
      exact (hform j).2
    have hxj1 : x (j + 1) = c0 + ρ * Real.cos (θ + 2 * (φ / 2 + (j : ℝ) * φ / 2)) := by
      have e : θ + 2 * (φ / 2 + (j : ℝ) * φ / 2) = θ + ((j + 1 : ℕ) : ℝ) * φ := by
        push_cast
        ring
      rw [e]
      exact (hform (j + 1)).1
    have hyj1 : y (j + 1) = c1 + ρ * Real.sin (θ + 2 * (φ / 2 + (j : ℝ) * φ / 2)) := by
      have e : θ + 2 * (φ / 2 + (j : ℝ) * φ / 2) = θ + ((j + 1 : ℕ) : ℝ) * φ := by
        push_cast
        ring
      rw [e]
      exact (hform (j + 1)).2
    rw [hxj, hyj, hxj1, hyj1, hx0, hy0, ec_cross_formula] at h
    by_contra hneg
    have hm := mul_nonneg (mul_pos (pow_pos hρ 2) hsA).le (neg_nonneg.mpr (not_lt.mp hneg))
    linarith
  -- (c) hence `j φ / 2 < π` for `1 ≤ j < n`
  have hlt : ∀ j : ℕ, 1 ≤ j → j < n →
      0 < (j : ℝ) * φ / 2 ∧ (j : ℝ) * φ / 2 < Real.pi := by
    intro j hj1
    induction j, hj1 using Nat.le_induction with
    | base =>
      intro _
      simp only [Nat.cast_one, one_mul]
      exact ⟨hA0, hAπ⟩
    | succ j hj ih =>
      intro hjn
      obtain ⟨ih0, ihπ⟩ := ih (by omega)
      have hp := hprod j hj hjn
      have hsj : 0 < Real.sin ((j : ℝ) * φ / 2) := Real.sin_pos_of_pos_of_lt_pi ih0 ihπ
      have hsj1 : 0 < Real.sin (φ / 2 + (j : ℝ) * φ / 2) := by
        by_contra hneg
        have hm := mul_nonneg hsj.le (neg_nonneg.mpr (not_lt.mp hneg))
        linarith
      have e : ((j + 1 : ℕ) : ℝ) * φ / 2 = φ / 2 + (j : ℝ) * φ / 2 := by
        push_cast
        ring
      rw [e]
      refine ⟨by linarith, ?_⟩
      by_contra hlt
      have hge : Real.pi ≤ φ / 2 + (j : ℝ) * φ / 2 := not_lt.mp hlt
      have h1 : 0 ≤ Real.sin (φ / 2 + (j : ℝ) * φ / 2 - Real.pi) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
      rw [Real.sin_sub_pi] at h1
      linarith
  -- (d) `0 < n φ / 2 < 2 π` and `sin (n φ / 2) = 0`
  obtain ⟨h0, hπ⟩ := hlt (n - 1) (by omega) (by omega)
  have ecast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  rw [ecast] at h0 hπ
  have h3 : (n : ℝ) * φ / 2 - Real.pi = 0 := by
    have hs : Real.sin ((n : ℝ) * φ / 2 - Real.pi) = 0 := by
      rw [Real.sin_sub_pi, hsin0, neg_zero]
    exact (Real.sin_eq_zero_iff_of_lt_of_lt (by linarith) (by linarith)).mp hs
  linarith

/-! ### 7.3 The circle lemma -/

/-- **The circle lemma (O-3 of E-51).** A strictly convex counterclockwise polygon with
`n ≥ 3` vertices in which the length of a chord depends only on its span is a regular `n`-gon:
its vertices are the points `c + ρ (cos (θ + 2 π i / n), sin (θ + 2 π i / n))`. -/
theorem equichordal_circle {n : ℕ} {v : ℕ → Pt} (hn : 3 ≤ n) (hv : CcwPolygon n v)
    (heq : Equichordal v) :
    ∃ c : Pt, ∃ ρ θ : ℝ, 0 < ρ ∧ ∀ i : ℕ,
      v i 0 = c 0 + ρ * Real.cos (θ + 2 * Real.pi * i / n) ∧
      v i 1 = c 1 + ρ * Real.sin (θ + 2 * Real.pi * i / n) := by
  have hS : ∀ i, (v (i + 1) 0 - v i 0) ^ 2 + (v (i + 1) 1 - v i 1) ^ 2
      = (v 1 0 - v 0 0) ^ 2 + (v 1 1 - v 0 1) ^ 2 := by
    intro i
    have h := congrArg (fun t => t ^ 2) (heq i 1)
    simp only [ec_dist_sq] at h
    linear_combination h
  have hD : ∀ i, (v (i + 2) 0 - v i 0) ^ 2 + (v (i + 2) 1 - v i 1) ^ 2
      = (v 2 0 - v 0 0) ^ 2 + (v 2 1 - v 0 1) ^ 2 := by
    intro i
    have h := congrArg (fun t => t ^ 2) (heq i 2)
    simp only [ec_dist_sq] at h
    linear_combination h
  have hC : ∀ i, 0 < (v (i + 1) 0 - v i 0) * (v (i + 2) 1 - v (i + 1) 1)
      - (v (i + 1) 1 - v i 1) * (v (i + 2) 0 - v (i + 1) 0) := by
    intro i
    have h := hv.ccw i (i + 1) (i + 2) (by omega) (by omega) (by omega)
    simp only [cross2, PiLp.sub_apply] at h
    linarith
  obtain ⟨p, q, hq, hpq, h01, hrot⟩ :=
    ec_real_rotation (fun i => v i 0) (fun i => v i 1) hS hD hC
  obtain ⟨c0, c1, ρ, hρ, h0, hrec⟩ :=
    ec_real_centre (fun i => v i 0) (fun i => v i 1) hq hpq h01 hrot
  obtain ⟨θ, φ, hφ0, hφπ, hform⟩ :=
    ec_real_angles (fun i => v i 0) (fun i => v i 1) hq hpq hρ h0 hrec
  have hclose : (n : ℝ) * φ = 2 * Real.pi := by
    refine ec_real_close (fun i => v i 0) (fun i => v i 1) hn hρ hφ0 hφπ hform ?_ ?_
    · have h := hv.per 0
      rw [zero_add] at h
      show v n 0 = v 0 0 ∧ v n 1 = v 0 1
      rw [h]
      exact ⟨rfl, rfl⟩
    · intro j hj1 hjn
      have h := hv.ccw 0 j (j + 1) (by omega) (by omega) (by omega)
      simp only [cross2, PiLp.sub_apply] at h
      exact h
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hφ : φ = 2 * Real.pi / n := by
    rw [eq_div_iff hn0, mul_comm]
    exact hclose
  refine ⟨WithLp.toLp 2 ![c0, c1], ρ, θ, hρ, ?_⟩
  intro i
  have hc0 : (WithLp.toLp 2 ![c0, c1] : Pt) 0 = c0 := rfl
  have hc1 : (WithLp.toLp 2 ![c0, c1] : Pt) 1 = c1 := rfl
  have e : θ + 2 * Real.pi * (i : ℝ) / (n : ℝ) = θ + (i : ℝ) * φ := by
    rw [hφ]
    ring
  rw [hc0, hc1, e]
  exact hform i

/-! ## 8. (R-odd), with coordinates -/

/-- The circle lemma, as the proposition `CircleLemma`. -/
theorem circleLemma : CircleLemma := by
  intro n v hn hv heq
  exact equichordal_circle hn hv heq

/-- The circle lemma, set form (weaker than `equichordal_circle`: it does not say which vertex of
the regular polygon `v i` is). -/
theorem equichordal_isRegular {C : Finset Pt} {v : ℕ → Pt} (h3 : 3 ≤ C.card)
    (hv : IsCcwEnum C v) (heq : Equichordal v) :
    IsRegularArc C.card C.card C := by
  exact equichordal_isRegular_of_circleLemma circleLemma h3 hv heq

/-- **(R-odd), with coordinates.** A finite planar set in strictly convex position with an odd
number `2 m + 1 ≥ 3` of points and at most `m` distinct distances is the vertex set of a regular
polygon. -/
theorem R_odd_regular (C : Finset Pt)
    (hconv : ∀ c ∈ C, c ∉ convexHull ℝ (↑(C.erase c) : Set Pt))
    (hodd : Odd C.card) (h3 : 3 ≤ C.card)
    (hD : (C.offDiag.image (fun p => dist p.1 p.2)).card ≤ C.card / 2) :
    IsRegularArc C.card C.card C := by
  exact R_odd_regular_of_circleLemma circleLemma C hconv hodd h3 hD

end E51

/-! # PART 2 (E-71): the even equality case when no vertex lies on two diameters

Erdős Problem 132 workstream, experiment E-71. Theorem E1 of
`library/05-convex-position/equality-cases.md` (§5.2), reviewed in
`library/05-convex-position/review-equality-cases.md`: a strictly convex polygon with
`2 N ≥ 6` vertices, exactly `N` distances and no vertex on two longest chords is equichordal
(a regular `2 N`-gon).

Contents
1. Lemma R: equal sides and equal chords of span 2 give an equichordal polygon
   (`complex_equichordal`, `equichordal_of_sides_span2`);
2. the combinatorial core, Steps 1 to 4 of the written proof (`cap_chord`, `even_low_spans`),
   and the theorem for sequences (`even_equichordal`);
3. the theorem for finite sets in the vocabulary of the desk (`even_rigidity_enum`,
   `even_rigidity_of_no_double_diameter`, `even_regular_of_no_double_diameter`). The last two
   have the statements of `E51.even_rigidity_of_no_double_diameter` and
   `E51.even_regular_of_no_double_diameter` in `lean/E-51/Statements.lean`, word for word;
4. the even case in full: the statements (R-even) of `lean/E-51/Statements.lean`
   (`REvenChordal`, `REven`), the one case that this part does not prove, in which some vertex
   lies on two diameters (`DoubleDiameterChordal`, `DoubleDiameterRegular`: definitions; PART 9
   proves `DoubleDiameterRegular`), and the proofs that this case is all that is missing
   (`rEvenChordal_of_doubleDiameterChordal`, `rEven_of_doubleDiameterRegular`);
5. Theorem E1 with the statement of `E59.EvenI` of `lean/E-59/H3FromRigidity.lean` (`evenI`).

Used from PART 1 (E-51, and E-82 for the circle lemma): the definitions `Pt`, `cross2`,
`CcwPolygon`, `Equichordal`, `rk`, `IsCcwEnum`, `IsRegularArc`, and the theorems `pt_ext`,
`CcwPolygon.per_mul`, `CcwPolygon.ne`, `CcwPolygon.factQ'`, `CcwPolygon.lemma1`, `rk_lt_of_lt`,
`rk_lt_card`, `eq_of_rk_eq`, `le_of_rk_le`, `exists_ccw_enum`, `equichordal_circle`,
`equichordal_isRegular`.
-/

namespace E71

open E51

open scoped Classical

/-! ## 1. Lemma R -/

/-- Lemma R for a sequence of complex numbers: if all steps `z (i + 1) - z i` have one length,
all double steps `z (i + 2) - z i` have one length, and every triple `z i, z (i + 1), z (i + 2)`
is counterclockwise, then the length of `z (i + k) - z i` does not depend on `i`.
(One rotation `ω` takes each step to the next one.) -/
theorem complex_equichordal {z : ℕ → ℂ} {s t : ℝ}
    (h1 : ∀ i, ‖z (i + 1) - z i‖ = s)
    (h2 : ∀ i, ‖z (i + 1 + 1) - z i‖ = t)
    (h3 : ∀ i, 0 < (z (i + 1) - z i).re * (z (i + 1 + 1) - z i).im
        - (z (i + 1) - z i).im * (z (i + 1 + 1) - z i).re) :
    ∀ i k, ‖z (i + k) - z i‖ = ‖z k - z 0‖ := by
  -- real coordinates of the steps
  obtain ⟨x, hx⟩ : ∃ x : ℕ → ℝ, ∀ i, x i = (z (i + 1)).re - (z i).re := ⟨_, fun _ => rfl⟩
  obtain ⟨y, hy⟩ : ∃ y : ℕ → ℝ, ∀ i, y i = (z (i + 1)).im - (z i).im := ⟨_, fun _ => rfl⟩
  have hs : ∀ i, x i ^ 2 + y i ^ 2 = s ^ 2 := by
    intro i
    rw [← h1 i, Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, hx, hy]
    ring
  have ht : ∀ i, (x i + x (i + 1)) ^ 2 + (y i + y (i + 1)) ^ 2 = t ^ 2 := by
    intro i
    rw [← h2 i, Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
    simp only [hx, hy]
    ring
  have hc : ∀ i, 0 < x i * y (i + 1) - y i * x (i + 1) := by
    intro i
    have h := h3 i
    rw [Complex.sub_re, Complex.sub_im, Complex.sub_re, Complex.sub_im] at h
    simp only [hx, hy]
    linarith
  -- the dot product and the cross product of consecutive steps do not depend on `i`
  have hP : ∀ i, 2 * (x i * x (i + 1) + y i * y (i + 1)) = t ^ 2 - 2 * s ^ 2 := by
    intro i
    linear_combination ht i - hs i - hs (i + 1)
  have hQ2 : ∀ i, (x i * y (i + 1) - y i * x (i + 1)) ^ 2
      = s ^ 4 - (x i * x (i + 1) + y i * y (i + 1)) ^ 2 := by
    intro i
    linear_combination (x (i + 1) ^ 2 + y (i + 1) ^ 2) * hs i + s ^ 2 * hs (i + 1)
  obtain ⟨p, hp⟩ : ∃ p : ℝ, p = x 0 * x 1 + y 0 * y 1 := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = x 0 * y 1 - y 0 * x 1 := ⟨_, rfl⟩
  have hP0 : 2 * p = t ^ 2 - 2 * s ^ 2 := by
    rw [hp]
    exact hP 0
  have hq0 : 0 < q := by
    rw [hq]
    exact hc 0
  have hpq : q ^ 2 = s ^ 4 - p ^ 2 := by
    rw [hp, hq]
    exact hQ2 0
  have hPc : ∀ i, x i * x (i + 1) + y i * y (i + 1) = p := by
    intro i
    linear_combination (1 / 2 : ℝ) * hP i - (1 / 2 : ℝ) * hP0
  have hQc : ∀ i, x i * y (i + 1) - y i * x (i + 1) = q := by
    intro i
    have h : (x i * y (i + 1) - y i * x (i + 1)) ^ 2 = q ^ 2 := by
      rw [hQ2 i, hpq, hPc i]
    exact (sq_eq_sq₀ (hc i).le hq0.le).mp h
  have hs0 : s ^ 2 ≠ 0 := by
    intro h
    have h1' := hs 0
    rw [h] at h1'
    have hx0 : x 0 ^ 2 = 0 := by linarith [sq_nonneg (x 0), sq_nonneg (y 0)]
    have hy0 : y 0 ^ 2 = 0 := by linarith [sq_nonneg (x 0), sq_nonneg (y 0)]
    have hx0' : x 0 = 0 := by simpa using hx0
    have hy0' : y 0 = 0 := by simpa using hy0
    rw [hq, hx0', hy0'] at hq0
    simp at hq0
  -- the next step is the rotation of the step
  have hre : ∀ i, s ^ 2 * x (i + 1) = p * x i - q * y i := by
    intro i
    rw [← hPc i, ← hQc i]
    linear_combination (-(x (i + 1))) * hs i
  have him : ∀ i, s ^ 2 * y (i + 1) = p * y i + q * x i := by
    intro i
    rw [← hPc i, ← hQc i]
    linear_combination (-(y (i + 1))) * hs i
  have hx1 : ∀ i, x (i + 1) = p / s ^ 2 * x i - q / s ^ 2 * y i := by
    intro i
    have h : x (i + 1) = (p * x i - q * y i) / s ^ 2 := by
      rw [eq_div_iff hs0]
      linear_combination hre i
    rw [h]
    ring
  have hy1 : ∀ i, y (i + 1) = p / s ^ 2 * y i + q / s ^ 2 * x i := by
    intro i
    have h : y (i + 1) = (p * y i + q * x i) / s ^ 2 := by
      rw [eq_div_iff hs0]
      linear_combination him i
    rw [h]
    ring
  obtain ⟨ω, hω⟩ : ∃ ω : ℂ, ω = ⟨p / s ^ 2, q / s ^ 2⟩ := ⟨_, rfl⟩
  have hωre : ω.re = p / s ^ 2 := by rw [hω]
  have hωim : ω.im = q / s ^ 2 := by rw [hω]
  have hω1 : ‖ω‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, Complex.sq_norm, Complex.normSq_apply, hωre,
      hωim, one_pow, div_mul_div_comm, div_mul_div_comm, ← add_div,
      div_eq_one_iff_eq (mul_ne_zero hs0 hs0)]
    linear_combination hpq
  have hrot : ∀ i, z (i + 1 + 1) - z (i + 1) = ω * (z (i + 1) - z i) := by
    intro i
    apply Complex.ext
    · rw [Complex.mul_re, Complex.sub_re, Complex.sub_re, Complex.sub_im, hωre, hωim, ← hx, ← hx,
        ← hy]
      exact hx1 i
    · rw [Complex.mul_im, Complex.sub_im, Complex.sub_re, Complex.sub_im, hωre, hωim, ← hy, ← hx,
        ← hy]
      exact hy1 i
  have ha : ∀ i, z (i + 1) - z i = ω ^ i * (z 1 - z 0) := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      rw [hrot i, ih]
      ring
  have hmain : ∀ k i, z (i + k) - z i = ω ^ i * (z k - z 0) := by
    intro k
    induction k with
    | zero =>
      intro i
      simp
    | succ k ih =>
      intro i
      have e1 : z (i + (k + 1)) - z i = (z (i + k + 1) - z (i + k)) + (z (i + k) - z i) := by
        rw [← Nat.add_assoc]
        ring
      have e2 : z (k + 1) - z 0 = (z (k + 1) - z k) + (z k - z 0) := by ring
      rw [e1, ha (i + k), ih i, e2, ha k]
      ring
  intro i k
  rw [hmain k i, norm_mul, norm_pow, hω1, one_pow, one_mul]

/-- **Lemma R** (`equality-cases.md` §3): a strictly convex polygon whose sides all have one
length and whose chords of span 2 all have one length is equichordal. -/
theorem equichordal_of_sides_span2 {n : ℕ} {v : ℕ → Pt} (hv : CcwPolygon n v) (hn : 3 ≤ n)
    (h1 : ∀ x, dist (v x) (v (x + 1)) = dist (v 0) (v 1))
    (h2 : ∀ x, dist (v x) (v (x + 2)) = dist (v 0) (v 2)) :
    Equichordal v := by
  have hd : ∀ p q : Pt, dist p q = ‖(⟨q 0, q 1⟩ : ℂ) - ⟨p 0, p 1⟩‖ := by
    intro p q
    rw [← sq_eq_sq₀ dist_nonneg (norm_nonneg _), Complex.sq_norm, Complex.normSq_apply,
      EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs,
      Complex.sub_re, Complex.sub_im]
    ring
  obtain ⟨z, hz⟩ : ∃ z : ℕ → ℂ, ∀ j, z j = ⟨v j 0, v j 1⟩ := ⟨_, fun _ => rfl⟩
  have hdz : ∀ i j, dist (v i) (v j) = ‖z j - z i‖ := by
    intro i j
    rw [hz, hz]
    exact hd _ _
  have h1' : ∀ i, ‖z (i + 1) - z i‖ = dist (v 0) (v 1) := by
    intro i
    rw [← hdz]
    exact h1 i
  have h2' : ∀ i, ‖z (i + 1 + 1) - z i‖ = dist (v 0) (v 2) := by
    intro i
    rw [← hdz]
    exact h2 i
  have h3' : ∀ i, 0 < (z (i + 1) - z i).re * (z (i + 1 + 1) - z i).im
      - (z (i + 1) - z i).im * (z (i + 1 + 1) - z i).re := by
    intro i
    have h := hv.ccw i (i + 1) (i + 1 + 1) (by omega) (by omega) (by omega)
    simp only [cross2, PiLp.sub_apply] at h
    simp only [hz, Complex.sub_re, Complex.sub_im]
    exact h
  intro i k
  rw [hdz, hdz]
  exact complex_equichordal h1' h2' h3' i k

/-! ## 2. The combinatorial core -/

/-- In a cap `v a, ..., v b` whose side `v a v b` is at least as long as every chord of the cap
from `v a` and every chord of the cap to `v b`, every chord `v s v w` of the cap other than the
side has at least `w - s - 1` smaller distances. (Proposition L (1) of `equality-cases.md`; unlike
`E51.CcwPolygon.cap_inner`, the chord may start at `v a` or end at `v b`.) -/
theorem cap_chord {n : ℕ} {v : ℕ → Pt} (hv : CcwPolygon n v) {S : Finset ℝ}
    (hS : ∀ i j, i < j → j < i + n → dist (v i) (v j) ∈ S)
    {a b : ℕ} (hb : b < a + n)
    (hdom : ∀ t, a < t → t < b →
      dist (v a) (v t) ≤ dist (v a) (v b) ∧ dist (v t) (v b) ≤ dist (v a) (v b)) :
    ∀ s w, a ≤ s → s < w → w ≤ b → ¬(s = a ∧ w = b) →
      w ≤ s + rk S (dist (v s) (v w)) + 1 := by
  have key : ∀ k s w, a ≤ s → w = s + k + 1 → w ≤ b → ¬(s = a ∧ w = b) →
      k ≤ rk S (dist (v s) (v w)) := by
    intro k
    induction k with
    | zero =>
      intro s w _ _ _ _
      exact Nat.zero_le _
    | succ k ih =>
      intro s w has hw hwb hne
      have h1 := hv.lemma1 (a := a) (b := b) (s := s) (t := s + k + 1) (u := s + 1) (w := w)
        has (by omega) (by omega) (by omega) (by omega) hwb hb hne
        (hdom (s + k + 1) (by omega) (by omega)).1 (hdom (s + 1) (by omega) (by omega)).2
      have hA := ih s (s + k + 1) has rfl (by omega) (by omega)
      have hB := ih (s + 1) w (by omega) (by omega) hwb (by omega)
      have hSA : dist (v s) (v (s + k + 1)) ∈ S := hS _ _ (by omega) (by omega)
      have hSB : dist (v (s + 1)) (v w) ∈ S := hS _ _ (by omega) (by omega)
      rcases min_lt_iff.mp h1 with h | h
      · have h2 := rk_lt_of_lt hSA h
        omega
      · have h2 := rk_lt_of_lt hSB h
        omega
  intro s w has hsw hwb hne
  have h := key (w - s - 1) s w has (by omega) hwb hne
  omega

/-- Steps 1 to 4 of Theorem E1 (`equality-cases.md` §5.2). A strictly convex polygon with
`2 N ≥ 6` vertices whose distances lie in a set of at most `N` numbers, and in which no vertex is
an end of two longest chords: all chords of the same span `k < N` have the same length.
(The chords of span `N` are not covered: by the note N1 of the review they cannot be, before
Lemma R is used.) -/
theorem even_low_spans {N : ℕ} {v : ℕ → Pt} (hv : CcwPolygon (2 * N) v) (hN : 3 ≤ N)
    (S : Finset ℝ)
    (hS : ∀ i j, i < j → j < i + 2 * N → dist (v i) (v j) ∈ S)
    (hcard : S.card ≤ N)
    (hno : ∀ a b b', a < b → b < a + 2 * N → a < b' → b' < a + 2 * N →
      (∀ i j, i < j → j < i + 2 * N → dist (v i) (v j) ≤ dist (v a) (v b)) →
      (∀ i j, i < j → j < i + 2 * N → dist (v i) (v j) ≤ dist (v a) (v b')) → b = b') :
    ∀ k, 1 ≤ k → k < N → ∀ x, dist (v x) (v (x + k)) = dist (v 0) (v k) := by
  -- a chord seen from its other end, and a chord shifted by one period
  have hswap : ∀ i j j', j' = i + 2 * N → dist (v j) (v j') = dist (v i) (v j) := by
    intro i j j' hj'
    rw [hj', hv.per, dist_comm]
  have hshift : ∀ i j i' j', i' = i + 2 * N → j' = j + 2 * N →
      dist (v i') (v j') = dist (v i) (v j) := by
    intro i j i' j' hi' hj'
    rw [hi', hj', hv.per, hv.per]
  have hrkN : ∀ i j, i < j → j < i + 2 * N → rk S (dist (v i) (v j)) + 1 ≤ N := by
    intro i j hij hj
    have h := rk_lt_card (hS i j hij hj)
    omega
  -- a longest chord
  obtain ⟨a0, b0, hab0, hb0, hmax0⟩ : ∃ a b, a < b ∧ b < a + 2 * N ∧
      ∀ i j, i < j → j < i + 2 * N → dist (v i) (v j) ≤ dist (v a) (v b) := by
    obtain ⟨T, hT⟩ : ∃ T : Finset ℝ, T = S.filter
        (fun x => ∃ i j, i < j ∧ j < i + 2 * N ∧ dist (v i) (v j) = x) := ⟨_, rfl⟩
    have hne : T.Nonempty := by
      refine ⟨dist (v 0) (v 1), ?_⟩
      rw [hT, Finset.mem_filter]
      exact ⟨hS 0 1 (by omega) (by omega), 0, 1, by omega, by omega, rfl⟩
    obtain ⟨m, hm, hmle⟩ := T.exists_max_image id hne
    rw [hT, Finset.mem_filter] at hm
    obtain ⟨-, a, b, hab, hb, hd⟩ := hm
    refine ⟨a, b, hab, hb, ?_⟩
    intro i j hij hj
    have h : dist (v i) (v j) ∈ T := by
      rw [hT, Finset.mem_filter]
      exact ⟨hS i j hij hj, i, j, hij, hj, rfl⟩
    rw [hd]
    exact hmle _ h
  -- every longest chord joins opposite vertices (Proposition E (1), (3) with the hypothesis)
  have hdiam_le : ∀ a b, a < b → b < a + 2 * N →
      (∀ i j, i < j → j < i + 2 * N → dist (v i) (v j) ≤ dist (v a) (v b)) → b ≤ a + N := by
    intro a b hab hb hmax
    by_contra hcon
    have hc := cap_chord hv hS hb
      (fun t hat htb => ⟨hmax a t hat (by omega), hmax t b htb (by omega)⟩)
      a (a + N) le_rfl (by omega) (by omega) (by omega)
    rcases lt_or_eq_of_le (hmax a (a + N) (by omega) (by omega)) with h | h
    · have h1 := rk_lt_of_lt (hS a (a + N) (by omega) (by omega)) h
      have h2 := hrkN a b hab hb
      omega
    · have h3 := hno a (a + N) b (by omega) (by omega) hab hb
        (fun i j hij hj => by
          rw [h]
          exact hmax i j hij hj) hmax
      omega
  have hdiam : ∀ a b, a < b → b < a + 2 * N →
      (∀ i j, i < j → j < i + 2 * N → dist (v i) (v j) ≤ dist (v a) (v b)) → b = a + N := by
    intro a b hab hb hmax
    have h1 := hdiam_le a b hab hb hmax
    have h2 := hdiam_le b (a + 2 * N) hb (by omega)
      (fun i j hij hj => by
        rw [hswap a b (a + 2 * N) rfl]
        exact hmax i j hij hj)
    omega
  -- a chord that does not join opposite vertices is shorter than the longest chord
  have hshort : ∀ i j, i < j → j < i + 2 * N → j ≠ i + N →
      dist (v i) (v j) < dist (v a0) (v b0) := by
    intro i j hij hj hne
    rcases lt_or_eq_of_le (hmax0 i j hij hj) with h | h
    · exact h
    · exact absurd (hdiam i j hij hj (fun i' j' h1 h2 => by
        rw [h]
        exact hmax0 i' j' h1 h2)) hne
  have hnonopp : ∀ i j, i < j → j < i + 2 * N → j ≠ i + N →
      rk S (dist (v i) (v j)) + 2 ≤ N := by
    intro i j hij hj hne
    have h1 := rk_lt_of_lt (hS i j hij hj) (hshort i j hij hj hne)
    have h2 := hrkN a0 b0 hab0 hb0
    omega
  -- Step 1: the cap over an opposite pair with at least `N - 2` smaller distances
  have hcap : ∀ j, N ≤ rk S (dist (v j) (v (j + N))) + 2 →
      ∀ s w, j ≤ s → s < w → w ≤ j + N → ¬(s = j ∧ w = j + N) →
        w ≤ s + rk S (dist (v s) (v w)) + 1 := by
    intro j hj
    have hjS : dist (v j) (v (j + N)) ∈ S := hS _ _ (by omega) (by omega)
    refine cap_chord hv hS (a := j) (b := j + N) (by omega) (fun t hjt htb => ⟨?_, ?_⟩)
    · apply le_of_rk_le hjS
      have h := hnonopp j t hjt (by omega) (by omega)
      omega
    · apply le_of_rk_le hjS
      have h := hnonopp t (j + N) htb (by omega) (by omega)
      omega
  -- Step 2: from one opposite pair to the next one
  have hstep : ∀ j, N ≤ rk S (dist (v j) (v (j + N))) + 2 →
      N ≤ rk S (dist (v (j + 1)) (v (j + 1 + N))) + 2 := by
    intro j hj
    obtain ⟨q, hq⟩ : ∃ q, q + 1 = j + N := ⟨j + N - 1, by omega⟩
    obtain ⟨r, hr⟩ : ∃ r, r = j + 1 + N := ⟨_, rfl⟩
    rw [← hr]
    have hj' : N ≤ rk S (dist (v (j + N)) (v (j + N + N))) + 2 := by
      rw [hswap j (j + N) (j + N + N) (by omega)]
      exact hj
    have c1 := hcap j hj j q le_rfl (by omega) (by omega) (by omega)
    have c1' := hnonopp j q (by omega) (by omega) (by omega)
    have c2 := hcap (j + N) hj' r (j + N + N) (by omega) (by omega) le_rfl (by omega)
    have c2' := hnonopp r (j + N + N) (by omega) (by omega) (by omega)
    have c3 := hcap j hj (j + 1) q (by omega) (by omega) (by omega) (by omega)
    have e2 : dist (v r) (v (j + N + N)) = dist (v j) (v r) := hswap j r (j + N + N) (by omega)
    rw [e2] at c2 c2'
    have hjq : dist (v j) (v q) ∈ S := hS _ _ (by omega) (by omega)
    have hjr : dist (v j) (v r) ∈ S := hS _ _ (by omega) (by omega)
    have heq : dist (v j) (v r) = dist (v j) (v q) := eq_of_rk_eq hjr hjq (by omega)
    have hQ := hv.factQ' (i := j) (j := j + 1) (k := q) (l := r) (by omega) (by omega)
      (by omega) (by omega)
    have hlt : dist (v (j + 1)) (v q) < dist (v (j + 1)) (v r) := by linarith
    have h3 := rk_lt_of_lt (hS (j + 1) q (by omega) (by omega)) hlt
    omega
  -- Step 3: every opposite pair has at least `N - 2` smaller distances
  have hb0' : b0 = a0 + N := hdiam a0 b0 hab0 hb0 hmax0
  have hgood0 : N ≤ rk S (dist (v a0) (v (a0 + N))) + 2 := by
    obtain ⟨q, hq⟩ : ∃ q, q + 1 = a0 + N := ⟨a0 + N - 1, by omega⟩
    have hc := cap_chord hv hS hb0
      (fun t hat htb => ⟨hmax0 a0 t hat (by omega), hmax0 t b0 htb (by omega)⟩)
      a0 q le_rfl (by omega) (by omega) (by omega)
    have h1 := rk_lt_of_lt (hS a0 q (by omega) (by omega)) (hshort a0 q (by omega) (by omega)
      (by omega))
    rw [hb0'] at h1
    omega
  have hgood : ∀ j, N ≤ rk S (dist (v j) (v (j + N))) + 2 := by
    have hup : ∀ d, N ≤ rk S (dist (v (a0 + d)) (v (a0 + d + N))) + 2 := by
      intro d
      induction d with
      | zero => exact hgood0
      | succ d ih => exact hstep (a0 + d) ih
    intro j
    have h := hup (j + a0 * (2 * N) - a0)
    have hle : a0 ≤ j + a0 * (2 * N) := by
      have h1 : a0 * 1 ≤ a0 * (2 * N) := Nat.mul_le_mul_left a0 (by omega)
      omega
    have e1 : a0 + (j + a0 * (2 * N) - a0) = j + a0 * (2 * N) := by omega
    have e2 : j + a0 * (2 * N) + N = j + N + a0 * (2 * N) := by omega
    rw [e1, e2, hv.per_mul j a0, hv.per_mul (j + N) a0] at h
    exact h
  -- lower bounds: a chord of span `k < N` has at least `k - 1` smaller distances
  have hlow : ∀ s w, s < w → w < s + N → w ≤ s + rk S (dist (v s) (v w)) + 1 := by
    intro s w hsw hw
    exact hcap s (hgood s) s w le_rfl hsw (by omega) (by omega)
  -- Step 4: upper bounds, by downward induction on the span
  have hupp : ∀ d k, k + d + 1 = N → 1 ≤ k → ∀ s w, w = s + k →
      rk S (dist (v s) (v w)) + 1 ≤ k := by
    intro d
    induction d with
    | zero =>
      intro k hk hk1 s w hw
      have h := hnonopp s w (by omega) (by omega) (by omega)
      omega
    | succ d ih =>
      intro k hk hk1 s w hw
      obtain ⟨i, hi⟩ : ∃ i, i + 1 = s + 2 * N := ⟨s + 2 * N - 1, by omega⟩
      obtain ⟨s', hs'⟩ : ∃ s', s' = s + 2 * N := ⟨_, rfl⟩
      obtain ⟨w', hw'⟩ : ∃ w', w' = w + 2 * N := ⟨_, rfl⟩
      have hQ := hv.factQ' (i := i) (j := s') (k := w') (l := w' + 1) (by omega) (by omega)
        (by omega) (by omega)
      have u1 := ih (k + 1) (by omega) (by omega) i w' (by omega)
      have u2 := ih (k + 1) (by omega) (by omega) s' (w' + 1) (by omega)
      have l1 := hlow i w' (by omega) (by omega)
      have l2 := hlow s' (w' + 1) (by omega) (by omega)
      have m1 : dist (v i) (v w') ∈ S := hS _ _ (by omega) (by omega)
      have m2 : dist (v s') (v (w' + 1)) ∈ S := hS _ _ (by omega) (by omega)
      have m3 : dist (v i) (v (w' + 1)) ∈ S := hS _ _ (by omega) (by omega)
      have m4 : dist (v s') (v w') ∈ S := hS _ _ (by omega) (by omega)
      have e12 : dist (v i) (v w') = dist (v s') (v (w' + 1)) := eq_of_rk_eq m1 m2 (by omega)
      have hlong : dist (v i) (v w') ≤ dist (v i) (v (w' + 1)) := by
        apply le_of_rk_le m3
        rcases Nat.lt_or_ge (k + 2) N with h | h
        · have l3 := hlow i (w' + 1) (by omega) (by omega)
          omega
        · have l3 := hgood i
          have e : i + N = w' + 1 := by omega
          rw [e] at l3
          omega
      have hlt : dist (v s') (v w') < dist (v i) (v w') := by linarith
      have h4 := rk_lt_of_lt m4 hlt
      rw [hshift s w s' w' hs' hw'] at h4
      omega
  intro k hk1 hkN x
  apply eq_of_rk_eq (hS x (x + k) (by omega) (by omega)) (hS 0 k (by omega) (by omega))
  have u := hupp (N - 1 - k) k (by omega) hk1 x (x + k) rfl
  have l := hlow x (x + k) (by omega) (by omega)
  have u0 := hupp (N - 1 - k) k (by omega) hk1 0 k (by omega)
  have l0 := hlow 0 k (by omega) (by omega)
  omega

/-- **Theorem E1 for sequences.** A strictly convex polygon with `2 N ≥ 6` vertices whose
distances lie in a set of at most `N` numbers, and in which no vertex is an end of two longest
chords, is equichordal. -/
theorem even_equichordal {N : ℕ} {v : ℕ → Pt} (hv : CcwPolygon (2 * N) v) (hN : 3 ≤ N)
    (S : Finset ℝ)
    (hS : ∀ i j, i < j → j < i + 2 * N → dist (v i) (v j) ∈ S)
    (hcard : S.card ≤ N)
    (hno : ∀ a b b', a < b → b < a + 2 * N → a < b' → b' < a + 2 * N →
      (∀ i j, i < j → j < i + 2 * N → dist (v i) (v j) ≤ dist (v a) (v b)) →
      (∀ i j, i < j → j < i + 2 * N → dist (v i) (v j) ≤ dist (v a) (v b')) → b = b') :
    Equichordal v := by
  have h := even_low_spans hv hN S hS hcard hno
  exact equichordal_of_sides_span2 hv (by omega) (h 1 le_rfl (by omega))
    (h 2 (by omega) (by omega))

/-! ## 3. Finite sets -/

/-- **Theorem E1 for every counterclockwise enumeration.** `2 m ≥ 6` points, exactly `m`
distances, no point on two pairs at the largest distance: every counterclockwise enumeration of
the set is equichordal. -/
theorem even_rigidity_enum (C : Finset Pt) (heven : Even C.card) (h6 : 6 ≤ C.card)
    (hD : (C.offDiag.image (fun p => dist p.1 p.2)).card = C.card / 2)
    (hno : ∀ a ∈ C, ∀ b ∈ C, ∀ b' ∈ C,
      (∀ x ∈ C, ∀ y ∈ C, dist x y ≤ dist a b) →
      (∀ x ∈ C, ∀ y ∈ C, dist x y ≤ dist a b') → b = b')
    {v : ℕ → Pt} (hv : IsCcwEnum C v) :
    Equichordal v := by
  obtain ⟨N, hN⟩ := heven
  have hcard2 : C.card = 2 * N := by omega
  have hpoly : CcwPolygon (2 * N) v := by
    rw [← hcard2]
    exact hv.poly
  have hne : ∀ i j, i < j → j < i + 2 * N → v i ≠ v j :=
    fun i j hij hj => hpoly.ne (by omega) hij hj
  refine even_equichordal hpoly (by omega) (C.offDiag.image (fun p => dist p.1 p.2)) ?_ ?_ ?_
  · intro i j hij hj
    rw [Finset.mem_image]
    refine ⟨(v i, v j), ?_, rfl⟩
    rw [Finset.mem_offDiag]
    exact ⟨hv.mem i, hv.mem j, hne i j hij hj⟩
  · rw [hD, hcard2]
    omega
  · intro a b b' hab hb hab' hb' hmax hmax'
    have key : ∀ c d, (∀ i j, i < j → j < i + 2 * N → dist (v i) (v j) ≤ dist (v c) (v d)) →
        ∀ x ∈ C, ∀ y ∈ C, dist x y ≤ dist (v c) (v d) := by
      intro c d hm x hx y hy
      obtain ⟨i, hi, rfl⟩ := hv.surj x hx
      obtain ⟨j, hj, rfl⟩ := hv.surj y hy
      rcases lt_trichotomy i j with h | h | h
      · exact hm i j h (by omega)
      · rw [h, dist_self]
        exact dist_nonneg
      · rw [dist_comm (v i) (v j)]
        exact hm j i h (by omega)
    have hbb := hno (v a) (hv.mem a) (v b) (hv.mem b) (v b') (hv.mem b') (key a b hmax)
      (key a b' hmax')
    by_contra hne'
    rcases Nat.lt_or_gt_of_ne hne' with h | h
    · exact hne b b' h (by omega) hbb
    · exact hne b' b h (by omega) hbb.symm

/-- **Theorem E1 with coordinates**: under the same hypotheses the set is the vertex set of a
regular polygon with `C.card` vertices. The statement is word for word
`E51.even_regular_of_no_double_diameter` of `lean/E-51/Statements.lean`. It follows from the
theorem above and the circle lemma `E51.equichordal_isRegular` of PART 1 (proved by E-82). -/
theorem even_regular_of_no_double_diameter (C : Finset Pt)
    (hconv : ∀ c ∈ C, c ∉ convexHull ℝ (↑(C.erase c) : Set Pt))
    (heven : Even C.card) (h6 : 6 ≤ C.card)
    (hD : (C.offDiag.image (fun p => dist p.1 p.2)).card = C.card / 2)
    (hno : ∀ a ∈ C, ∀ b ∈ C, ∀ b' ∈ C,
      (∀ x ∈ C, ∀ y ∈ C, dist x y ≤ dist a b) →
      (∀ x ∈ C, ∀ y ∈ C, dist x y ≤ dist a b') → b = b') :
    IsRegularArc C.card C.card C := by
  obtain ⟨v, hv⟩ := exists_ccw_enum C hconv (by omega)
  exact equichordal_isRegular (by omega) hv (even_rigidity_enum C heven h6 hD hno hv)

/-! ## 4. The even case in full: what is left

(R-even) is the statement that a strictly convex polygon with `2 m ≥ 8` vertices and exactly `m`
distances is a regular `2 m`-gon or a regular `(2 m + 1)`-gon with one vertex removed.
`lean/E-51/Statements.lean` states it in two forms, `REvenChordal` and `REven`; they are repeated
below with the same text. Theorem E1 (section 3) settles the polygons in which no vertex is an
end of two longest chords. This section proves that nothing else is left than the polygons in
which some vertex is an end of two longest chords (the second case): the proposition that is left is
`DoubleDiameterChordal` (or the weaker `DoubleDiameterRegular`), and

* `rEvenChordal_of_doubleDiameterChordal : DoubleDiameterChordal → REvenChordal`,
* `rEven_of_doubleDiameterRegular : DoubleDiameterRegular → REven`,
* `doubleDiameterRegular_of_chordal : DoubleDiameterChordal → DoubleDiameterRegular`,
* `rEven_of_rEvenChordal : REvenChordal → REven`.

Neither `DoubleDiameterChordal` nor `DoubleDiameterRegular` is proved in this part: here they are
definitions, not theorems. PART 9 proves `DoubleDiameterRegular` (`E133.doubleDiameterRegular`)
and with it `REven` (`E133.rEven`). The two statements without angles, `DoubleDiameterChordal`
and `REvenChordal`, are proved in no part of this file. -/

/-- (R-even), with coordinates. The text of `E51.REven` in `lean/E-51/Statements.lean`.
A definition, not a theorem; the theorem is `E133.rEven` (PART 9). -/
def REven : Prop :=
  ∀ C : Finset Pt, (∀ c ∈ C, c ∉ convexHull ℝ (↑(C.erase c) : Set Pt)) →
    Even C.card → 8 ≤ C.card →
    (C.offDiag.image (fun p => dist p.1 p.2)).card = C.card / 2 →
    IsRegularArc C.card C.card C ∨ IsRegularArc (C.card + 1) C.card C

/-- **The second case, without angles** (Part II of Theorem 2 of Fishburn 1995). `2 m ≥ 8` points
in strictly convex position with exactly `m` distances, and some point `a` at the largest
distance from two different points `b`, `b'`: the set becomes an equichordal polygon when one
point is added. A definition, not a theorem. No part of this file proves it; PART 9 proves the
statement with coordinates (`DoubleDiameterRegular`, below). -/
def DoubleDiameterChordal : Prop :=
  ∀ C : Finset Pt, (∀ c ∈ C, c ∉ convexHull ℝ (↑(C.erase c) : Set Pt)) →
    Even C.card → 8 ≤ C.card →
    (C.offDiag.image (fun p => dist p.1 p.2)).card = C.card / 2 →
    (∃ a ∈ C, ∃ b ∈ C, ∃ b' ∈ C, b ≠ b' ∧
      (∀ x ∈ C, ∀ y ∈ C, dist x y ≤ dist a b) ∧
      (∀ x ∈ C, ∀ y ∈ C, dist x y ≤ dist a b')) →
    ∃ x : Pt, x ∉ C ∧ ∃ w : ℕ → Pt, IsCcwEnum (insert x C) w ∧ Equichordal w

/-- **The second case, with coordinates**: under the same hypotheses the set is a regular polygon
with `C.card + 1` vertices from which one vertex is removed. A definition, not a theorem; the
theorem is `E133.doubleDiameterRegular` (PART 9). It follows from `DoubleDiameterChordal`
(`doubleDiameterRegular_of_chordal`). -/
def DoubleDiameterRegular : Prop :=
  ∀ C : Finset Pt, (∀ c ∈ C, c ∉ convexHull ℝ (↑(C.erase c) : Set Pt)) →
    Even C.card → 8 ≤ C.card →
    (C.offDiag.image (fun p => dist p.1 p.2)).card = C.card / 2 →
    (∃ a ∈ C, ∃ b ∈ C, ∃ b' ∈ C, b ≠ b' ∧
      (∀ x ∈ C, ∀ y ∈ C, dist x y ≤ dist a b) ∧
      (∀ x ∈ C, ∀ y ∈ C, dist x y ≤ dist a b')) →
    IsRegularArc (C.card + 1) C.card C

/-- If the hypothesis `hno` of Theorem E1 fails, some point is at the largest distance from two
different points. -/
theorem exists_double_diameter {C : Finset Pt}
    (hno : ¬ ∀ a ∈ C, ∀ b ∈ C, ∀ b' ∈ C,
      (∀ x ∈ C, ∀ y ∈ C, dist x y ≤ dist a b) →
      (∀ x ∈ C, ∀ y ∈ C, dist x y ≤ dist a b') → b = b') :
    ∃ a ∈ C, ∃ b ∈ C, ∃ b' ∈ C, b ≠ b' ∧
      (∀ x ∈ C, ∀ y ∈ C, dist x y ≤ dist a b) ∧
      (∀ x ∈ C, ∀ y ∈ C, dist x y ≤ dist a b') := by
  by_contra hcon
  apply hno
  intro a ha b hb b' hb' hm hm'
  by_contra hbb
  exact hcon ⟨a, ha, b, hb, b', hb', hbb, hm, hm'⟩

/-- A set that becomes an equichordal polygon when one point `x` is added is a regular polygon
with one vertex removed. (From the circle lemma `E51.equichordal_circle` of PART 1: the phase is
moved so that `x` is the last vertex.) -/
theorem isRegularArc_of_insert {C : Finset Pt} {x : Pt} {w : ℕ → Pt} (h2 : 2 ≤ C.card)
    (hx : x ∉ C) (hw : IsCcwEnum (insert x C) w) (heq : Equichordal w) :
    IsRegularArc (C.card + 1) C.card C := by
  have hcard : (insert x C).card = C.card + 1 := Finset.card_insert_of_notMem hx
  have hpoly : CcwPolygon (C.card + 1) w := by
    rw [← hcard]
    exact hw.poly
  obtain ⟨c, ρ, θ, hρ, hc⟩ := equichordal_circle (n := C.card + 1) (by omega) hpoly heq
  obtain ⟨i0, hi0, hwi0⟩ := hw.surj x (Finset.mem_insert_self x C)
  rw [hcard] at hi0
  have hcoord : ∀ j : ℕ,
      w (i0 + 1 + j) 0 = c 0 + ρ * Real.cos
        (θ + 2 * Real.pi * ((i0 + 1 : ℕ) : ℝ) / ((C.card + 1 : ℕ) : ℝ)
          + 2 * Real.pi * (j : ℝ) / ((C.card + 1 : ℕ) : ℝ)) ∧
      w (i0 + 1 + j) 1 = c 1 + ρ * Real.sin
        (θ + 2 * Real.pi * ((i0 + 1 : ℕ) : ℝ) / ((C.card + 1 : ℕ) : ℝ)
          + 2 * Real.pi * (j : ℝ) / ((C.card + 1 : ℕ) : ℝ)) := by
    intro j
    have h := hc (i0 + 1 + j)
    have e : θ + 2 * Real.pi * ((i0 + 1 + j : ℕ) : ℝ) / ((C.card + 1 : ℕ) : ℝ)
        = θ + 2 * Real.pi * ((i0 + 1 : ℕ) : ℝ) / ((C.card + 1 : ℕ) : ℝ)
          + 2 * Real.pi * (j : ℝ) / ((C.card + 1 : ℕ) : ℝ) := by
      push_cast
      ring
    rw [e] at h
    exact h
  refine ⟨c, ρ, θ + 2 * Real.pi * ((i0 + 1 : ℕ) : ℝ) / ((C.card + 1 : ℕ) : ℝ), hρ, ?_⟩
  intro p
  constructor
  · intro hp
    obtain ⟨i, hi, hwi⟩ := hw.surj p (Finset.mem_insert_of_mem hp)
    rw [hcard] at hi
    have hne : i ≠ i0 := by
      intro h
      rw [h, hwi0] at hwi
      rw [hwi] at hx
      exact hx hp
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · refine ⟨i + C.card - i0, by omega, ?_⟩
      have e : i0 + 1 + (i + C.card - i0) = i + (C.card + 1) := by omega
      have h' := hcoord (i + C.card - i0)
      rw [e, hpoly.per, hwi] at h'
      exact h'
    · refine ⟨i - i0 - 1, by omega, ?_⟩
      have e : i0 + 1 + (i - i0 - 1) = i := by omega
      have h' := hcoord (i - i0 - 1)
      rw [e, hwi] at h'
      exact h'
  · rintro ⟨j, hj, h0, h1⟩
    have hpw : p = w (i0 + 1 + j) := by
      apply pt_ext
      · rw [h0, (hcoord j).1]
      · rw [h1, (hcoord j).2]
    have hmem : p ∈ insert x C := by
      rw [hpw]
      exact hw.mem _
    rcases Finset.mem_insert.mp hmem with h | h
    · exfalso
      have hne := hpoly.ne (by omega) (i := i0) (j := i0 + 1 + j) (by omega) (by omega)
      apply hne
      rw [hwi0, ← hpw, h]
    · exact h

/-- The second case without angles gives the second case with coordinates. -/
theorem doubleDiameterRegular_of_chordal (h : DoubleDiameterChordal) :
    DoubleDiameterRegular := by
  intro C hconv heven h8 hD hdd
  obtain ⟨x, hx, w, hw, heq⟩ := h C hconv heven h8 hD hdd
  exact isRegularArc_of_insert (by omega) hx hw heq

/-- **Reduction of (R-even), with coordinates.** With Theorem E1 and the circle lemma, the second
case in its weaker form is all that is missing; PART 9 proves it. -/
theorem rEven_of_doubleDiameterRegular (h : DoubleDiameterRegular) : REven := by
  intro C hconv heven h8 hD
  by_cases hno : ∀ a ∈ C, ∀ b ∈ C, ∀ b' ∈ C,
      (∀ x ∈ C, ∀ y ∈ C, dist x y ≤ dist a b) →
      (∀ x ∈ C, ∀ y ∈ C, dist x y ≤ dist a b') → b = b'
  · exact Or.inl (even_regular_of_no_double_diameter C hconv heven (by omega) hD hno)
  · exact Or.inr (h C hconv heven h8 hD (exists_double_diameter hno))

/-! ## 5. Theorem E1 in the form used by E-59

`lean/E-59/H3FromRigidity.lean` proves the desk step `erdos-132.R1.H1.R1.H3` from three
propositions `E59.H1`, `E59.EvenI`, `E59.EvenII`, written without auxiliary definitions. The
statement of `evenI` below is the text of `E59.EvenI`: Theorem E1 with coordinates, for at least
8 points. (`E59.EvenII` is the text of `DoubleDiameterRegular` above with `IsRegularArc`
unfolded; PART 9 proves it: `E133.evenII`.) -/

end E71

/-!
# PART 3 (experiment E-101): Proposition E and the cap patterns

The work of E-101, on top of PART 1 (the text of `lean/E-51/OddRigidity.lean`, by E-51 and E-82)
and PART 2 (the rest of `lean/E-71/EvenRigidityE1.lean`). Written proofs that are followed:
`library/05-convex-position/equality-cases.md`, section 3 (Lemma W), section 5.1
(Proposition E) and section 6 (Lemmas 2' and 3', which are Fishburn's Lemmas 2 and 3).

Contents.

* Section 1: `cap_step`, `cap_nested`, `cap_zigzag` (Lemma 2' in terms of ranks),
  `cap_zigzag_rigid` (Lemma 3' in terms of ranks), `cap_ineq`, `cap_step_ineq` and
  `cap_rigid_ineq` (the inequalities (ii) of Lemmas 2' and 3'), `cap_rigid_nested` (the nested
  caps of Lemma 3'), `cap_second` (Lemma W (b)).
* Section 2: Proposition E. `diameter_span` (1), `diameter_pair`, `diameter_pair_pattern` and
  `diameter_pair_nested` (2), `exists_long_diameter` (3), `diameter_opposite` and
  `diameter_opposite_pattern` (4).
* Section 3: `ccwPolygon_shift`, `isCcwEnum_shift` (a polygon may be listed from any vertex) and
  `exists_enum_long_diameter` (Proposition E (3) for a finite set of points).
* Section 4: the cap of a longest chord of span `N + 1` when no vertex is on three longest
  chords: `double_diameter_lower`, `double_diameter_caps`, `double_diameter_pattern`,
  `double_diameter_nested`. That no vertex is on three longest chords (Fishburn's Lemma 7) is a
  hypothesis there. PART 6 proves it with PART 7.

The rank of a distance `x` is `rk S x`, the number of elements of `S` that are smaller than `x`
(PART 1, section 3). `S` is any finite set that contains all distances of the polygon.
-/

namespace E101

open E51 E71

open scoped Classical

/-! ## 1. Nested caps: Fishburn's Lemmas 2 and 3 in terms of ranks

A cap is a run `v a, ..., v b` of consecutive vertices, `b < a + n`; its side is the chord
`v a v b`. A chord `v x v y` of the cap (`a ≤ x < y ≤ b`) is called centred when `x - a` and
`b - y` differ by at most one, that is `x + y ≤ a + b + 1` and `a + b ≤ x + y + 1`. -/

/-- One step of Fishburn's Lemma 2 (Lemma 2' of `equality-cases.md`). In the cap
`v a, ..., v b` let the side `v a v b` be strictly longer than every other chord of the cap, and
let it have at most `b - a - 1` smaller distances. Then the chords `v a v (b - 1)` and
`v (a + 1) v b` have exactly `b - a - 2` smaller distances, the chord `v (a + 1) v (b - 1)` has
exactly `b - a - 3`, and it is strictly longer than every other chord of the cap
`v (a + 1), ..., v (b - 1)`. -/
theorem cap_step {n : ℕ} {v : ℕ → Pt} (hv : CcwPolygon n v) {S : Finset ℝ}
    (hS : ∀ i j, i < j → j < i + n → dist (v i) (v j) ∈ S)
    {a b : ℕ} (hab : a + 1 < b) (hb : b < a + n)
    (hmax : ∀ x y, a ≤ x → x < y → y ≤ b → ¬(x = a ∧ y = b) →
      dist (v x) (v y) < dist (v a) (v b))
    (hrk : rk S (dist (v a) (v b)) + 1 ≤ b - a) :
    rk S (dist (v a) (v (b - 1))) + 2 = b - a ∧
    rk S (dist (v (a + 1)) (v b)) + 2 = b - a ∧
    (a + 2 < b → rk S (dist (v (a + 1)) (v (b - 1))) + 3 = b - a) ∧
    (∀ x y, a + 1 ≤ x → x < y → y ≤ b - 1 → ¬(x = a + 1 ∧ y = b - 1) →
      dist (v x) (v y) < dist (v (a + 1)) (v (b - 1))) := by
  have hc := cap_chord hv hS hb (fun t hat htb =>
    ⟨le_of_lt (hmax a t le_rfl hat (by omega) (by omega)),
      le_of_lt (hmax t b (by omega) htb le_rfl (by omega))⟩)
  have hαS : dist (v a) (v (b - 1)) ∈ S := hS _ _ (by omega) (by omega)
  have hβS : dist (v (a + 1)) (v b) ∈ S := hS _ _ (by omega) (by omega)
  have hα := hmax a (b - 1) le_rfl (by omega) (by omega) (by omega)
  have hβ := hmax (a + 1) b (by omega) (by omega) le_rfl (by omega)
  have hαr := rk_lt_of_lt hαS hα
  have hβr := rk_lt_of_lt hβS hβ
  have hαc := hc a (b - 1) le_rfl (by omega) (by omega) (by omega)
  have hβc := hc (a + 1) b (by omega) (by omega) le_rfl (by omega)
  have eα : rk S (dist (v a) (v (b - 1))) + 2 = b - a := by omega
  have eβ : rk S (dist (v (a + 1)) (v b)) + 2 = b - a := by omega
  have hαβ : dist (v a) (v (b - 1)) = dist (v (a + 1)) (v b) :=
    eq_of_rk_eq hαS hβS (by omega)
  -- a chord of the cap other than the side is at most as long as these two
  have hle : ∀ x y, a ≤ x → x < y → y ≤ b → ¬(x = a ∧ y = b) →
      dist (v x) (v y) ≤ dist (v a) (v (b - 1)) := by
    intro x y hax hxy hyb hne
    have h1 := rk_lt_of_lt (hS x y hxy (by omega)) (hmax x y hax hxy hyb hne)
    exact le_of_rk_le hαS (by omega)
  refine ⟨eα, eβ, ?_, ?_⟩
  · intro h3
    have hιS : dist (v (a + 1)) (v (b - 1)) ∈ S := hS _ _ (by omega) (by omega)
    have hιc := hc (a + 1) (b - 1) (by omega) (by omega) (by omega) (by omega)
    have hQ := hv.factQ' (i := a) (j := a + 1) (k := b - 1) (l := b) (by omega) (by omega)
      (by omega) hb
    have hιlt : dist (v (a + 1)) (v (b - 1)) < dist (v a) (v (b - 1)) := by linarith
    have hιr := rk_lt_of_lt hιS hιlt
    omega
  · -- the two inequalities (ii) of Lemma 2'
    have c1 : ∀ x y, a + 1 < x → x < y → y ≤ b - 1 →
        dist (v x) (v y) < dist (v (a + 1)) (v y) := by
      intro x y hx hxy hy
      have hQ := hv.factQ' (i := a + 1) (j := x) (k := y) (l := b) hx hxy (by omega)
        (by omega)
      have h1 := hle x b (by omega) (by omega) le_rfl (by omega)
      linarith
    have c2 : ∀ x y, a + 1 ≤ x → x < y → y < b - 1 →
        dist (v x) (v y) < dist (v x) (v (b - 1)) := by
      intro x y hx hxy hy
      have hQ := hv.factQ' (i := a) (j := x) (k := y) (l := b - 1) (by omega) hxy hy
        (by omega)
      have h1 := hle a y le_rfl (by omega) (by omega) (by omega)
      linarith
    intro x y hx hxy hy hne
    rcases Nat.lt_or_ge (a + 1) x with h | h
    · rcases Nat.lt_or_ge y (b - 1) with h' | h'
      · exact lt_trans (c1 x y h hxy hy) (c2 (a + 1) y le_rfl (by omega) h')
      · have e : y = b - 1 := by omega
        rw [e]
        exact c1 x (b - 1) h (by omega) le_rfl
    · have e : x = a + 1 := by omega
      rw [e]
      exact c2 (a + 1) y le_rfl (by omega) (by omega)

/-- Fishburn's Lemma 2, the nested caps. Under the hypotheses of `cap_step`, for every `i` with
`a + 2 * i < b` the chord `v (a + i) v (b - i)` is strictly longer than every other chord of
the cap `v (a + i), ..., v (b - i)`, and it has at most `b - a - 2 * i - 1` smaller distances. -/
theorem cap_nested {n : ℕ} {v : ℕ → Pt} (hv : CcwPolygon n v) {S : Finset ℝ}
    (hS : ∀ i j, i < j → j < i + n → dist (v i) (v j) ∈ S)
    {a b : ℕ} (hb : b < a + n)
    (hmax : ∀ x y, a ≤ x → x < y → y ≤ b → ¬(x = a ∧ y = b) →
      dist (v x) (v y) < dist (v a) (v b))
    (hrk : rk S (dist (v a) (v b)) + 1 ≤ b - a) :
    ∀ i, a + 2 * i < b →
      (∀ x y, a + i ≤ x → x < y → y ≤ b - i → ¬(x = a + i ∧ y = b - i) →
        dist (v x) (v y) < dist (v (a + i)) (v (b - i))) ∧
      rk S (dist (v (a + i)) (v (b - i))) + 1 ≤ b - i - (a + i) := by
  intro i
  induction i with
  | zero =>
    intro _
    simp only [Nat.add_zero, Nat.sub_zero]
    exact ⟨hmax, hrk⟩
  | succ i ih =>
    intro hi
    obtain ⟨hm, hr⟩ := ih (by omega)
    obtain ⟨-, -, h3, h4⟩ := cap_step hv hS (a := a + i) (b := b - i) (by omega) (by omega)
      hm hr
    have e1 : a + i + 1 = a + (i + 1) := by omega
    have e2 : b - i - 1 = b - (i + 1) := by omega
    have h3' := h3 (by omega)
    rw [e1, e2] at h4 h3'
    exact ⟨h4, by omega⟩

/-- **Fishburn's Lemma 2 in terms of ranks.** In the cap `v a, ..., v b` let the side be
strictly longer than every other chord of the cap, with at most `b - a - 1` smaller distances.
Then every centred chord `v x v y` of the cap, the side included, has exactly `y - x - 1`
smaller distances. In particular two centred chords of the same span are equally long. -/
theorem cap_zigzag {n : ℕ} {v : ℕ → Pt} (hv : CcwPolygon n v) {S : Finset ℝ}
    (hS : ∀ i j, i < j → j < i + n → dist (v i) (v j) ∈ S)
    {a b : ℕ} (hb : b < a + n)
    (hmax : ∀ x y, a ≤ x → x < y → y ≤ b → ¬(x = a ∧ y = b) →
      dist (v x) (v y) < dist (v a) (v b))
    (hrk : rk S (dist (v a) (v b)) + 1 ≤ b - a) :
    ∀ x y, a ≤ x → x < y → y ≤ b → x + y ≤ a + b + 1 → a + b ≤ x + y + 1 →
      rk S (dist (v x) (v y)) + 1 = y - x := by
  have hnest := cap_nested hv hS hb hmax hrk
  -- the side of each nested cap
  have hside : ∀ i, a + 2 * i < b →
      rk S (dist (v (a + i)) (v (b - i))) + 1 = b - i - (a + i) := by
    intro i hi
    obtain ⟨hm, hr⟩ := hnest i hi
    rcases Nat.lt_or_ge (a + i + 1) (b - i) with h | h
    · obtain ⟨h1, -, -, -⟩ := cap_step hv hS (a := a + i) (b := b - i) h (by omega) hm hr
      have hα := hm (a + i) (b - i - 1) le_rfl (by omega) (by omega) (by omega)
      have hαr := rk_lt_of_lt (hS _ _ (by omega) (by omega)) hα
      omega
    · omega
  intro x y hax hxy hyb h1 h2
  rcases Nat.lt_trichotomy (x + y) (a + b) with h | h | h
  · -- the chord `v (a + i) v (b - i - 1)` with `i = x - a`
    have hi : a + 2 * (x - a) < b := by omega
    obtain ⟨hm, hr⟩ := hnest (x - a) hi
    obtain ⟨hα, -, -, -⟩ := cap_step hv hS (a := a + (x - a)) (b := b - (x - a)) (by omega)
      (by omega) hm hr
    have e1 : a + (x - a) = x := by omega
    have e2 : b - (x - a) - 1 = y := by omega
    rw [e1, e2] at hα
    omega
  · -- the chord `v (a + i) v (b - i)` with `i = x - a`
    have hi : a + 2 * (x - a) < b := by omega
    have h' := hside (x - a) hi
    have e1 : a + (x - a) = x := by omega
    have e2 : b - (x - a) = y := by omega
    rw [e1, e2] at h'
    exact h'
  · -- the chord `v (a + i + 1) v (b - i)` with `i = x - a - 1`
    have hi : a + 2 * (x - a - 1) < b := by omega
    obtain ⟨hm, hr⟩ := hnest (x - a - 1) hi
    obtain ⟨-, hβ, -, -⟩ := cap_step hv hS (a := a + (x - a - 1)) (b := b - (x - a - 1))
      (by omega) (by omega) hm hr
    have e1 : a + (x - a - 1) + 1 = x := by omega
    have e2 : b - (x - a - 1) = y := by omega
    rw [e1, e2] at hβ
    omega

/-- **Fishburn's Lemma 3 in terms of ranks** (Lemma 3' of `equality-cases.md`, then Lemma 2'
repeated). In a polygon whose distances lie in a set `S`, let the cap `v a, ..., v b` have at
least `S.card` inner vertices and let its side be a longest chord of the cap. Then the side has
exactly `b - a - 2` smaller distances, and every other centred chord `v x v y` of the cap has
exactly `y - x - 1`. (So `v a v (b - 1)` and `v (a + 1) v b` are as long as the side, the next
centred chord is the second largest distance, the next two are the third largest, and so on.) -/
theorem cap_zigzag_rigid {n : ℕ} {v : ℕ → Pt} (hv : CcwPolygon n v) {S : Finset ℝ}
    (hS : ∀ i j, i < j → j < i + n → dist (v i) (v j) ∈ S)
    {a b : ℕ} (hb : b < a + n) (hcard : a + S.card + 1 ≤ b)
    (hmax : ∀ i j, a ≤ i → i < j → j ≤ b → dist (v i) (v j) ≤ dist (v a) (v b)) :
    rk S (dist (v a) (v b)) + 2 = b - a ∧
    ∀ x y, a ≤ x → x < y → y ≤ b → ¬(x = a ∧ y = b) → x + y ≤ a + b + 1 →
      a + b ≤ x + y + 1 → rk S (dist (v x) (v y)) + 1 = y - x := by
  have hab : a < b := by omega
  have hσr := rk_lt_card (hS a b hab hb)
  have hab1 : a + 1 < b := by omega
  have hside := hv.cap_side hS hab hb hmax
  have hσ : rk S (dist (v a) (v b)) + 2 = b - a := by omega
  obtain ⟨hα, hβ⟩ := hv.cap_rigid hS hab1 hb hcard hmax
  refine ⟨hσ, ?_⟩
  -- the cap `v (a + 1), ..., v (b - 1)` satisfies the hypotheses of `cap_zigzag`
  have hinner : a + 2 < b →
      (∀ x y, a + 1 ≤ x → x < y → y ≤ b - 1 → ¬(x = a + 1 ∧ y = b - 1) →
        dist (v x) (v y) < dist (v (a + 1)) (v (b - 1))) ∧
      rk S (dist (v (a + 1)) (v (b - 1))) + 1 ≤ b - 1 - (a + 1) := by
    intro h3
    have c1 : ∀ x y, a + 1 < x → x < y → y ≤ b - 1 →
        dist (v x) (v y) < dist (v (a + 1)) (v y) := by
      intro x y hx hxy hy
      have hQ := hv.factQ' (i := a + 1) (j := x) (k := y) (l := b) hx hxy (by omega)
        (by omega)
      have h1 := hmax x b (by omega) (by omega) le_rfl
      linarith
    have c2 : ∀ x y, a + 1 ≤ x → x < y → y < b - 1 →
        dist (v x) (v y) < dist (v x) (v (b - 1)) := by
      intro x y hx hxy hy
      have hQ := hv.factQ' (i := a) (j := x) (k := y) (l := b - 1) (by omega) hxy hy
        (by omega)
      have h1 := hmax a y le_rfl (by omega) (by omega)
      linarith
    constructor
    · intro x y hx hxy hy hne
      rcases Nat.lt_or_ge (a + 1) x with h | h
      · rcases Nat.lt_or_ge y (b - 1) with h' | h'
        · exact lt_trans (c1 x y h hxy hy) (c2 (a + 1) y le_rfl (by omega) h')
        · have e : y = b - 1 := by omega
          rw [e]
          exact c1 x (b - 1) h (by omega) le_rfl
      · have e : x = a + 1 := by omega
        rw [e]
        exact c2 (a + 1) y le_rfl (by omega) (by omega)
    · have hQ := hv.factQ' (i := a) (j := a + 1) (k := b - 1) (l := b) (by omega) (by omega)
        (by omega) hb
      have hιS : dist (v (a + 1)) (v (b - 1)) ∈ S := hS _ _ (by omega) (by omega)
      have hιlt : dist (v (a + 1)) (v (b - 1)) < dist (v a) (v b) := by linarith
      have hιr := rk_lt_of_lt hιS hιlt
      omega
  intro x y hax hxy hyb hne h1 h2
  rcases Nat.lt_or_ge a x with hx | hx
  · rcases Nat.lt_or_ge y b with hy | hy
    · obtain ⟨hm, hr⟩ := hinner (by omega)
      exact cap_zigzag hv hS (a := a + 1) (b := b - 1) (by omega) hm hr x y (by omega) hxy
        (by omega) (by omega) (by omega)
    · have ex : x = a + 1 := by omega
      have ey : y = b := by omega
      rw [ex, ey, hβ]
      omega
  · have ex : x = a := by omega
    have ey : y = b - 1 := by omega
    rw [ex, ey, hα]
    omega

/-- The inequalities (ii) of Lemmas 2' and 3' (`equality-cases.md`, section 6), from Fact Q. In
the cap `v a, ..., v b` let no chord `v x v b` from an inner vertex be longer than
`v (a + 1) v b`, and no chord `v a v y` to an inner vertex be longer than `v a v (b - 1)`. Then
a chord `v x v y` between inner vertices is shorter than `v (a + 1) v y` when `a + 1 < x`, and
shorter than `v x v (b - 1)` when `y < b - 1`. -/
theorem cap_ineq {n : ℕ} {v : ℕ → Pt} (hv : CcwPolygon n v) {a b : ℕ} (hb : b < a + n)
    (hβ : ∀ x, a < x → x < b → dist (v x) (v b) ≤ dist (v (a + 1)) (v b))
    (hα : ∀ y, a < y → y < b → dist (v a) (v y) ≤ dist (v a) (v (b - 1))) :
    (∀ x y, a + 1 < x → x < y → y ≤ b - 1 → dist (v x) (v y) < dist (v (a + 1)) (v y)) ∧
    (∀ x y, a + 1 ≤ x → x < y → y < b - 1 → dist (v x) (v y) < dist (v x) (v (b - 1))) := by
  constructor
  · intro x y hx hxy hy
    have hQ := hv.factQ' (i := a + 1) (j := x) (k := y) (l := b) hx hxy (by omega) (by omega)
    have h1 := hβ x (by omega) (by omega)
    linarith
  · intro x y hx hxy hy
    have hQ := hv.factQ' (i := a) (j := x) (k := y) (l := b - 1) (by omega) hxy hy (by omega)
    have h1 := hα y (by omega) (by omega)
    linarith

/-- **Lemma 3' (ii).** Under the hypotheses of `cap_zigzag_rigid` (at least `S.card` inner
vertices, the side a longest chord of the cap) the inequalities of `cap_ineq` hold. -/
theorem cap_rigid_ineq {n : ℕ} {v : ℕ → Pt} (hv : CcwPolygon n v) {S : Finset ℝ}
    (hS : ∀ i j, i < j → j < i + n → dist (v i) (v j) ∈ S)
    {a b : ℕ} (hb : b < a + n) (hcard : a + S.card + 1 ≤ b)
    (hmax : ∀ i j, a ≤ i → i < j → j ≤ b → dist (v i) (v j) ≤ dist (v a) (v b)) :
    (∀ x y, a + 1 < x → x < y → y ≤ b - 1 → dist (v x) (v y) < dist (v (a + 1)) (v y)) ∧
    (∀ x y, a + 1 ≤ x → x < y → y < b - 1 → dist (v x) (v y) < dist (v x) (v (b - 1))) := by
  have hσr := rk_lt_card (hS a b (by omega) hb)
  obtain ⟨hα, hβ⟩ := hv.cap_rigid hS (by omega) hb hcard hmax
  refine cap_ineq hv hb ?_ ?_
  · intro x hx hxb
    rw [hβ]
    exact hmax x b (by omega) hxb le_rfl
  · intro y hy hyb
    rw [hα]
    exact hmax a y le_rfl hy (by omega)

/-- **Lemma 3', the inner cap, and Lemma 2' (iii) repeated: the nested caps of a rigid cap.**
Under the hypotheses of `cap_zigzag_rigid` (at least `S.card` inner vertices, the side a longest
chord of the cap), for every `i ≥ 1` with `a + 2 * i < b` the chord `v (a + i) v (b - i)` is
strictly longer than every other chord of the cap `v (a + i), ..., v (b - i)`. For `i = 1` this
is the last assertion of Lemma 3' (the side of the inner cap is its only longest chord). -/
theorem cap_rigid_nested {n : ℕ} {v : ℕ → Pt} (hv : CcwPolygon n v) {S : Finset ℝ}
    (hS : ∀ i j, i < j → j < i + n → dist (v i) (v j) ∈ S)
    {a b : ℕ} (hb : b < a + n) (hcard : a + S.card + 1 ≤ b)
    (hmax : ∀ i j, a ≤ i → i < j → j ≤ b → dist (v i) (v j) ≤ dist (v a) (v b)) :
    ∀ i, 1 ≤ i → a + 2 * i < b → ∀ x y, a + i ≤ x → x < y → y ≤ b - i →
      ¬(x = a + i ∧ y = b - i) → dist (v x) (v y) < dist (v (a + i)) (v (b - i)) := by
  obtain ⟨c1, c2⟩ := cap_rigid_ineq hv hS hb hcard hmax
  obtain ⟨-, hz⟩ := cap_zigzag_rigid hv hS hb hcard hmax
  intro i hi1 hi
  -- the cap `v (a + 1), ..., v (b - 1)` satisfies the hypotheses of `cap_nested`
  have hm : ∀ x y, a + 1 ≤ x → x < y → y ≤ b - 1 → ¬(x = a + 1 ∧ y = b - 1) →
      dist (v x) (v y) < dist (v (a + 1)) (v (b - 1)) := by
    intro x y hx hxy hy hne
    rcases Nat.lt_or_ge (a + 1) x with h | h
    · rcases Nat.lt_or_ge y (b - 1) with h' | h'
      · exact lt_trans (c1 x y h hxy hy) (c2 (a + 1) y le_rfl (by omega) h')
      · have e : y = b - 1 := by omega
        rw [e]
        exact c1 x (b - 1) h (by omega) le_rfl
    · have e : x = a + 1 := by omega
      rw [e]
      exact c2 (a + 1) y le_rfl (by omega) (by omega)
  have hr : rk S (dist (v (a + 1)) (v (b - 1))) + 1 ≤ b - 1 - (a + 1) :=
    le_of_eq (hz (a + 1) (b - 1) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega))
  obtain ⟨hn, -⟩ := cap_nested hv hS (a := a + 1) (b := b - 1) (by omega) hm hr (i - 1)
    (by omega)
  have e1 : a + 1 + (i - 1) = a + i := by omega
  have e2 : b - 1 - (i - 1) = b - i := by omega
  rw [e1, e2] at hn
  exact hn

/-! ## 2. Proposition E

`v` lists a strictly convex polygon with `2 N` vertices counterclockwise and `S` is a set of at
most `N` numbers that contains all its distances. A longest chord is a chord `v a v b` with
`dist (v i) (v j) ≤ dist (v a) (v b)` for all `i < j < i + 2 N`. -/

/-- **Proposition E (1).** A longest chord `v a v b` has span `N - 1`, `N` or `N + 1`. -/
theorem diameter_span {N : ℕ} {v : ℕ → Pt} (hv : CcwPolygon (2 * N) v) (S : Finset ℝ)
    (hS : ∀ i j, i < j → j < i + 2 * N → dist (v i) (v j) ∈ S) (hcard : S.card ≤ N)
    {a b : ℕ} (hab : a < b) (hb : b < a + 2 * N)
    (hmax : ∀ i j, i < j → j < i + 2 * N → dist (v i) (v j) ≤ dist (v a) (v b)) :
    a + N ≤ b + 1 ∧ b ≤ a + N + 1 := by
  have hσr := rk_lt_card (hS a b hab hb)
  have h1 := hv.cap_side hS hab hb (fun i j _ hij _ => hmax i j hij (by omega))
  have e : dist (v b) (v (a + 2 * N)) = dist (v a) (v b) := by
    rw [hv.per, dist_comm]
  have h2 := hv.cap_side hS (a := b) (b := a + 2 * N) (by omega) (by omega)
    (fun i j _ hij _ => by
      rw [e]
      exact hmax i j hij (by omega))
  rw [e] at h2
  constructor <;> omega

/-- **Proposition E (2)** (Fishburn's Lemma 4). If `v a v (a + N + 1)` is a longest chord, then
`v a v (a + N)` and `v (a + 1) v (a + N + 1)` are longest chords as well. -/
theorem diameter_pair {N : ℕ} {v : ℕ → Pt} (hv : CcwPolygon (2 * N) v) (hN : 2 ≤ N)
    (S : Finset ℝ) (hS : ∀ i j, i < j → j < i + 2 * N → dist (v i) (v j) ∈ S)
    (hcard : S.card ≤ N) {a : ℕ}
    (hmax : ∀ i j, i < j → j < i + 2 * N → dist (v i) (v j) ≤ dist (v a) (v (a + N + 1))) :
    dist (v a) (v (a + N)) = dist (v a) (v (a + N + 1)) ∧
      dist (v (a + 1)) (v (a + N + 1)) = dist (v a) (v (a + N + 1)) := by
  have h := hv.cap_rigid hS (a := a) (b := a + N + 1) (by omega) (by omega) (by omega)
    (fun i j _ hij _ => hmax i j hij (by omega))
  rw [Nat.add_sub_cancel] at h
  exact h

/-- Proposition E (2), the pattern: Fishburn's Lemma 3 for the cap of a longest chord of span
`N + 1`. The polygon has exactly `N` distances in `S`, and every centred chord `v x v y` of the
cap `v a, ..., v (a + N + 1)` other than its side has exactly `y - x - 1` smaller distances. -/
theorem diameter_pair_pattern {N : ℕ} {v : ℕ → Pt} (hv : CcwPolygon (2 * N) v) (hN : 2 ≤ N)
    (S : Finset ℝ) (hS : ∀ i j, i < j → j < i + 2 * N → dist (v i) (v j) ∈ S)
    (hcard : S.card ≤ N) {a : ℕ}
    (hmax : ∀ i j, i < j → j < i + 2 * N → dist (v i) (v j) ≤ dist (v a) (v (a + N + 1))) :
    S.card = N ∧
    ∀ x y, a ≤ x → x < y → y ≤ a + N + 1 → ¬(x = a ∧ y = a + N + 1) →
      x + y ≤ a + (a + N + 1) + 1 → a + (a + N + 1) ≤ x + y + 1 →
      rk S (dist (v x) (v y)) + 1 = y - x := by
  obtain ⟨h1, h2⟩ := cap_zigzag_rigid hv hS (a := a) (b := a + N + 1) (by omega) (by omega)
    (fun i j _ hij _ => hmax i j hij (by omega))
  have hσr := rk_lt_card (hS a (a + N + 1) (by omega) (by omega))
  exact ⟨by omega, h2⟩

/-- Proposition E (2), the nested caps: `cap_rigid_nested` for the cap of a longest chord of
span `N + 1`. For `i ≥ 1` with `2 * i < N + 1` the chord `v (a + i) v (a + N + 1 - i)` is
strictly longer than every other chord of the cap `v (a + i), ..., v (a + N + 1 - i)`. Unlike
`double_diameter_nested` (section 4) this needs no hypothesis on a third longest chord. -/
theorem diameter_pair_nested {N : ℕ} {v : ℕ → Pt} (hv : CcwPolygon (2 * N) v)
    (S : Finset ℝ) (hS : ∀ i j, i < j → j < i + 2 * N → dist (v i) (v j) ∈ S)
    (hcard : S.card ≤ N) {a : ℕ}
    (hmax : ∀ i j, i < j → j < i + 2 * N → dist (v i) (v j) ≤ dist (v a) (v (a + N + 1))) :
    ∀ i, 1 ≤ i → 2 * i < N + 1 → ∀ x y, a + i ≤ x → x < y → y ≤ a + N + 1 - i →
      ¬(x = a + i ∧ y = a + N + 1 - i) →
      dist (v x) (v y) < dist (v (a + i)) (v (a + N + 1 - i)) := by
  intro i hi1 hi
  exact cap_rigid_nested hv hS (a := a) (b := a + N + 1) (by omega) (by omega)
    (fun i j _ hij _ => hmax i j hij (by omega)) i hi1 (by omega)

/-- **Proposition E (3).** If a vertex is an end of two longest chords, then some longest chord
has span `N + 1`. -/
theorem exists_long_diameter {N : ℕ} {v : ℕ → Pt} (hv : CcwPolygon (2 * N) v) (S : Finset ℝ)
    (hS : ∀ i j, i < j → j < i + 2 * N → dist (v i) (v j) ∈ S) (hcard : S.card ≤ N)
    {a b b' : ℕ} (hab : a < b) (hb : b < a + 2 * N) (hab' : a < b') (hb' : b' < a + 2 * N)
    (hne : b ≠ b')
    (hmax : ∀ i j, i < j → j < i + 2 * N → dist (v i) (v j) ≤ dist (v a) (v b))
    (hmax' : ∀ i j, i < j → j < i + 2 * N → dist (v i) (v j) ≤ dist (v a) (v b')) :
    ∃ c, ∀ i j, i < j → j < i + 2 * N → dist (v i) (v j) ≤ dist (v c) (v (c + N + 1)) := by
  obtain ⟨h1, h2⟩ := diameter_span hv S hS hcard hab hb hmax
  obtain ⟨h1', h2'⟩ := diameter_span hv S hS hcard hab' hb' hmax'
  -- a longest chord from `v a` that does not end at the opposite vertex
  have key : ∀ d, a < d → d < a + 2 * N →
      (∀ i j, i < j → j < i + 2 * N → dist (v i) (v j) ≤ dist (v a) (v d)) → d ≠ a + N →
      a + N ≤ d + 1 → d ≤ a + N + 1 →
      ∃ c, ∀ i j, i < j → j < i + 2 * N → dist (v i) (v j) ≤ dist (v c) (v (c + N + 1)) := by
    intro d had hd hm hdN hd1 hd2
    rcases Nat.lt_or_ge (a + N) d with h | h
    · have e : d = a + N + 1 := by omega
      rw [e] at hm
      exact ⟨a, hm⟩
    · refine ⟨d, ?_⟩
      have e : dist (v d) (v (d + N + 1)) = dist (v a) (v d) := by
        have e' : d + N + 1 = a + 2 * N := by omega
        rw [e', hv.per, dist_comm]
      intro i j hij hj
      rw [e]
      exact hm i j hij hj
  by_cases hbN : b = a + N
  · exact key b' hab' hb' hmax' (by omega) h1' h2'
  · exact key b hab hb hmax hbN h1 h2

/-! ## 3. A polygon may be listed from any of its vertices -/

/-- The sequence `v c, v (c + 1), ...` lists the same polygon counterclockwise. -/
theorem ccwPolygon_shift {n : ℕ} {v : ℕ → Pt} (hv : CcwPolygon n v) (c : ℕ) :
    CcwPolygon n (fun i => v (c + i)) := by
  constructor
  · intro i
    show v (c + (i + n)) = v (c + i)
    rw [← Nat.add_assoc]
    exact hv.per (c + i)
  · intro i j k hij hjk hk
    exact hv.ccw (c + i) (c + j) (c + k) (by omega) (by omega) (by omega)

/-- The sequence `v c, v (c + 1), ...` is again a counterclockwise enumeration of `C`. -/
theorem isCcwEnum_shift {C : Finset Pt} {v : ℕ → Pt} (hv : IsCcwEnum C v) (h0 : 0 < C.card)
    (c : ℕ) : IsCcwEnum C (fun i => v (c + i)) := by
  refine ⟨ccwPolygon_shift hv.poly c, fun i => hv.mem (c + i), ?_⟩
  intro p hp
  obtain ⟨i, hi, hip⟩ := hv.surj p hp
  refine ⟨(i + C.card - c % C.card) % C.card, Nat.mod_lt _ h0, ?_⟩
  show v (c + (i + C.card - c % C.card) % C.card) = p
  rw [← hv.poly.add_mod c (i + C.card - c % C.card)]
  have hr : c % C.card < C.card := Nat.mod_lt _ h0
  have h' := Nat.mod_add_div c C.card
  rw [Nat.mul_comm C.card (c / C.card)] at h'
  have e : c + (i + C.card - c % C.card) = i + (c / C.card + 1) * C.card := by
    rw [Nat.add_mul, Nat.one_mul]
    omega
  rw [e, hv.poly.per_mul, hip]

/-- Proposition E (3) for finite sets. `2 N ≥ 4` points with at most `N` distances that have a
counterclockwise enumeration, and a point at the largest distance from two different points:
some counterclockwise enumeration `w` has `w 0`, `w (N + 1)` at the largest distance. -/
theorem exists_enum_long_diameter {C : Finset Pt} {N : ℕ} (hcard2 : C.card = 2 * N)
    (hN : 2 ≤ N) (hD : (C.offDiag.image (fun p => dist p.1 p.2)).card ≤ N)
    {v : ℕ → Pt} (hv : IsCcwEnum C v)
    (hdd : ∃ a ∈ C, ∃ b ∈ C, ∃ b' ∈ C, b ≠ b' ∧
      (∀ x ∈ C, ∀ y ∈ C, dist x y ≤ dist a b) ∧
      (∀ x ∈ C, ∀ y ∈ C, dist x y ≤ dist a b')) :
    ∃ w : ℕ → Pt, IsCcwEnum C w ∧
      ∀ x ∈ C, ∀ y ∈ C, dist x y ≤ dist (w 0) (w (N + 1)) := by
  obtain ⟨p, hp, q, hq, q', hq', hqq, hm, hm'⟩ := hdd
  have h0 : 0 < C.card := by omega
  have hpoly : CcwPolygon (2 * N) v := by
    rw [← hcard2]
    exact hv.poly
  have hne : ∀ i j, i < j → j < i + 2 * N → v i ≠ v j :=
    fun i j hij hj => hpoly.ne (by omega) hij hj
  have hS : ∀ i j, i < j → j < i + 2 * N →
      dist (v i) (v j) ∈ C.offDiag.image (fun p => dist p.1 p.2) := by
    intro i j hij hj
    rw [Finset.mem_image]
    refine ⟨(v i, v j), ?_, rfl⟩
    rw [Finset.mem_offDiag]
    exact ⟨hv.mem i, hv.mem j, hne i j hij hj⟩
  obtain ⟨a, -, rfl⟩ := hv.surj p hp
  -- a point at the largest distance from `v a` is `v b` with `a < b < a + 2 N`
  have hidx : ∀ r ∈ C, (∀ x ∈ C, ∀ y ∈ C, dist x y ≤ dist (v a) r) →
      ∃ b, a < b ∧ b < a + 2 * N ∧ v b = r := by
    intro r hr hmr
    obtain ⟨k, hk, hkr⟩ := (isCcwEnum_shift hv h0 a).surj r hr
    have hkr' : v (a + k) = r := hkr
    refine ⟨a + k, ?_, by omega, hkr'⟩
    by_contra hcon
    have hk0 : k = 0 := by omega
    rw [hk0, Nat.add_zero] at hkr'
    have h01 := hmr (v 0) (hv.mem 0) (v 1) (hv.mem 1)
    rw [← hkr', dist_self] at h01
    exact hne 0 1 (by omega) (by omega) (dist_le_zero.mp h01)
  obtain ⟨b, hab, hb, rfl⟩ := hidx q hq hm
  obtain ⟨b', hab', hb', rfl⟩ := hidx q' hq' hm'
  have hbb : b ≠ b' := fun h => hqq (by rw [h])
  have key : ∀ d, (∀ x ∈ C, ∀ y ∈ C, dist x y ≤ dist (v a) (v d)) →
      ∀ i j, i < j → j < i + 2 * N → dist (v i) (v j) ≤ dist (v a) (v d) :=
    fun d hd i j _ _ => hd (v i) (hv.mem i) (v j) (hv.mem j)
  obtain ⟨c, hc⟩ := exists_long_diameter hpoly _ hS hD hab hb hab' hb' hbb (key b hm)
    (key b' hm')
  refine ⟨fun i => v (c + i), isCcwEnum_shift hv h0 c, ?_⟩
  intro x hx y hy
  show dist x y ≤ dist (v (c + 0)) (v (c + (N + 1)))
  rw [Nat.add_zero, ← Nat.add_assoc]
  exact le_trans (hm x hx y hy) (hc a b hab hb)

/-! ## 4. The cap of a longest chord of span `N + 1`, when no vertex is on three longest chords

Let `v 0 v (N + 1)` be a longest chord. By Proposition E (2) the chords `v 0 v N` and
`v 1 v (N + 1)` are longest chords as well. Fishburn's Lemma 7 says that `v 0 v (N - 1)` and
`v 2 v (N + 1)` are shorter. PART 6 proves it with PART 7; in this part it is the pair of
hypotheses `h0`, `h2` of `double_diameter_caps`, `double_diameter_pattern` and
`double_diameter_nested`. These three and `double_diameter_lower` are what the proof of the
second half of the even case starts from (PART 9): they are (O1), (O3) and (O2) of
`lean/E-87/STATUS.md`, version 1. -/

/-- In the cap `v 0, ..., v (N + 1)` of a longest chord, a chord `v x v y` other than the side
has at least `y - x - 1` smaller distances. ((O2) of `lean/E-87/STATUS.md`; this is
`E71.cap_chord` of PART 2 for this cap.) -/
theorem double_diameter_lower {N : ℕ} {v : ℕ → Pt} (hv : CcwPolygon (2 * N) v) (hN : 2 ≤ N)
    (S : Finset ℝ) (hS : ∀ i j, i < j → j < i + 2 * N → dist (v i) (v j) ∈ S)
    (hmax : ∀ i j, i < j → j < i + 2 * N → dist (v i) (v j) ≤ dist (v 0) (v (N + 1))) :
    ∀ x y, x < y → y ≤ N + 1 → ¬(x = 0 ∧ y = N + 1) →
      y ≤ x + rk S (dist (v x) (v y)) + 1 := by
  intro x y hxy hy hne
  exact cap_chord hv hS (a := 0) (b := N + 1) (by omega)
    (fun t h1 h2 => ⟨hmax 0 t h1 (by omega), hmax t (N + 1) h2 (by omega)⟩)
    x y (Nat.zero_le x) hxy hy hne

/-- Let `v 0 v (N + 1)` be a longest chord and let `v 0 v (N - 1)` and `v 2 v (N + 1)` be
shorter. Then `v 0 v N` is strictly longer than every other chord of the cap `v 0, ..., v N`,
and `v 1 v (N + 1)` is strictly longer than every other chord of the cap
`v 1, ..., v (N + 1)`. (The hypotheses of Fishburn's Lemma 6: both sides are uniquely max.) -/
theorem double_diameter_caps {N : ℕ} {v : ℕ → Pt} (hv : CcwPolygon (2 * N) v) (hN : 2 ≤ N)
    (S : Finset ℝ) (hS : ∀ i j, i < j → j < i + 2 * N → dist (v i) (v j) ∈ S)
    (hcard : S.card ≤ N)
    (hmax : ∀ i j, i < j → j < i + 2 * N → dist (v i) (v j) ≤ dist (v 0) (v (N + 1)))
    (h0 : dist (v 0) (v (N - 1)) < dist (v 0) (v (N + 1)))
    (h2 : dist (v 2) (v (N + 1)) < dist (v 0) (v (N + 1))) :
    (∀ x y, 0 ≤ x → x < y → y ≤ N → ¬(x = 0 ∧ y = N) →
      dist (v x) (v y) < dist (v 0) (v N)) ∧
    (∀ x y, 1 ≤ x → x < y → y ≤ N + 1 → ¬(x = 1 ∧ y = N + 1) →
      dist (v x) (v y) < dist (v 1) (v (N + 1))) := by
  have hmax0 : ∀ i j, i < j → j < i + 2 * N →
      dist (v i) (v j) ≤ dist (v 0) (v (0 + N + 1)) := by
    simp only [Nat.zero_add]
    exact hmax
  obtain ⟨hp1, hp2⟩ := diameter_pair hv hN S hS hcard (a := 0) hmax0
  obtain ⟨-, hpat⟩ := diameter_pair_pattern hv hN S hS hcard (a := 0) hmax0
  simp only [Nat.zero_add] at hp1 hp2
  -- the longest chord has `N - 1` smaller distances, the chord `v 1 v N` has `N - 2`
  have hD : rk S (dist (v 0) (v (N + 1))) + 1 = N := by
    have h := hpat 0 N le_rfl (by omega) (by omega) (by omega) (by omega) (by omega)
    rw [hp1] at h
    omega
  have h1N : dist (v 1) (v N) < dist (v 0) (v (N + 1)) := by
    have h := hpat 1 N (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    rcases lt_or_eq_of_le (hmax 1 N (by omega) (by omega)) with h' | h'
    · exact h'
    · rw [h'] at h
      omega
  -- a longest chord inside the cap `v 0, ..., v (N + 1)` has span at least `N - 1`
  have key : ∀ x y, x < y → y ≤ N + 1 → dist (v 0) (v (N + 1)) ≤ dist (v x) (v y) →
      x + N ≤ y + 1 := by
    intro x y hxy hy hge
    exact (diameter_span hv S hS hcard hxy (by omega)
      (fun i j hij hj => le_trans (hmax i j hij hj) hge)).1
  constructor
  · intro x y _ hxy hy hne
    rw [hp1]
    by_contra hcon
    have hge : dist (v 0) (v (N + 1)) ≤ dist (v x) (v y) := not_lt.mp hcon
    have hsp := key x y hxy (by omega) hge
    have hcases : (x = 0 ∧ y = N - 1) ∨ (x = 1 ∧ y = N) := by omega
    rcases hcases with ⟨ex, ey⟩ | ⟨ex, ey⟩
    · rw [ex, ey] at hge
      exact absurd h0 (not_lt.mpr hge)
    · rw [ex, ey] at hge
      exact absurd h1N (not_lt.mpr hge)
  · intro x y hx hxy hy hne
    rw [hp2]
    by_contra hcon
    have hge : dist (v 0) (v (N + 1)) ≤ dist (v x) (v y) := not_lt.mp hcon
    have hsp := key x y hxy hy hge
    have hcases : (x = 2 ∧ y = N + 1) ∨ (x = 1 ∧ y = N) := by omega
    rcases hcases with ⟨ex, ey⟩ | ⟨ex, ey⟩
    · rw [ex, ey] at hge
      exact absurd h2 (not_lt.mpr hge)
    · rw [ex, ey] at hge
      exact absurd h1N (not_lt.mpr hge)

/-- **The pattern of the cap.** Let `v 0 v (N + 1)` be a longest chord and let `v 0 v (N - 1)`
and `v 2 v (N + 1)` be shorter. Then every chord `v x v y` of the cap `v 0, ..., v (N + 1)`
other than the side, with `N - 1 ≤ x + y ≤ N + 3`, has exactly `y - x - 1` smaller distances:
its length is the length that a chord of span `y - x` has in a regular polygon with `2 N + 1`
vertices. ((O1) of `lean/E-87/STATUS.md`. For `N ≤ x + y ≤ N + 2` this is
`diameter_pair_pattern` and needs neither `h0` nor `h2`.) -/
theorem double_diameter_pattern {N : ℕ} {v : ℕ → Pt} (hv : CcwPolygon (2 * N) v) (hN : 2 ≤ N)
    (S : Finset ℝ) (hS : ∀ i j, i < j → j < i + 2 * N → dist (v i) (v j) ∈ S)
    (hcard : S.card ≤ N)
    (hmax : ∀ i j, i < j → j < i + 2 * N → dist (v i) (v j) ≤ dist (v 0) (v (N + 1)))
    (h0 : dist (v 0) (v (N - 1)) < dist (v 0) (v (N + 1)))
    (h2 : dist (v 2) (v (N + 1)) < dist (v 0) (v (N + 1))) :
    ∀ x y, x < y → y ≤ N + 1 → ¬(x = 0 ∧ y = N + 1) → N ≤ x + y + 1 → x + y ≤ N + 3 →
      rk S (dist (v x) (v y)) + 1 = y - x := by
  obtain ⟨hA, hB⟩ := double_diameter_caps hv hN S hS hcard hmax h0 h2
  have hmax0 : ∀ i j, i < j → j < i + 2 * N →
      dist (v i) (v j) ≤ dist (v 0) (v (0 + N + 1)) := by
    simp only [Nat.zero_add]
    exact hmax
  obtain ⟨-, hpat⟩ := diameter_pair_pattern hv hN S hS hcard (a := 0) hmax0
  have hrkA : rk S (dist (v 0) (v N)) + 1 ≤ N - 0 := by
    have h := rk_lt_card (hS 0 N (by omega) (by omega))
    omega
  have hrkB : rk S (dist (v 1) (v (N + 1))) + 1 ≤ N + 1 - 1 := by
    have h := rk_lt_card (hS 1 (N + 1) (by omega) (by omega))
    omega
  intro x y hxy hy hne h1 h3
  rcases Nat.lt_or_ge (x + y) N with h | h
  · -- `x + y = N - 1`: a centred chord of the cap `v 0, ..., v N`
    exact cap_zigzag hv hS (a := 0) (b := N) (by omega) hA hrkA x y (Nat.zero_le x) hxy
      (by omega) (by omega) (by omega)
  · rcases Nat.lt_or_ge (N + 2) (x + y) with h' | h'
    · -- `x + y = N + 3`: a centred chord of the cap `v 1, ..., v (N + 1)`
      exact cap_zigzag hv hS (a := 1) (b := N + 1) (by omega) hB hrkB x y (by omega) hxy hy
        (by omega) (by omega)
    · exact hpat x y (Nat.zero_le x) hxy (by omega) (by omega) (by omega) (by omega)

/-- **The nested caps.** Under the hypotheses of `double_diameter_pattern`, for `2 i < N` the
chord `v i v (N - i)` is strictly longer than every other chord of the cap
`v i, ..., v (N - i)`, and the chord `v (1 + i) v (N + 1 - i)` is strictly longer than every
other chord of the cap `v (1 + i), ..., v (N + 1 - i)`. ((O3) of `lean/E-87/STATUS.md`.) -/
theorem double_diameter_nested {N : ℕ} {v : ℕ → Pt} (hv : CcwPolygon (2 * N) v) (hN : 2 ≤ N)
    (S : Finset ℝ) (hS : ∀ i j, i < j → j < i + 2 * N → dist (v i) (v j) ∈ S)
    (hcard : S.card ≤ N)
    (hmax : ∀ i j, i < j → j < i + 2 * N → dist (v i) (v j) ≤ dist (v 0) (v (N + 1)))
    (h0 : dist (v 0) (v (N - 1)) < dist (v 0) (v (N + 1)))
    (h2 : dist (v 2) (v (N + 1)) < dist (v 0) (v (N + 1))) :
    (∀ i, 2 * i < N → ∀ x y, i ≤ x → x < y → y ≤ N - i → ¬(x = i ∧ y = N - i) →
      dist (v x) (v y) < dist (v i) (v (N - i))) ∧
    (∀ i, 2 * i < N → ∀ x y, 1 + i ≤ x → x < y → y ≤ N + 1 - i →
      ¬(x = 1 + i ∧ y = N + 1 - i) →
      dist (v x) (v y) < dist (v (1 + i)) (v (N + 1 - i))) := by
  obtain ⟨hA, hB⟩ := double_diameter_caps hv hN S hS hcard hmax h0 h2
  have hrkA : rk S (dist (v 0) (v N)) + 1 ≤ N - 0 := by
    have h := rk_lt_card (hS 0 N (by omega) (by omega))
    omega
  have hrkB : rk S (dist (v 1) (v (N + 1))) + 1 ≤ N + 1 - 1 := by
    have h := rk_lt_card (hS 1 (N + 1) (by omega) (by omega))
    omega
  constructor
  · intro i hi
    have h := (cap_nested hv hS (a := 0) (b := N) (by omega) hA hrkA i (by omega)).1
    simp only [Nat.zero_add] at h
    exact h
  · intro i hi
    exact (cap_nested hv hS (a := 1) (b := N + 1) (by omega) hB hrkB i (by omega)).1

end E101

/-!
# PART 4: the arc circle lemma for a window (experiment E-88)

The lines from the heading `B. The arc circle lemma` to the end of `arc_window_equidistant` are
lines 173 to 1153 of `lean/E-88/ArcWindow.lean`, version 1, copied without change: part B of that
file, the work of E-88. Nothing in PART 4 is the work of E-101. Part A of that file is text of
PART 1 and is not repeated here. Part B of `lean/E-88/ArcRegular.lean` is not in this file: every
theorem of it is in this part with the same name.
-/

namespace E51

open scoped Classical

/-! ## B. The arc circle lemma (experiment E-88)

`v` lists the points of a strictly convex polygon counterclockwise, with period `n`.

* `arc_window`: if the `m` consecutive points `v a, ..., v (a + m - 1)`, `3 ≤ m ≤ n`, have
  equally long sides and equally long chords of span 2, they are equally spaced on a circle.
* `arc_window_chord_eq`: then two chords of the window with the same span are equally long.
* `arc_window_regular`: if moreover two chords between points of this window have different
  spans `k`, `k'` and the same length, the step angle is `2 π / (k + k')`, so the points of the
  window are the vertices number `0, ..., m - 1` of a regular polygon with `k + k'` vertices.
* `arc_window_chord_lt`, `arc_window_chord_cmp_of_eq`, `arc_polar_chord_cmp`: which of two
  chords of the window is the longer one (section B.5).
* `arc_window_equidistant`, `arc_polar_centre`: a point at the same distance from three points
  of the window is the centre of the circle (section B.5).
* `arc_circle`, `arc_isRegular`: the case `m = n`, `n` even, `k + k' = n + 1`. This is the
  statement proposed by E-59: the `n` points are the vertices number `0, ..., n - 1` of a
  regular polygon with `n + 1` vertices.

Proof. Write `x i`, `y i` for the coordinates of `v (a + i)`, `i < m`.
1. Equal sides, equal chords of span 2 and the counterclockwise triangles
   `v i, v (i+1), v (i+2)` give one rotation `(p, -q; q, p)`, `q > 0`, that takes each edge
   vector of the window to the next one (`arc_real_rotation`).
2. The rotation has a fixed point `c`, and `v (i+1) - c` is the rotation of `v i - c`
   (`arc_real_centre`).
3. So `v (a + i) = c + ρ (cos (θ + i φ), sin (θ + i φ))` for `i < m`, with `0 < φ ≤ π`
   (`arc_real_angles`).
4. The counterclockwise triangles `v a, v (a+j), v (a+j+1)` give `0 < j φ / 2 < π` for
   `1 ≤ j < m` (`arc_real_lt_pi`).
5. A chord of span `k` of the window has squared length `ρ² (2 - 2 cos (k φ))`
   (`arc_chord_sq`). Two different angles in `(0, π)` whose doubles have the same cosine add up
   to `π` (`arc_angle_sum`). So two equally long chords of different spans `k`, `k'` give
   `(k + k') φ = 2 π` (`arc_real_close_ne`). When `m` is even and `k + k' = m + 1`, the spans
   are different, because their sum is odd (`arc_real_close`).

Steps 1 to 4 are the steps of the circle lemma of E-82 (`ec_real_rotation`, `ec_real_centre`,
`ec_real_angles` and parts (b), (c) of `ec_real_close`) with every index kept inside the window:
the proofs are E-82's proofs with the bounds on the indices added. Step 5 and everything after
it are new. -/

/-! ### B.1 The steps for two real sequences `x`, `y` and a window `0, ..., m - 1` -/

/-- Step 1 for a window: one rotation takes each edge vector of the window to the next one. -/
theorem arc_real_rotation (x y : ℕ → ℝ) {m : ℕ} (hm : 3 ≤ m) {s2 D : ℝ}
    (hS : ∀ i, i + 1 < m → (x (i + 1) - x i) ^ 2 + (y (i + 1) - y i) ^ 2 = s2)
    (hD : ∀ i, i + 2 < m → (x (i + 2) - x i) ^ 2 + (y (i + 2) - y i) ^ 2 = D)
    (hC : ∀ i, i + 2 < m → 0 < (x (i + 1) - x i) * (y (i + 2) - y (i + 1))
      - (y (i + 1) - y i) * (x (i + 2) - x (i + 1))) :
    ∃ p q : ℝ, 0 < q ∧ p ^ 2 + q ^ 2 = 1 ∧ 0 < (x 1 - x 0) ^ 2 + (y 1 - y 0) ^ 2 ∧
      ∀ i, i + 2 < m →
        x (i + 2) - x (i + 1) = p * (x (i + 1) - x i) - q * (y (i + 1) - y i) ∧
        y (i + 2) - y (i + 1) = q * (x (i + 1) - x i) + p * (y (i + 1) - y i) := by
  have hC0 : 0 < (x 1 - x 0) * (y 2 - y 1) - (y 1 - y 0) * (x 2 - x 1) := by
    have h0 := hC 0 (by omega)
    simp only [zero_add] at h0
    exact h0
  have hS0 : (x 1 - x 0) ^ 2 + (y 1 - y 0) ^ 2 = s2 := by
    have h0 := hS 0 (by omega)
    simp only [zero_add] at h0
    exact h0
  have hs2raw : 0 < (x 1 - x 0) ^ 2 + (y 1 - y 0) ^ 2 := by
    by_contra hcon
    have ha : x 1 - x 0 = 0 := by
      have h : (x 1 - x 0) ^ 2 ≤ 0 := by nlinarith [sq_nonneg (y 1 - y 0)]
      exact (pow_eq_zero_iff two_ne_zero).mp (le_antisymm h (sq_nonneg _))
    have hb : y 1 - y 0 = 0 := by
      have h : (y 1 - y 0) ^ 2 ≤ 0 := by nlinarith [sq_nonneg (x 1 - x 0)]
      exact (pow_eq_zero_iff two_ne_zero).mp (le_antisymm h (sq_nonneg _))
    rw [ha, hb] at hC0
    simp at hC0
  obtain ⟨Q, hQdef⟩ : ∃ Q : ℝ, (x 1 - x 0) * (y 2 - y 1) - (y 1 - y 0) * (x 2 - x 1) = Q :=
    ⟨_, rfl⟩
  have hs2 : 0 < s2 := by
    rw [← hS0]
    exact hs2raw
  have hQpos : 0 < Q := by
    rw [← hQdef]
    exact hC0
  -- the inner product of consecutive edges is constant
  have hP : ∀ i, i + 2 < m → (x (i + 1) - x i) * (x (i + 2) - x (i + 1))
      + (y (i + 1) - y i) * (y (i + 2) - y (i + 1)) = (D - 2 * s2) / 2 := by
    intro i hi
    have h1 := hS i (by omega)
    have h2 : (x (i + 2) - x (i + 1)) ^ 2 + (y (i + 2) - y (i + 1)) ^ 2 = s2 :=
      hS (i + 1) (by omega)
    have h3 := hD i hi
    linear_combination (1 / 2 : ℝ) * h3 - (1 / 2 : ℝ) * h1 - (1 / 2 : ℝ) * h2
  -- the square of the cross product of consecutive edges is constant (Lagrange's identity)
  have hL : ∀ i, i + 2 < m → ((x (i + 1) - x i) * (y (i + 2) - y (i + 1))
      - (y (i + 1) - y i) * (x (i + 2) - x (i + 1))) ^ 2
      = s2 ^ 2 - ((D - 2 * s2) / 2) ^ 2 := by
    intro i hi
    have h1 := hS i (by omega)
    have h2 : (x (i + 2) - x (i + 1)) ^ 2 + (y (i + 2) - y (i + 1)) ^ 2 = s2 :=
      hS (i + 1) (by omega)
    have h3 := hP i hi
    linear_combination ((x (i + 2) - x (i + 1)) ^ 2 + (y (i + 2) - y (i + 1)) ^ 2) * h1
      + s2 * h2
      - ((x (i + 1) - x i) * (x (i + 2) - x (i + 1))
          + (y (i + 1) - y i) * (y (i + 2) - y (i + 1)) + (D - 2 * s2) / 2) * h3
  have hL0 : Q ^ 2 = s2 ^ 2 - ((D - 2 * s2) / 2) ^ 2 := by
    have h0 := hL 0 (by omega)
    simp only [zero_add] at h0
    rw [hQdef] at h0
    exact h0
  -- so the cross product itself is constant, being positive
  have hQ : ∀ i, i + 2 < m → (x (i + 1) - x i) * (y (i + 2) - y (i + 1))
      - (y (i + 1) - y i) * (x (i + 2) - x (i + 1)) = Q := by
    intro i hi
    have hpos := hC i hi
    have hsq : ((x (i + 1) - x i) * (y (i + 2) - y (i + 1))
        - (y (i + 1) - y i) * (x (i + 2) - x (i + 1))) ^ 2 = Q ^ 2 := by
      rw [hL i hi, hL0]
    have habs := (sq_eq_sq_iff_abs_eq_abs _ _).mp hsq
    rw [abs_of_pos hpos, abs_of_pos hQpos] at habs
    exact habs
  have hne : s2 ≠ 0 := hs2.ne'
  refine ⟨(D - 2 * s2) / 2 / s2, Q / s2, div_pos hQpos hs2, ?_, hs2raw, ?_⟩
  · have h0' : ((D - 2 * s2) / 2) ^ 2 + Q ^ 2 = s2 ^ 2 := by linarith
    rw [div_pow ((D - 2 * s2) / 2) s2, div_pow Q s2, ← add_div, h0',
      div_self (pow_ne_zero 2 hne)]
  · intro i hi
    exact ec_rot_step hs2 (hS i (by omega)) (hP i hi) (hQ i hi)

/-- Step 2 for a window: the fixed point of the rotation. -/
theorem arc_real_centre (x y : ℕ → ℝ) {m : ℕ} {p q : ℝ} (hq : 0 < q) (hpq : p ^ 2 + q ^ 2 = 1)
    (h01 : 0 < (x 1 - x 0) ^ 2 + (y 1 - y 0) ^ 2)
    (hrot : ∀ i, i + 2 < m →
      x (i + 2) - x (i + 1) = p * (x (i + 1) - x i) - q * (y (i + 1) - y i) ∧
      y (i + 2) - y (i + 1) = q * (x (i + 1) - x i) + p * (y (i + 1) - y i)) :
    ∃ c0 c1 ρ : ℝ, 0 < ρ ∧ (x 0 - c0) ^ 2 + (y 0 - c1) ^ 2 = ρ ^ 2 ∧ ∀ i, i + 1 < m →
      x (i + 1) - c0 = p * (x i - c0) - q * (y i - c1) ∧
      y (i + 1) - c1 = q * (x i - c0) + p * (y i - c1) := by
  have hp1 : p < 1 := by nlinarith [mul_pos hq hq]
  have hΔ : 0 < 2 - 2 * p := by linarith
  have hΔne : 2 - 2 * p ≠ 0 := hΔ.ne'
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = ((p - 1) * (x 1 - x 0) + q * (y 1 - y 0)) / (2 - 2 * p) :=
    ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w : ℝ, w = (-q * (x 1 - x 0) + (p - 1) * (y 1 - y 0)) / (2 - 2 * p) :=
    ⟨_, rfl⟩
  have hu' : u * (2 - 2 * p) = (p - 1) * (x 1 - x 0) + q * (y 1 - y 0) := by
    rw [hu, div_mul_cancel₀ _ hΔne]
  have hw' : w * (2 - 2 * p) = -q * (x 1 - x 0) + (p - 1) * (y 1 - y 0) := by
    rw [hw, div_mul_cancel₀ _ hΔne]
  have hb0 : x 1 - x 0 = (p - 1) * u - q * w := by
    have h : (x 1 - x 0) * (2 - 2 * p) = ((p - 1) * u - q * w) * (2 - 2 * p) := by
      linear_combination (-(p - 1)) * hu' + q * hw' - (x 1 - x 0) * hpq
    exact mul_right_cancel₀ hΔne h
  have hb1 : y 1 - y 0 = q * u + (p - 1) * w := by
    have h : (y 1 - y 0) * (2 - 2 * p) = (q * u + (p - 1) * w) * (2 - 2 * p) := by
      linear_combination (-q) * hu' - (p - 1) * hw' - (y 1 - y 0) * hpq
    exact mul_right_cancel₀ hΔne h
  have hρ2 : 0 < u ^ 2 + w ^ 2 := by
    by_contra hcon
    have hu0 : u = 0 := by
      have h : u ^ 2 ≤ 0 := by nlinarith [sq_nonneg w]
      exact (pow_eq_zero_iff two_ne_zero).mp (le_antisymm h (sq_nonneg _))
    have hw0 : w = 0 := by
      have h : w ^ 2 ≤ 0 := by nlinarith [sq_nonneg u]
      exact (pow_eq_zero_iff two_ne_zero).mp (le_antisymm h (sq_nonneg _))
    have ha : x 1 - x 0 = 0 := by
      rw [hb0, hu0, hw0]
      ring
    have hb : y 1 - y 0 = 0 := by
      rw [hb1, hu0, hw0]
      ring
    rw [ha, hb] at h01
    simp at h01
  refine ⟨x 0 - u, y 0 - w, Real.sqrt (u ^ 2 + w ^ 2), Real.sqrt_pos.mpr hρ2, ?_, ?_⟩
  · rw [Real.sq_sqrt hρ2.le]
    ring
  · intro i
    induction i with
    | zero =>
      intro _
      simp only [zero_add]
      constructor
      · linear_combination hb0
      · linear_combination hb1
    | succ i ih =>
      intro hi
      obtain ⟨ih0, ih1⟩ := ih (by omega)
      obtain ⟨hr0, hr1⟩ := hrot i (by omega)
      have e2 : i + 1 + 1 = i + 2 := rfl
      rw [e2]
      constructor
      · linear_combination hr0 + ih0
      · linear_combination hr1 + ih1

/-- Step 3 for a window: the points in polar form around the centre, with a step angle in
`(0, π]`. -/
theorem arc_real_angles (x y : ℕ → ℝ) {m : ℕ} {p q c0 c1 ρ : ℝ} (hq : 0 < q)
    (hpq : p ^ 2 + q ^ 2 = 1) (hρ : 0 < ρ) (h0 : (x 0 - c0) ^ 2 + (y 0 - c1) ^ 2 = ρ ^ 2)
    (hrec : ∀ i, i + 1 < m →
      x (i + 1) - c0 = p * (x i - c0) - q * (y i - c1) ∧
      y (i + 1) - c1 = q * (x i - c0) + p * (y i - c1)) :
    ∃ θ φ : ℝ, 0 < φ ∧ φ ≤ Real.pi ∧ ∀ i : ℕ, i < m →
      x i = c0 + ρ * Real.cos (θ + i * φ) ∧ y i = c1 + ρ * Real.sin (θ + i * φ) := by
  have hp : |p| ≤ 1 := (sq_le_one_iff_abs_le_one p).mp (by nlinarith [sq_nonneg q])
  obtain ⟨hp1, hp2⟩ := abs_le.mp hp
  have hcφ : Real.cos (Real.arccos p) = p := Real.cos_arccos hp1 hp2
  have hsφ : Real.sin (Real.arccos p) = q := by
    have e : 1 - p ^ 2 = q ^ 2 := by linarith
    rw [Real.sin_arccos, e, Real.sqrt_sq hq.le]
  have hφpos : 0 < Real.arccos p := by
    rw [Real.arccos_pos]
    nlinarith [mul_pos hq hq]
  have hρne : ρ ≠ 0 := hρ.ne'
  have hunit : ((x 0 - c0) / ρ) ^ 2 + ((y 0 - c1) / ρ) ^ 2 = 1 := by
    rw [div_pow, div_pow, ← add_div, h0, div_self (pow_ne_zero 2 hρne)]
  obtain ⟨θ, hcθ, hsθ⟩ := ec_exists_angle hunit
  refine ⟨θ, Real.arccos p, hφpos, Real.arccos_le_pi p, ?_⟩
  intro i
  induction i with
  | zero =>
    intro _
    simp only [Nat.cast_zero, zero_mul, add_zero]
    rw [hcθ, hsθ, mul_div_cancel₀ _ hρne, mul_div_cancel₀ _ hρne]
    constructor
    · ring
    · ring
  | succ i ih =>
    intro hi
    obtain ⟨ih0, ih1⟩ := ih (by omega)
    obtain ⟨hr0, hr1⟩ := hrec i hi
    have e : θ + ((i + 1 : ℕ) : ℝ) * Real.arccos p
        = (θ + (i : ℝ) * Real.arccos p) + Real.arccos p := by
      push_cast
      ring
    rw [e, Real.cos_add (θ + (i : ℝ) * Real.arccos p) (Real.arccos p),
      Real.sin_add (θ + (i : ℝ) * Real.arccos p) (Real.arccos p), hcφ, hsφ]
    constructor
    · linear_combination hr0 + p * ih0 - q * ih1
    · linear_combination hr1 + q * ih0 + p * ih1

/-- Step 4 for a window: the counterclockwise triangles `v 0, v j, v (j+1)` keep every angle
`j φ / 2`, `1 ≤ j < m`, strictly between `0` and `π`. -/
theorem arc_real_lt_pi (x y : ℕ → ℝ) {m : ℕ} {c0 c1 ρ θ φ : ℝ} (hρ : 0 < ρ)
    (hφ0 : 0 < φ) (hφπ : φ ≤ Real.pi)
    (hform : ∀ i : ℕ, i < m →
      x i = c0 + ρ * Real.cos (θ + i * φ) ∧ y i = c1 + ρ * Real.sin (θ + i * φ))
    (hccw : ∀ j, 1 ≤ j → j + 1 < m →
      0 < (x j - x 0) * (y (j + 1) - y 0) - (y j - y 0) * (x (j + 1) - x 0)) :
    ∀ j : ℕ, 1 ≤ j → j < m → 0 < (j : ℝ) * φ / 2 ∧ (j : ℝ) * φ / 2 < Real.pi := by
  have hA0 : 0 < φ / 2 := by linarith
  have hAπ : φ / 2 < Real.pi := by linarith [Real.pi_pos]
  have hsA : 0 < Real.sin (φ / 2) := Real.sin_pos_of_pos_of_lt_pi hA0 hAπ
  have hprod : ∀ j : ℕ, 1 ≤ j → j + 1 < m →
      0 < Real.sin ((j : ℝ) * φ / 2) * Real.sin (φ / 2 + (j : ℝ) * φ / 2) := by
    intro j hj1 hjm
    have hx0 : x 0 = c0 + ρ * Real.cos θ := by
      have h := (hform 0 (by omega)).1
      simp only [Nat.cast_zero, zero_mul, add_zero] at h
      exact h
    have hy0 : y 0 = c1 + ρ * Real.sin θ := by
      have h := (hform 0 (by omega)).2
      simp only [Nat.cast_zero, zero_mul, add_zero] at h
      exact h
    have h := hccw j hj1 hjm
    have hxj : x j = c0 + ρ * Real.cos (θ + 2 * ((j : ℝ) * φ / 2)) := by
      have e : θ + 2 * ((j : ℝ) * φ / 2) = θ + (j : ℝ) * φ := by ring
      rw [e]
      exact (hform j (by omega)).1
    have hyj : y j = c1 + ρ * Real.sin (θ + 2 * ((j : ℝ) * φ / 2)) := by
      have e : θ + 2 * ((j : ℝ) * φ / 2) = θ + (j : ℝ) * φ := by ring
      rw [e]
      exact (hform j (by omega)).2
    have hxj1 : x (j + 1) = c0 + ρ * Real.cos (θ + 2 * (φ / 2 + (j : ℝ) * φ / 2)) := by
      have e : θ + 2 * (φ / 2 + (j : ℝ) * φ / 2) = θ + ((j + 1 : ℕ) : ℝ) * φ := by
        push_cast
        ring
      rw [e]
      exact (hform (j + 1) hjm).1
    have hyj1 : y (j + 1) = c1 + ρ * Real.sin (θ + 2 * (φ / 2 + (j : ℝ) * φ / 2)) := by
      have e : θ + 2 * (φ / 2 + (j : ℝ) * φ / 2) = θ + ((j + 1 : ℕ) : ℝ) * φ := by
        push_cast
        ring
      rw [e]
      exact (hform (j + 1) hjm).2
    rw [hxj, hyj, hxj1, hyj1, hx0, hy0, ec_cross_formula] at h
    by_contra hneg
    have hnn := mul_nonneg (mul_pos (pow_pos hρ 2) hsA).le (neg_nonneg.mpr (not_lt.mp hneg))
    linarith
  intro j hj1
  induction j, hj1 using Nat.le_induction with
  | base =>
    intro _
    simp only [Nat.cast_one, one_mul]
    exact ⟨hA0, hAπ⟩
  | succ j hj ih =>
    intro hjm
    obtain ⟨ih0, ihπ⟩ := ih (by omega)
    have hp := hprod j hj hjm
    have hsj : 0 < Real.sin ((j : ℝ) * φ / 2) := Real.sin_pos_of_pos_of_lt_pi ih0 ihπ
    have hsj1 : 0 < Real.sin (φ / 2 + (j : ℝ) * φ / 2) := by
      by_contra hneg
      have hnn := mul_nonneg hsj.le (neg_nonneg.mpr (not_lt.mp hneg))
      linarith
    have e : ((j + 1 : ℕ) : ℝ) * φ / 2 = φ / 2 + (j : ℝ) * φ / 2 := by
      push_cast
      ring
    rw [e]
    refine ⟨by linarith, ?_⟩
    by_contra hlt
    have hge : Real.pi ≤ φ / 2 + (j : ℝ) * φ / 2 := not_lt.mp hlt
    have h1 : 0 ≤ Real.sin (φ / 2 + (j : ℝ) * φ / 2 - Real.pi) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
    rw [Real.sin_sub_pi] at h1
    linarith

/-- The squared length of the chord of a circle of radius `ρ` between the angles `α` and
`α + δ` is `ρ² (2 - 2 cos δ)`. -/
theorem arc_chord_sq (c0 c1 ρ α δ : ℝ) :
    (c0 + ρ * Real.cos (α + δ) - (c0 + ρ * Real.cos α)) ^ 2
        + (c1 + ρ * Real.sin (α + δ) - (c1 + ρ * Real.sin α)) ^ 2
      = ρ ^ 2 * (2 - 2 * Real.cos δ) := by
  rw [Real.cos_add, Real.sin_add]
  linear_combination (ρ ^ 2 * ((Real.cos δ - 1) ^ 2 + Real.sin δ ^ 2)) * Real.sin_sq_add_cos_sq α
    + ρ ^ 2 * Real.sin_sq_add_cos_sq δ

/-- Two different angles in `(0, π)` whose doubles have the same cosine add up to `π`. -/
theorem arc_angle_sum {α β : ℝ} (hα0 : 0 < α) (hαπ : α < Real.pi) (hβ0 : 0 < β)
    (hβπ : β < Real.pi) (hne : α ≠ β) (h : Real.cos (2 * α) = Real.cos (2 * β)) :
    α + β = Real.pi := by
  have h2 : Real.cos α ^ 2 = Real.cos β ^ 2 := by
    rw [Real.cos_two_mul, Real.cos_two_mul] at h
    linarith
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h2 with h3 | h3
  · exact absurd (Real.injOn_cos ⟨hα0.le, hαπ.le⟩ ⟨hβ0.le, hβπ.le⟩ h3) hne
  · have h4 : Real.cos α = Real.cos (Real.pi - β) := by
      rw [Real.cos_pi_sub]
      exact h3
    have h5 : α = Real.pi - β :=
      Real.injOn_cos ⟨hα0.le, hαπ.le⟩ ⟨by linarith, by linarith⟩ h4
    linarith

/-- Step 5 for a window: two chords of the window with different spans and the same length
force the step angle `2 π / (k + k')`, where `k` and `k'` are the two spans. -/
theorem arc_real_close_ne (x y : ℕ → ℝ) {m : ℕ} {c0 c1 ρ θ φ : ℝ} (hρ : 0 < ρ) (hφ0 : 0 < φ)
    (hform : ∀ i : ℕ, i < m →
      x i = c0 + ρ * Real.cos (θ + i * φ) ∧ y i = c1 + ρ * Real.sin (θ + i * φ))
    (hlt : ∀ j : ℕ, 1 ≤ j → j < m → 0 < (j : ℝ) * φ / 2 ∧ (j : ℝ) * φ / 2 < Real.pi)
    {i j i' j' : ℕ} (hij : i < j) (hj : j < m) (hij' : i' < j') (hj' : j' < m)
    (hne : j - i ≠ j' - i')
    (hd : (x j - x i) ^ 2 + (y j - y i) ^ 2 = (x j' - x i') ^ 2 + (y j' - y i') ^ 2) :
    (((j - i : ℕ) : ℝ) + ((j' - i' : ℕ) : ℝ)) * φ = 2 * Real.pi := by
  have hchord : ∀ u w : ℕ, u < w → w < m →
      (x w - x u) ^ 2 + (y w - y u) ^ 2
        = ρ ^ 2 * (2 - 2 * Real.cos (((w - u : ℕ) : ℝ) * φ)) := by
    intro u w huw hw
    have e : θ + (w : ℝ) * φ = θ + (u : ℝ) * φ + ((w - u : ℕ) : ℝ) * φ := by
      rw [Nat.cast_sub huw.le]
      ring
    rw [(hform w hw).1, (hform w hw).2, (hform u (by omega)).1, (hform u (by omega)).2, e]
    exact arc_chord_sq c0 c1 ρ (θ + (u : ℝ) * φ) (((w - u : ℕ) : ℝ) * φ)
  have hcos : Real.cos (((j - i : ℕ) : ℝ) * φ) = Real.cos (((j' - i' : ℕ) : ℝ) * φ) := by
    have h := (hchord i j hij hj).symm.trans (hd.trans (hchord i' j' hij' hj'))
    have h' := mul_left_cancel₀ (pow_ne_zero 2 hρ.ne') h
    linarith
  obtain ⟨hk0, hkπ⟩ := hlt (j - i) (by omega) (by omega)
  obtain ⟨hk0', hkπ'⟩ := hlt (j' - i') (by omega) (by omega)
  have hne' : ((j - i : ℕ) : ℝ) * φ / 2 ≠ ((j' - i' : ℕ) : ℝ) * φ / 2 := by
    intro h
    have h3 : ((j - i : ℕ) : ℝ) * φ = ((j' - i' : ℕ) : ℝ) * φ := by linarith
    have h4 : j - i = j' - i' := Nat.cast_injective (mul_right_cancel₀ hφ0.ne' h3)
    exact hne h4
  have hcos2 : Real.cos (2 * (((j - i : ℕ) : ℝ) * φ / 2))
      = Real.cos (2 * (((j' - i' : ℕ) : ℝ) * φ / 2)) := by
    have e1 : 2 * (((j - i : ℕ) : ℝ) * φ / 2) = ((j - i : ℕ) : ℝ) * φ := by ring
    have e2 : 2 * (((j' - i' : ℕ) : ℝ) * φ / 2) = ((j' - i' : ℕ) : ℝ) * φ := by ring
    rw [e1, e2]
    exact hcos
  have hsumA := arc_angle_sum hk0 hkπ hk0' hkπ' hne' hcos2
  linear_combination 2 * hsumA

/-! ### B.2 The window circle lemma -/

/-- **The window circle lemma.** `v` lists the vertices of a strictly convex polygon
counterclockwise with period `n`. If the sides between the `m` consecutive points
`v a, ..., v (a + m - 1)`, `3 ≤ m ≤ n`, are equally long and the chords of span 2 between them
are equally long, then these points are equally spaced on a circle: `v (a + i)` is at the angle
`θ + i φ`, and `i φ < 2 π` for `i < m`. -/
theorem arc_window {n : ℕ} {v : ℕ → Pt} (hv : CcwPolygon n v) {m : ℕ} (hm : 3 ≤ m)
    (hmn : m ≤ n) (a : ℕ) (s t : ℝ)
    (h1 : ∀ i, a ≤ i → i + 1 < a + m → dist (v i) (v (i + 1)) = s)
    (h2 : ∀ i, a ≤ i → i + 2 < a + m → dist (v i) (v (i + 2)) = t) :
    ∃ c : Pt, ∃ ρ θ φ : ℝ, 0 < ρ ∧ 0 < φ ∧ (∀ i : ℕ, i < m → (i : ℝ) * φ < 2 * Real.pi) ∧
      ∀ i : ℕ, i < m →
        v (a + i) 0 = c 0 + ρ * Real.cos (θ + i * φ) ∧
        v (a + i) 1 = c 1 + ρ * Real.sin (θ + i * φ) := by
  have hS : ∀ i, i + 1 < m → (v (a + (i + 1)) 0 - v (a + i) 0) ^ 2
      + (v (a + (i + 1)) 1 - v (a + i) 1) ^ 2 = s ^ 2 := by
    intro i hi
    have h := h1 (a + i) (by omega) (by omega)
    rw [Nat.add_assoc] at h
    have h' := congrArg (fun r => r ^ 2) h
    simp only [ec_dist_sq] at h'
    linear_combination h'
  have hD : ∀ i, i + 2 < m → (v (a + (i + 2)) 0 - v (a + i) 0) ^ 2
      + (v (a + (i + 2)) 1 - v (a + i) 1) ^ 2 = t ^ 2 := by
    intro i hi
    have h := h2 (a + i) (by omega) (by omega)
    rw [Nat.add_assoc] at h
    have h' := congrArg (fun r => r ^ 2) h
    simp only [ec_dist_sq] at h'
    linear_combination h'
  have hC : ∀ i, i + 2 < m → 0 < (v (a + (i + 1)) 0 - v (a + i) 0)
        * (v (a + (i + 2)) 1 - v (a + (i + 1)) 1)
      - (v (a + (i + 1)) 1 - v (a + i) 1) * (v (a + (i + 2)) 0 - v (a + (i + 1)) 0) := by
    intro i hi
    have h := hv.ccw (a + i) (a + i + 1) (a + i + 2) (by omega) (by omega) (by omega)
    simp only [cross2, PiLp.sub_apply, Nat.add_assoc] at h
    linarith
  obtain ⟨p, q, hq, hpq, h01, hrot⟩ :=
    arc_real_rotation (fun i => v (a + i) 0) (fun i => v (a + i) 1) hm hS hD hC
  obtain ⟨c0, c1, ρ, hρ, h0, hrec⟩ :=
    arc_real_centre (fun i => v (a + i) 0) (fun i => v (a + i) 1) hq hpq h01 hrot
  obtain ⟨θ, φ, hφ0, hφπ, hform⟩ :=
    arc_real_angles (fun i => v (a + i) 0) (fun i => v (a + i) 1) hq hpq hρ h0 hrec
  have hccw : ∀ j, 1 ≤ j → j + 1 < m →
      0 < (v (a + j) 0 - v (a + 0) 0) * (v (a + (j + 1)) 1 - v (a + 0) 1)
        - (v (a + j) 1 - v (a + 0) 1) * (v (a + (j + 1)) 0 - v (a + 0) 0) := by
    intro j hj1 hjm
    have h := hv.ccw a (a + j) (a + j + 1) (by omega) (by omega) (by omega)
    simp only [cross2, PiLp.sub_apply, Nat.add_assoc] at h
    exact h
  have hlt := arc_real_lt_pi (fun i => v (a + i) 0) (fun i => v (a + i) 1) hρ hφ0 hφπ hform hccw
  refine ⟨WithLp.toLp 2 ![c0, c1], ρ, θ, φ, hρ, hφ0, ?_, ?_⟩
  · intro i hi
    rcases Nat.eq_zero_or_pos i with hi0 | hipos
    · rw [hi0, Nat.cast_zero, zero_mul]
      exact mul_pos two_pos Real.pi_pos
    · have h := (hlt i hipos hi).2
      linarith
  · intro i hi
    have hc0 : (WithLp.toLp 2 ![c0, c1] : Pt) 0 = c0 := rfl
    have hc1 : (WithLp.toLp 2 ![c0, c1] : Pt) 1 = c1 := rfl
    rw [hc0, hc1]
    exact hform i hi

/-- **The window circle lemma, with two equal chords.** In addition to the hypotheses of
`arc_window`, two chords between points of the window have different spans `j - i` and
`j' - i'` and the same length. Then the step angle is `2 π / K` with `K = (j - i) + (j' - i')`:
the point `v (a + l)`, `l < m`, is the vertex number `l` of a regular polygon with `K`
vertices. -/
theorem arc_window_regular {n : ℕ} {v : ℕ → Pt} (hv : CcwPolygon n v) {m : ℕ} (hm : 3 ≤ m)
    (hmn : m ≤ n) (a : ℕ) (s t : ℝ)
    (h1 : ∀ i, a ≤ i → i + 1 < a + m → dist (v i) (v (i + 1)) = s)
    (h2 : ∀ i, a ≤ i → i + 2 < a + m → dist (v i) (v (i + 2)) = t)
    {i j i' j' : ℕ} (hai : a ≤ i) (hij : i < j) (hj : j < a + m) (hai' : a ≤ i')
    (hij' : i' < j') (hj' : j' < a + m) (hne : j - i ≠ j' - i')
    (hd : dist (v i) (v j) = dist (v i') (v j')) :
    ∃ c : Pt, ∃ ρ θ : ℝ, 0 < ρ ∧ ∀ l : ℕ, l < m →
      v (a + l) 0 = c 0 + ρ * Real.cos (θ + 2 * Real.pi * l / ((j - i) + (j' - i') : ℕ)) ∧
      v (a + l) 1 = c 1 + ρ * Real.sin (θ + 2 * Real.pi * l / ((j - i) + (j' - i') : ℕ)) := by
  obtain ⟨c, ρ, θ, φ, hρ, hφ0, hbound, hform⟩ := arc_window hv hm hmn a s t h1 h2
  have hlt : ∀ l : ℕ, 1 ≤ l → l < m → 0 < (l : ℝ) * φ / 2 ∧ (l : ℝ) * φ / 2 < Real.pi := by
    intro l hl1 hlm
    have h := hbound l hlm
    have hl : (0 : ℝ) < (l : ℝ) := Nat.cast_pos.mpr hl1
    have hpos := mul_pos hl hφ0
    exact ⟨by linarith, by linarith⟩
  obtain ⟨I, rfl⟩ := Nat.exists_eq_add_of_le hai
  obtain ⟨J, rfl⟩ := Nat.exists_eq_add_of_le (show a ≤ j by omega)
  obtain ⟨I', rfl⟩ := Nat.exists_eq_add_of_le hai'
  obtain ⟨J', rfl⟩ := Nat.exists_eq_add_of_le (show a ≤ j' by omega)
  have hd2 : (v (a + J) 0 - v (a + I) 0) ^ 2 + (v (a + J) 1 - v (a + I) 1) ^ 2
      = (v (a + J') 0 - v (a + I') 0) ^ 2 + (v (a + J') 1 - v (a + I') 1) ^ 2 := by
    have h' := congrArg (fun r => r ^ 2) hd
    simp only [ec_dist_sq] at h'
    linear_combination h'
  have hcl := arc_real_close_ne (fun i => v (a + i) 0) (fun i => v (a + i) 1) hρ hφ0 hform hlt
    (show I < J by omega) (show J < m by omega) (show I' < J' by omega)
    (show J' < m by omega) (by omega) hd2
  rw [Nat.add_sub_add_left, Nat.add_sub_add_left]
  have hK : ((J - I + (J' - I') : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hφ : φ = 2 * Real.pi / ((J - I + (J' - I') : ℕ) : ℝ) := by
    rw [eq_div_iff hK, Nat.cast_add]
    linear_combination hcl
  refine ⟨c, ρ, θ, hρ, ?_⟩
  intro l hl
  have e : θ + 2 * Real.pi * (l : ℝ) / ((J - I + (J' - I') : ℕ) : ℝ) = θ + (l : ℝ) * φ := by
    rw [hφ]
    ring
  rw [e]
  exact hform l hl

/-! ### B.3 The arc circle lemma -/

/-- Every point of a sequence of period `n` occurs in the window that starts at `a`. -/
theorem arc_window_surj {n : ℕ} {v : ℕ → Pt} (hv : CcwPolygon n v) (hn : 0 < n) (a i : ℕ) :
    ∃ j, j < n ∧ v (a + j) = v i := by
  refine ⟨(i + a * (n - 1)) % n, Nat.mod_lt _ hn, ?_⟩
  rw [← hv.add_mod a (i + a * (n - 1))]
  have e : a + (i + a * (n - 1)) = i + a * n := by
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    ring
  rw [e]
  exact hv.per_mul i a

/-- **The arc circle lemma, labelled form.** `v` lists the vertices of a strictly convex polygon
counterclockwise with period `n`, `n` even. If in the window `v a, ..., v (a + n - 1)` all sides
have one length and all chords of span 2 have one length, and two chords of the window whose
spans add up to `n + 1` are equally long, then `v (a + i)`, `i < n`, is the vertex number `i` of a
regular polygon with `n + 1` vertices. -/
theorem arc_circle {n : ℕ} {v : ℕ → Pt} (heven : Even n) (h4 : 4 ≤ n) (hv : CcwPolygon n v)
    (a : ℕ) (s t : ℝ)
    (h1 : ∀ i, a ≤ i → i + 1 < a + n → dist (v i) (v (i + 1)) = s)
    (h2 : ∀ i, a ≤ i → i + 2 < a + n → dist (v i) (v (i + 2)) = t)
    (hclose : ∃ i j i' j', a ≤ i ∧ i < j ∧ j < a + n ∧ a ≤ i' ∧ i' < j' ∧ j' < a + n ∧
      (j - i) + (j' - i') = n + 1 ∧ dist (v i) (v j) = dist (v i') (v j')) :
    ∃ c : Pt, ∃ ρ θ : ℝ, 0 < ρ ∧ ∀ i : ℕ, i < n →
      v (a + i) 0 = c 0 + ρ * Real.cos (θ + 2 * Real.pi * i / (n + 1 : ℕ)) ∧
      v (a + i) 1 = c 1 + ρ * Real.sin (θ + 2 * Real.pi * i / (n + 1 : ℕ)) := by
  obtain ⟨i, j, i', j', hai, hij, hj, hai', hij', hj', hsum, hd⟩ := hclose
  have hne : j - i ≠ j' - i' := by
    obtain ⟨r, hr⟩ := heven
    omega
  obtain ⟨c, ρ, θ, hρ, h⟩ := arc_window_regular hv (by omega : 3 ≤ n) (le_refl n) a s t h1 h2
    hai hij hj hai' hij' hj' hne hd
  rw [hsum] at h
  exact ⟨c, ρ, θ, hρ, h⟩

/-- **The arc circle lemma** (the statement proposed in `lean/E-59/STATUS.md`, section 4).
`v a, ..., v (a + C.card - 1)` is one window of a counterclockwise enumeration of `C`, with
`C.card` even. Inside the window all sides have one length and all chords of span 2 have one
length, and two chords of the window whose spans add up to `C.card + 1` are equally long.
Then `C` is a regular polygon with `C.card + 1` vertices without one vertex. -/
theorem arc_isRegular {C : Finset Pt} {v : ℕ → Pt} (heven : Even C.card) (h4 : 4 ≤ C.card)
    (hv : IsCcwEnum C v) (a : ℕ) (s t : ℝ)
    (h1 : ∀ i, a ≤ i → i + 1 < a + C.card → dist (v i) (v (i + 1)) = s)
    (h2 : ∀ i, a ≤ i → i + 2 < a + C.card → dist (v i) (v (i + 2)) = t)
    (hclose : ∃ i j i' j', a ≤ i ∧ i < j ∧ j < a + C.card ∧ a ≤ i' ∧ i' < j' ∧ j' < a + C.card ∧
      (j - i) + (j' - i') = C.card + 1 ∧ dist (v i) (v j) = dist (v i') (v j')) :
    IsRegularArc (C.card + 1) C.card C := by
  obtain ⟨c, ρ, θ, hρ, h⟩ := arc_circle heven h4 hv.poly a s t h1 h2 hclose
  refine ⟨c, ρ, θ, hρ, fun p => ⟨fun hp => ?_, fun hp => ?_⟩⟩
  · obtain ⟨i, _, rfl⟩ := hv.surj p hp
    obtain ⟨j, hj, hji⟩ := arc_window_surj hv.poly (by omega) a i
    rw [← hji]
    exact ⟨j, hj, (h j hj).1, (h j hj).2⟩
  · obtain ⟨j, hj, h0, h1'⟩ := hp
    have e : p = v (a + j) := pt_ext (by rw [h0, (h j hj).1]) (by rw [h1', (h j hj).2])
    rw [e]
    exact hv.mem (a + j)

/-! ### B.4 Corollaries -/

/-! ### B.5 More on a window: which chord is longer, and the centre

Two facts about a window as in `arc_window`, both from the review
`library/05-convex-position/review-equality-cases.md`, section 4 (A1 part 3 and A2).

* Which chord is longer (`arc_polar_chord_cmp`, `arc_window_chord_lt`,
  `arc_window_chord_cmp_of_eq`). For two chords of the window with spans `k < k'`, the chord of
  span `k` is the shorter one exactly when `(k + k') φ < 2 π`, and the two chords are equally
  long exactly when `(k + k') φ = 2 π`.
* The centre (`arc_circumcentre_unique`, `arc_centre_unique`, `arc_polar_centre`,
  `arc_window_equidistant`). A point at the same distance from three points of the window is the
  centre of its circle.

The lemmas with `polar` in their names take the conclusion of `arc_window` as hypotheses, so
that one centre `c`, one radius `ρ` and one step angle `φ` serve in all of them. -/

/-- A point given in polar form around `c`, with radius `ρ ≥ 0`, is at the distance `ρ` from
`c`. -/
theorem arc_polar_dist_centre {p c : Pt} {ρ α : ℝ} (hρ : 0 ≤ ρ)
    (hp0 : p 0 = c 0 + ρ * Real.cos α) (hp1 : p 1 = c 1 + ρ * Real.sin α) :
    dist c p = ρ := by
  have hsq : dist c p ^ 2 = ρ ^ 2 := by
    rw [ec_dist_sq, hp0, hp1]
    linear_combination ρ ^ 2 * Real.sin_sq_add_cos_sq α
  have habs := (sq_eq_sq_iff_abs_eq_abs _ _).mp hsq
  rw [abs_of_nonneg dist_nonneg, abs_of_nonneg hρ] at habs
  exact habs

/-- Equal distances from one point `y`, written in coordinates. -/
theorem arc_sq_of_dist_eq {y z w : Pt} (h : dist y z = dist y w) :
    (y 0 - z 0) ^ 2 + (y 1 - z 1) ^ 2 = (y 0 - w 0) ^ 2 + (y 1 - w 1) ^ 2 := by
  rw [← ec_dist_sq, ← ec_dist_sq, h]

/-- **The centre is unique (A2).** If `p, q, u` are not on one line, there is at most one point
at the same distance from all three: two such points `x` and `c` are equal. -/
theorem arc_circumcentre_unique {p q u c x : Pt} (hne : cross2 (q - p) (u - p) ≠ 0)
    (hc1 : dist c p = dist c q) (hc2 : dist c p = dist c u)
    (hx1 : dist x p = dist x q) (hx2 : dist x p = dist x u) : x = c := by
  have e1 := arc_sq_of_dist_eq hc1
  have e2 := arc_sq_of_dist_eq hc2
  have e3 := arc_sq_of_dist_eq hx1
  have e4 := arc_sq_of_dist_eq hx2
  have hdet : (q 0 - p 0) * (u 1 - p 1) - (q 1 - p 1) * (u 0 - p 0) ≠ 0 := by
    have h := hne
    simp only [cross2, PiLp.sub_apply] at h
    exact h
  -- `x - c` is orthogonal to `q - p` and to `u - p`
  have o1 : (x 0 - c 0) * (q 0 - p 0) + (x 1 - c 1) * (q 1 - p 1) = 0 := by
    linear_combination (1 / 2 : ℝ) * e3 - (1 / 2 : ℝ) * e1
  have o2 : (x 0 - c 0) * (u 0 - p 0) + (x 1 - c 1) * (u 1 - p 1) = 0 := by
    linear_combination (1 / 2 : ℝ) * e4 - (1 / 2 : ℝ) * e2
  have z0 : (x 0 - c 0) * ((q 0 - p 0) * (u 1 - p 1) - (q 1 - p 1) * (u 0 - p 0)) = 0 := by
    linear_combination (u 1 - p 1) * o1 - (q 1 - p 1) * o2
  have z1 : (x 1 - c 1) * ((q 0 - p 0) * (u 1 - p 1) - (q 1 - p 1) * (u 0 - p 0)) = 0 := by
    linear_combination (q 0 - p 0) * o2 - (u 0 - p 0) * o1
  have h0 : x 0 - c 0 = 0 := (mul_eq_zero.mp z0).resolve_right hdet
  have h1 : x 1 - c 1 = 0 := (mul_eq_zero.mp z1).resolve_right hdet
  exact pt_ext (by linarith) (by linarith)

/-- The centre is unique, for three vertices of a strictly convex polygon: if `x` and `c` are
each at the same distance from `v p`, `v q`, `v u`, where `p < q < u < p + n`, then `x = c`. -/
theorem arc_centre_unique {n : ℕ} {v : ℕ → Pt} (hv : CcwPolygon n v) {p q u : ℕ} (hpq : p < q)
    (hqu : q < u) (hup : u < p + n) {c x : Pt}
    (hc1 : dist c (v p) = dist c (v q)) (hc2 : dist c (v p) = dist c (v u))
    (hx1 : dist x (v p) = dist x (v q)) (hx2 : dist x (v p) = dist x (v u)) : x = c :=
  arc_circumcentre_unique (hv.ccw p q u hpq hqu hup).ne' hc1 hc2 hx1 hx2

/-- **A point at the same distance from three points of the window is the centre (A2).** Let
the points `v (a + i)`, `i < m`, of a strictly convex polygon be given in polar form around `c`
with radius `ρ > 0`, as in the conclusion of `arc_window`. A point `x` at the same distance
from three different points `v p`, `v q`, `v u` of the window is `c`. -/
theorem arc_polar_centre {n : ℕ} {v : ℕ → Pt} (hv : CcwPolygon n v) {m a : ℕ} (hmn : m ≤ n)
    {c : Pt} {ρ θ φ : ℝ} (hρ : 0 < ρ)
    (hform : ∀ i : ℕ, i < m →
      v (a + i) 0 = c 0 + ρ * Real.cos (θ + i * φ) ∧
      v (a + i) 1 = c 1 + ρ * Real.sin (θ + i * φ))
    {p q u : ℕ} (hap : a ≤ p) (hpq : p < q) (hqu : q < u) (hu : u < a + m) {x : Pt}
    (hx1 : dist x (v p) = dist x (v q)) (hx2 : dist x (v p) = dist x (v u)) : x = c := by
  have hcen : ∀ i, a ≤ i → i < a + m → dist c (v i) = ρ := by
    intro i hai hi
    obtain ⟨I, rfl⟩ := Nat.exists_eq_add_of_le hai
    exact arc_polar_dist_centre hρ.le (hform I (by omega)).1 (hform I (by omega)).2
  have hcp := hcen p hap (by omega)
  have hcq := hcen q (by omega) (by omega)
  have hcu := hcen u (by omega) hu
  exact arc_centre_unique hv hpq hqu (by omega) (hcp.trans hcq.symm) (hcp.trans hcu.symm)
    hx1 hx2

/-- **A2 for a window, stated without the centre.** Under the hypotheses of `arc_window`, a
point `x` at the same distance from three different points `v p`, `v q`, `v u` of the window is
at that distance from every point of the window. -/
theorem arc_window_equidistant {n : ℕ} {v : ℕ → Pt} (hv : CcwPolygon n v) {m : ℕ} (hm : 3 ≤ m)
    (hmn : m ≤ n) (a : ℕ) (s t : ℝ)
    (h1 : ∀ i, a ≤ i → i + 1 < a + m → dist (v i) (v (i + 1)) = s)
    (h2 : ∀ i, a ≤ i → i + 2 < a + m → dist (v i) (v (i + 2)) = t)
    {p q u : ℕ} (hap : a ≤ p) (hpq : p < q) (hqu : q < u) (hu : u < a + m) {x : Pt}
    (hx1 : dist x (v p) = dist x (v q)) (hx2 : dist x (v p) = dist x (v u)) :
    ∀ i, a ≤ i → i < a + m → dist x (v i) = dist x (v p) := by
  obtain ⟨c, ρ, θ, φ, hρ, hφ0, hbound, hform⟩ := arc_window hv hm hmn a s t h1 h2
  have hxc : x = c := arc_polar_centre hv hmn hρ hform hap hpq hqu hu hx1 hx2
  have hcen : ∀ i, a ≤ i → i < a + m → dist c (v i) = ρ := by
    intro i hai hi
    obtain ⟨I, rfl⟩ := Nat.exists_eq_add_of_le hai
    exact arc_polar_dist_centre hρ.le (hform I (by omega)).1 (hform I (by omega)).2
  intro i hai hi
  rw [hxc, hcen i hai hi, hcen p hap (by omega)]

end E51

/-!
# PART 5 (experiment E-101): statement M, and the second half of the even case reduced to it

`E71.DoubleDiameterRegular` (PART 2, section 4) is the second half of the even case: `2 N ≥ 8`
points in strictly convex position with exactly `N` distances, and a point at the largest
distance from two different points, are a regular polygon with `2 N + 1` vertices without one
vertex. `E59.EvenII` of `lean/E-59/H3FromRigidity.lean` is the same statement with the
definitions `E51.Pt` and `E51.IsRegularArc` written out.

This part proves it from statement `M` below, with Proposition E (2) and (3) (PART 3) and the
arc circle lemma `E51.arc_isRegular` (PART 4, by E-88).

`M` is not proved in this part, where it is a definition. PART 9 proves it (`E133.statement_M`).

Contents: `M`, `M_iff_ccwPolygon` (the same statement with `E51.CcwPolygon`),
`M_of_three_parts` (the three statements into which `lean/E-87/STATUS.md` divides `M` give
`M`), `evenII_bridge`, `evenII_of_M` (the reduction), `doubleDiameterRegular_of_M`,
`rEven_of_M`.
-/

namespace E101

open E51 E71

open scoped Classical

/-- **Statement M** (the middle statement of `writeup/E-71-even-case-gap.md`, section 3.2).
A definition, not a theorem; the theorem is `E133.statement_M` (PART 9). It is written with
Mathlib only, with no definition of this file.

`v` lists the `2 N ≥ 8` vertices of a strictly convex polygon counterclockwise, with period
`2 N` (the two conditions on `v` are those of `E51.CcwPolygon (2 * N) v`, written out). All its
distances lie in a set `S` of at most `N` numbers, and the chord `v 0 v (N + 1)` is a longest
chord. Then there is an index `g` with `N + 2 ≤ g ≤ 2 N` such that in the run
`v g, v (g + 1), ..., v (g + 2 N - 1)` of all `2 N` vertices the `2 N - 1` sides are equally long
and the `2 N - 2` chords of span 2 are equally long. Nothing is said about the side from
`v (g - 1)` to `v g`.

For `N = 3` the statement is false (Fishburn's hexagon). No listing of a regular polygon with
`2 N` vertices satisfies the last hypothesis, so for those the statement says nothing. -/
def M : Prop :=
  ∀ (N : ℕ) (v : ℕ → EuclideanSpace ℝ (Fin 2)), 4 ≤ N →
    (∀ i, v (i + 2 * N) = v i) →
    (∀ i j k, i < j → j < k → k < i + 2 * N →
      0 < (v j - v i) 0 * (v k - v i) 1 - (v j - v i) 1 * (v k - v i) 0) →
    ∀ S : Finset ℝ, (∀ i j, i < j → j < i + 2 * N → dist (v i) (v j) ∈ S) → S.card ≤ N →
    (∀ i j, dist (v i) (v j) ≤ dist (v 0) (v (N + 1))) →
    ∃ g : ℕ, ∃ s t : ℝ, N + 2 ≤ g ∧ g ≤ 2 * N ∧
      (∀ i, g ≤ i → i + 1 < g + 2 * N → dist (v i) (v (i + 1)) = s) ∧
      (∀ i, g ≤ i → i + 2 < g + 2 * N → dist (v i) (v (i + 2)) = t)

/-- Statement `M` from three parts. `lean/E-87/STATUS.md` (version 1, section 3) divides the
written proof of `M` into three statements: `no_triple` (Fishburn's Lemma 7: the chords
`v 2 v (N + 1)` and `v 0 v (N - 1)` are not longest chords), `cap_run` (his Lemma 6: then the
`N + 1` sides and the `N` chords of span 2 of the cap `v 0, ..., v (N + 1)` are equally long)
and `far_vertices` (his Lemma 8: then the conclusion of `M` holds). They are the three
hypotheses of this theorem, with the texts of that file. The theorem says that the three
together are `M`. None of the three is proved in this part or in that file. In this file
`no_triple` is proved in PART 6 with PART 7, `cap_run` in PART 9 with PART 7 and `far_vertices`
in PART 8. -/
theorem M_of_three_parts
    (no_triple : ∀ (N : ℕ) (v : ℕ → Pt), CcwPolygon (2 * N) v → 4 ≤ N → ∀ S : Finset ℝ,
      (∀ i j, i < j → j < i + 2 * N → dist (v i) (v j) ∈ S) → S.card ≤ N →
      (∀ i j, dist (v i) (v j) ≤ dist (v 0) (v (N + 1))) →
      dist (v 2) (v (N + 1)) < dist (v 0) (v (N + 1)) ∧
      dist (v 0) (v (N - 1)) < dist (v 0) (v (N + 1)))
    (cap_run : ∀ (N : ℕ) (v : ℕ → Pt), CcwPolygon (2 * N) v → 4 ≤ N → ∀ S : Finset ℝ,
      (∀ i j, i < j → j < i + 2 * N → dist (v i) (v j) ∈ S) → S.card ≤ N →
      (∀ i j, dist (v i) (v j) ≤ dist (v 0) (v (N + 1))) →
      dist (v 2) (v (N + 1)) < dist (v 0) (v (N + 1)) →
      dist (v 0) (v (N - 1)) < dist (v 0) (v (N + 1)) →
      (∀ i, i ≤ N → dist (v i) (v (i + 1)) = dist (v 0) (v 1)) ∧
      (∀ i, i + 1 ≤ N → dist (v i) (v (i + 2)) = dist (v 0) (v 2)))
    (far_vertices : ∀ (N : ℕ) (v : ℕ → Pt), CcwPolygon (2 * N) v → 4 ≤ N → ∀ S : Finset ℝ,
      (∀ i j, i < j → j < i + 2 * N → dist (v i) (v j) ∈ S) → S.card ≤ N →
      (∀ i j, dist (v i) (v j) ≤ dist (v 0) (v (N + 1))) →
      (∀ i, i ≤ N → dist (v i) (v (i + 1)) = dist (v 0) (v 1)) →
      (∀ i, i + 1 ≤ N → dist (v i) (v (i + 2)) = dist (v 0) (v 2)) →
      ∃ g : ℕ, ∃ s t : ℝ, N + 2 ≤ g ∧ g ≤ 2 * N ∧
        (∀ i, g ≤ i → i + 1 < g + 2 * N → dist (v i) (v (i + 1)) = s) ∧
        (∀ i, g ≤ i → i + 2 < g + 2 * N → dist (v i) (v (i + 2)) = t)) : M := by
  intro N v hN hper hccw S hS hcard hmax
  have hv : CcwPolygon (2 * N) v := ⟨hper, hccw⟩
  obtain ⟨h2, h0⟩ := no_triple N v hv hN S hS hcard hmax
  obtain ⟨hs, ht⟩ := cap_run N v hv hN S hS hcard hmax h2 h0
  exact far_vertices N v hv hN S hS hcard hmax hs ht

/-- **The bridge** between the second half of the even case and statement `M`, written with
Mathlib only. A set `C` that satisfies the hypotheses of `E59.EvenII` has a listing `v` that
satisfies the hypotheses of `M` (with `2 N = C.card`), and for this listing the conclusion of `M`
gives the conclusion of `E59.EvenII` for `C`.

Proof. `v` is a counterclockwise enumeration of `C` with `v 0`, `v (N + 1)` at the largest
distance (`exists_ccw_enum`, PART 1, and Proposition E (3)). The run of `M` starts at
`g ≤ 2 N` and ends at `g + 2 N - 1 ≥ 3 N + 1`, so it contains the chords `v (2 N) v (3 N)` and
`v (2 N) v (3 N + 1)`. They are equally long by Proposition E (2), and their spans add up to
`2 N + 1`. The arc circle lemma `E51.arc_isRegular` (PART 4) does the rest. -/
theorem evenII_bridge :
    ∀ C : Finset (EuclideanSpace ℝ (Fin 2)),
      (∀ c ∈ C, c ∉ convexHull ℝ (↑(C.erase c) : Set (EuclideanSpace ℝ (Fin 2)))) →
      Even C.card → 8 ≤ C.card →
      (C.offDiag.image (fun p => dist p.1 p.2)).card = C.card / 2 →
      (∃ a ∈ C, ∃ b ∈ C, ∃ b' ∈ C, b ≠ b' ∧
        (∀ x ∈ C, ∀ y ∈ C, dist x y ≤ dist a b) ∧
        (∀ x ∈ C, ∀ y ∈ C, dist x y ≤ dist a b')) →
      ∃ (N : ℕ) (v : ℕ → EuclideanSpace ℝ (Fin 2)), 4 ≤ N ∧
        (∀ i, v (i + 2 * N) = v i) ∧
        (∀ i j k, i < j → j < k → k < i + 2 * N →
          0 < (v j - v i) 0 * (v k - v i) 1 - (v j - v i) 1 * (v k - v i) 0) ∧
        (∃ S : Finset ℝ, (∀ i j, i < j → j < i + 2 * N → dist (v i) (v j) ∈ S) ∧ S.card ≤ N) ∧
        (∀ i j, dist (v i) (v j) ≤ dist (v 0) (v (N + 1))) ∧
        ((∃ g : ℕ, ∃ s t : ℝ, N + 2 ≤ g ∧ g ≤ 2 * N ∧
            (∀ i, g ≤ i → i + 1 < g + 2 * N → dist (v i) (v (i + 1)) = s) ∧
            (∀ i, g ≤ i → i + 2 < g + 2 * N → dist (v i) (v (i + 2)) = t)) →
          ∃ c : EuclideanSpace ℝ (Fin 2), ∃ ρ θ : ℝ, 0 < ρ ∧
            ∀ p : EuclideanSpace ℝ (Fin 2), p ∈ C ↔ ∃ j, j < C.card ∧
              p 0 = c 0 + ρ * Real.cos (θ + 2 * Real.pi * j / (C.card + 1 : ℕ)) ∧
              p 1 = c 1 + ρ * Real.sin (θ + 2 * Real.pi * j / (C.card + 1 : ℕ))) := by
  intro C hconv heven h8 hD hdd
  obtain ⟨N, hN⟩ := heven
  have hcard2 : C.card = 2 * N := by omega
  have hcard : (C.offDiag.image (fun p => dist p.1 p.2)).card ≤ N := by
    rw [hD, hcard2]
    omega
  obtain ⟨u, hu⟩ := exists_ccw_enum C hconv (by omega)
  obtain ⟨w, hw, hmax⟩ := exists_enum_long_diameter hcard2 (by omega) hcard hu hdd
  have hpoly : CcwPolygon (2 * N) w := by
    rw [← hcard2]
    exact hw.poly
  have hS : ∀ i j, i < j → j < i + 2 * N →
      dist (w i) (w j) ∈ C.offDiag.image (fun p => dist p.1 p.2) := by
    intro i j hij hj
    rw [Finset.mem_image]
    refine ⟨(w i, w j), ?_, rfl⟩
    rw [Finset.mem_offDiag]
    exact ⟨hw.mem i, hw.mem j, hpoly.ne (by omega) hij hj⟩
  have hmaxw : ∀ i j, dist (w i) (w j) ≤ dist (w 0) (w (N + 1)) :=
    fun i j => hmax (w i) (hw.mem i) (w j) (hw.mem j)
  refine ⟨N, w, by omega, hpoly.per, hpoly.ccw, ⟨_, hS, hcard⟩, hmaxw, ?_⟩
  rintro ⟨g, s, t, hg1, hg2, h1, h2⟩
  have hpair := diameter_pair hpoly (by omega) _ hS hcard (a := 0)
    (fun i j _ _ => by
      simp only [Nat.zero_add]
      exact hmaxw i j)
  simp only [Nat.zero_add] at hpair
  refine arc_isRegular ⟨N, hN⟩ (by omega) hw g s t ?_ ?_ ?_
  · intro i hi hi'
    exact h1 i hi (by omega)
  · intro i hi hi'
    exact h2 i hi (by omega)
  · refine ⟨0 + 2 * N, N + 2 * N, 0 + 2 * N, N + 1 + 2 * N, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, ?_⟩
    rw [hpoly.per 0, hpoly.per N, hpoly.per (N + 1)]
    exact hpair.1

/-- **The reduction.** Statement `M` gives the second half of the even case. The conclusion is the
text of `E59.EvenII` (`lean/E-59/H3FromRigidity.lean`), written out. The proof uses `M` and
`evenII_bridge` only, and no definition of this file. -/
theorem evenII_of_M (hM : M) :
    ∀ C : Finset (EuclideanSpace ℝ (Fin 2)),
      (∀ c ∈ C, c ∉ convexHull ℝ (↑(C.erase c) : Set (EuclideanSpace ℝ (Fin 2)))) →
      Even C.card → 8 ≤ C.card →
      (C.offDiag.image (fun p => dist p.1 p.2)).card = C.card / 2 →
      (∃ a ∈ C, ∃ b ∈ C, ∃ b' ∈ C, b ≠ b' ∧
        (∀ x ∈ C, ∀ y ∈ C, dist x y ≤ dist a b) ∧
        (∀ x ∈ C, ∀ y ∈ C, dist x y ≤ dist a b')) →
      ∃ c : EuclideanSpace ℝ (Fin 2), ∃ ρ θ : ℝ, 0 < ρ ∧
        ∀ p : EuclideanSpace ℝ (Fin 2), p ∈ C ↔ ∃ j, j < C.card ∧
          p 0 = c 0 + ρ * Real.cos (θ + 2 * Real.pi * j / (C.card + 1 : ℕ)) ∧
          p 1 = c 1 + ρ * Real.sin (θ + 2 * Real.pi * j / (C.card + 1 : ℕ)) := by
  intro C hconv heven h8 hD hdd
  obtain ⟨N, v, hN, hper, hccw, ⟨S, hS, hcard⟩, hmax, himp⟩ :=
    evenII_bridge C hconv heven h8 hD hdd
  exact himp (hM N v hN hper hccw S hS hcard hmax)

/-- The reduction in the vocabulary of PART 2. `E71.DoubleDiameterRegular` is the conclusion of
`evenII_of_M` with `E51.Pt` and `E51.IsRegularArc` in place of their definitions, so the proof
is `evenII_of_M` itself. -/
theorem doubleDiameterRegular_of_M (hM : M) : DoubleDiameterRegular :=
  evenII_of_M hM

/-- (R-even) with coordinates follows from statement `M`: with Theorem E1 (PART 2) statement `M`
is all that is missing for the classification of the strictly convex polygons with `2 N ≥ 8`
vertices and exactly `N` distances. PART 9 proves `M`. -/
theorem rEven_of_M (hM : M) : REven :=
  rEven_of_doubleDiameterRegular (doubleDiameterRegular_of_M hM)

end E101

/-!
# PART 6 (experiment E-101): Fishburn's Lemma 7 from three statements of plane geometry

Written proof that is followed: `writeup/E-45-fishburn-even-case.md`, version 4, sections 5
and 7 (Lemma 5.3, Lemma 7.1, Lemma 7 with its Cases I and II). The geometric lemmas of its
section 6 are proved in PART 7, not here. They enter as the three hypotheses `RunLemma`,
`ExtendFront`, `ExtendBack` (section 1 below), which are definitions written with Mathlib only.
-/

namespace E101

open E51 E71

open scoped Classical

/-! ## 1. Three statements of plane geometry (definitions; proved in PART 7) -/

/-- **The run lemma** (Proposition R of `writeup/E-45-fishburn-even-case.md`, section 6).
A definition, written with Mathlib only; the theorem is `E51.geo_RunLemma` (PART 7).

`w 0, ..., w L` (`L ≥ 3`) are points in strictly convex position, listed counterclockwise.
`e 1 < e 2 < ... < e (L - 1)` are numbers. The four hypotheses after that are (R1), (R2), the two
halves of (R3), and the two halves of (R4) for the distances of the window. Conclusion: every
chord of the window other than `w 0 w L` has the length `e (span)`. -/
def RunLemma : Prop :=
  ∀ (L : ℕ) (w : ℕ → EuclideanSpace ℝ (Fin 2)) (e : ℕ → ℝ), 3 ≤ L →
    (∀ i j k, i < j → j < k → k ≤ L →
      0 < (w j - w i) 0 * (w k - w i) 1 - (w j - w i) 1 * (w k - w i) 0) →
    (∀ j, 1 ≤ j → j + 2 ≤ L → e j < e (j + 1)) →
    (∀ x y, x < y → y ≤ L → ¬(x = 0 ∧ y = L) → L ≤ x + y + 2 → x + y ≤ L + 2 →
      dist (w x) (w y) = e (y - x)) →
    (∀ x y, x < y → y ≤ L → ¬(x = 0 ∧ y = L) → e (y - x) ≤ dist (w x) (w y)) →
    (∀ x z y, x < z → z < y → x + y + 1 = L → dist (w x) (w z) < dist (w x) (w y)) →
    (∀ x z y, x < z → z < y → y ≤ L → x + y = L + 1 → dist (w z) (w y) < dist (w x) (w y)) →
    (∀ x y, x < y → y ≤ L → e 1 ≤ dist (w x) (w y)) →
    (∀ x y j, x < y → y ≤ L → 1 ≤ j → j + 2 ≤ L → e j < dist (w x) (w y) →
      e (j + 1) ≤ dist (w x) (w y)) →
    ∀ x y, x < y → y ≤ L → ¬(x = 0 ∧ y = L) → dist (w x) (w y) = e (y - x)

/-- **The extension lemma, at the front** (Lemma X (a) of the same section, without the
rotation). A definition, written with Mathlib only; the theorem is `E51.geo_ExtendFront` (PART 7).

`w 0, ..., w (m + 1)` are points in strictly convex position, listed counterclockwise. In the
run `w 1, ..., w (m + 1)` the sides are equally long and the chords of span 2 are equally long.
If for one `i` the point `w 0` is as far from `w (i + 1)` and `w (i + 2)` as `w 1` is from
`w (i + 2)` and `w (i + 3)`, then it is so for every `i`: `w 0` is the point that the rotation
of the run puts before `w 1`. -/
def ExtendFront : Prop :=
  ∀ (m i : ℕ) (w : ℕ → EuclideanSpace ℝ (Fin 2)) (s t : ℝ), i + 2 ≤ m →
    (∀ a b c, a < b → b < c → c ≤ m + 1 →
      0 < (w b - w a) 0 * (w c - w a) 1 - (w b - w a) 1 * (w c - w a) 0) →
    (∀ j, 1 ≤ j → j ≤ m → dist (w j) (w (j + 1)) = s) →
    (∀ j, 1 ≤ j → j + 1 ≤ m → dist (w j) (w (j + 2)) = t) →
    dist (w 0) (w (i + 1)) = dist (w 1) (w (i + 2)) →
    dist (w 0) (w (i + 2)) = dist (w 1) (w (i + 3)) →
    ∀ j, j + 1 ≤ m → dist (w 0) (w (j + 1)) = dist (w 1) (w (j + 2))

/-- **The extension lemma, at the back** (Lemma X (a') of the same section, without the
rotation). A definition, written with Mathlib only; the theorem is `E51.geo_ExtendBack` (PART 7).

`w 0, ..., w (m + 1)` are points in strictly convex position, listed counterclockwise. In the
run `w 0, ..., w m` the sides are equally long and the chords of span 2 are equally long. If for
one `i` the point `w (m + 1)` is as far from `w (i + 1)` and `w (i + 2)` as `w m` is from `w i`
and `w (i + 1)`, then it is so for every `i`: `w (m + 1)` is the point that the rotation of the
run puts after `w m`. -/
def ExtendBack : Prop :=
  ∀ (m i : ℕ) (w : ℕ → EuclideanSpace ℝ (Fin 2)) (s t : ℝ), i + 2 ≤ m →
    (∀ a b c, a < b → b < c → c ≤ m + 1 →
      0 < (w b - w a) 0 * (w c - w a) 1 - (w b - w a) 1 * (w c - w a) 0) →
    (∀ j, j + 1 ≤ m → dist (w j) (w (j + 1)) = s) →
    (∀ j, j + 2 ≤ m → dist (w j) (w (j + 2)) = t) →
    dist (w (i + 1)) (w (m + 1)) = dist (w i) (w m) →
    dist (w (i + 2)) (w (m + 1)) = dist (w (i + 1)) (w m) →
    ∀ j, j + 1 ≤ m → dist (w (j + 1)) (w (m + 1)) = dist (w j) (w m)

/-! ## 2. Ranks and a scale -/

theorem rk_mono {S : Finset ℝ} {x y : ℝ} (h : x ≤ y) : rk S x ≤ rk S y := by
  unfold rk
  apply Finset.card_le_card
  intro s hs
  rw [Finset.mem_filter] at hs ⊢
  exact ⟨hs.1, lt_of_lt_of_le hs.2 h⟩

theorem lt_of_rk_lt {S : Finset ℝ} {x y : ℝ} (h : rk S x < rk S y) : x < y := by
  by_contra hcon
  exact absurd (rk_mono (S := S) (not_lt.mp hcon)) (not_le.mpr h)

/-- A scale for `S`: a sequence `e` such that `e (k + 1)` is the element of `S` with exactly `k`
smaller elements in `S`, whenever there is one. -/
theorem exists_scale (S : Finset ℝ) : ∃ e : ℕ → ℝ, ∀ s ∈ S, e (rk S s + 1) = s := by
  refine ⟨fun j => if h : ∃ s ∈ S, rk S s + 1 = j then Classical.choose h else 0, ?_⟩
  intro s hs
  have h : ∃ s' ∈ S, rk S s' + 1 = rk S s + 1 := ⟨s, hs, rfl⟩
  show (if h : ∃ s' ∈ S, rk S s' + 1 = rk S s + 1 then Classical.choose h else 0) = s
  rw [dif_pos h]
  obtain ⟨h1, h2⟩ := Classical.choose_spec h
  exact eq_of_rk_eq h1 hs (by omega)

/-! ## 3. The run lemma in terms of ranks -/

/-- **The run lemma for a window of a polygon, in terms of ranks.** `v b, ..., v (b + L)` is a
window of a strictly convex polygon whose distances lie in `S`, `3 ≤ L < n`. Let every chord
`v (b + x) v (b + y)` of the window other than its end pair, with `L - 2 ≤ x + y ≤ L + 2`, have
exactly `y - x - 1` smaller distances (R1); let every chord of the window other than the end
pair have at least `y - x - 1` smaller distances (R2); and let (R3) hold. Then every chord of
the window other than its end pair has exactly `y - x - 1` smaller distances. -/
theorem run_ranks (hRun : RunLemma) {n : ℕ} {v : ℕ → Pt} (hv : CcwPolygon n v) {S : Finset ℝ}
    (hS : ∀ i j, i < j → j < i + n → dist (v i) (v j) ∈ S)
    {b L : ℕ} (hL : 3 ≤ L) (hLn : L < n)
    (h1 : ∀ x y, x < y → y ≤ L → ¬(x = 0 ∧ y = L) → L ≤ x + y + 2 → x + y ≤ L + 2 →
      rk S (dist (v (b + x)) (v (b + y))) + 1 = y - x)
    (h2 : ∀ x y, x < y → y ≤ L → ¬(x = 0 ∧ y = L) →
      y ≤ x + rk S (dist (v (b + x)) (v (b + y))) + 1)
    (h3 : ∀ x z y, x < z → z < y → x + y + 1 = L →
      dist (v (b + x)) (v (b + z)) < dist (v (b + x)) (v (b + y)))
    (h4 : ∀ x z y, x < z → z < y → y ≤ L → x + y = L + 1 →
      dist (v (b + z)) (v (b + y)) < dist (v (b + x)) (v (b + y))) :
    ∀ x y, x < y → y ≤ L → ¬(x = 0 ∧ y = L) →
      rk S (dist (v (b + x)) (v (b + y))) + 1 = y - x := by
  obtain ⟨e, he⟩ := exists_scale S
  have hSw : ∀ x y, x < y → y ≤ L → dist (v (b + x)) (v (b + y)) ∈ S :=
    fun x y hxy hy => hS _ _ (by omega) (by omega)
  -- the number `e j`, `1 ≤ j ≤ L - 1`, is in `S` and has exactly `j - 1` smaller distances
  have hrke : ∀ j, 1 ≤ j → j + 1 ≤ L → e j ∈ S ∧ rk S (e j) + 1 = j := by
    intro j hj1 hjL
    have hd := hSw ((L - j) / 2) ((L - j) / 2 + j) (by omega) (by omega)
    have hr := h1 ((L - j) / 2) ((L - j) / 2 + j) (by omega) (by omega) (by omega) (by omega)
      (by omega)
    have hr' : rk S (dist (v (b + (L - j) / 2)) (v (b + ((L - j) / 2 + j)))) + 1 = j := by
      omega
    have h := he _ hd
    rw [hr'] at h
    rw [h]
    exact ⟨hd, hr'⟩
  have hconv : ∀ x y, x < y → y ≤ L → rk S (dist (v (b + x)) (v (b + y))) + 1 = y - x →
      dist (v (b + x)) (v (b + y)) = e (y - x) := by
    intro x y hxy hy hr
    have h := he _ (hSw x y hxy hy)
    rw [hr] at h
    exact h.symm
  have key : ∀ x y, x < y → y ≤ L → ¬(x = 0 ∧ y = L) →
      dist (v (b + x)) (v (b + y)) = e (y - x) := by
    refine hRun L (fun i => v (b + i)) e hL ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro i j k hij hjk hk
      exact hv.ccw (b + i) (b + j) (b + k) (by omega) (by omega) (by omega)
    · intro j hj1 hj2
      obtain ⟨-, r1⟩ := hrke j hj1 (by omega)
      obtain ⟨-, r2⟩ := hrke (j + 1) (by omega) (by omega)
      exact lt_of_rk_lt (S := S) (by omega)
    · intro x y hxy hy hne hlo hhi
      exact hconv x y hxy hy (h1 x y hxy hy hne hlo hhi)
    · intro x y hxy hy hne
      obtain ⟨-, r1⟩ := hrke (y - x) (by omega) (by omega)
      have r2 := h2 x y hxy hy hne
      exact le_of_rk_le (hSw x y hxy hy) (by omega)
    · intro x z y hxz hzy hsum
      exact h3 x z y hxz hzy hsum
    · intro x z y hxz hzy hy hsum
      exact h4 x z y hxz hzy hy hsum
    · intro x y hxy hy
      obtain ⟨-, r1⟩ := hrke 1 le_rfl (by omega)
      exact le_of_rk_le (hSw x y hxy hy) (by omega)
    · intro x y j hxy hy hj1 hj2 hlt
      obtain ⟨m1, r1⟩ := hrke j hj1 (by omega)
      obtain ⟨-, r2⟩ := hrke (j + 1) (by omega) (by omega)
      have r3 := rk_lt_of_lt m1 hlt
      exact le_of_rk_le (hSw x y hxy hy) (by omega)
  intro x y hxy hy hne
  rw [key x y hxy hy hne]
  exact (hrke (y - x) (by omega) (by omega)).2

/-! ## 4. Lemma 7.1: two longest chords of span `N + 1` side by side -/

/-- **Lemma 7.1, the run.** Let `v a v (a + N + 1)` and `v (a + 1) v (a + N + 2)` be longest
chords. Then every chord `v x v y` of the run `v (a + 1), ..., v (a + N + 1)` has exactly
`y - x - 1` smaller distances. -/
theorem two_caps_run (hRun : RunLemma) {N : ℕ} {v : ℕ → Pt} (hv : CcwPolygon (2 * N) v)
    (hN : 3 ≤ N) (S : Finset ℝ)
    (hS : ∀ i j, i < j → j < i + 2 * N → dist (v i) (v j) ∈ S) (hcard : S.card ≤ N) {a : ℕ}
    (hmax : ∀ i j, i < j → j < i + 2 * N → dist (v i) (v j) ≤ dist (v a) (v (a + N + 1)))
    (h2 : dist (v (a + 1)) (v (a + N + 2)) = dist (v a) (v (a + N + 1))) :
    ∀ x y, a + 1 ≤ x → x < y → y ≤ a + N + 1 → rk S (dist (v x) (v y)) + 1 = y - x := by
  have hmax1 : ∀ i j, i < j → j < i + 2 * N →
      dist (v i) (v j) ≤ dist (v (a + 1)) (v (a + 1 + N + 1)) := by
    intro i j hij hj
    have e : a + 1 + N + 1 = a + N + 2 := by omega
    rw [e, h2]
    exact hmax i j hij hj
  obtain ⟨-, pat0⟩ := diameter_pair_pattern hv (by omega) S hS hcard (a := a) hmax
  obtain ⟨-, pat1⟩ := diameter_pair_pattern hv (by omega) S hS hcard (a := a + 1) hmax1
  have nest0 := diameter_pair_nested hv S hS hcard (a := a) hmax
  have nest1 := diameter_pair_nested hv S hS hcard (a := a + 1) hmax1
  have low0 := cap_chord hv hS (a := a) (b := a + N + 1) (by omega)
    (fun t h1 h2 => ⟨hmax a t h1 (by omega), hmax t (a + N + 1) h2 (by omega)⟩)
  have hrun := run_ranks hRun hv hS (b := a + 1) (L := N) hN (by omega)
    (by
      intro x y hxy hy hne hlo hhi
      rcases Nat.lt_or_ge N (x + y) with h | h
      · have h' := pat1 (a + 1 + x) (a + 1 + y) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega)
        omega
      · have h' := pat0 (a + 1 + x) (a + 1 + y) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega)
        omega)
    (by
      intro x y hxy hy hne
      have h' := low0 (a + 1 + x) (a + 1 + y) (by omega) (by omega) (by omega) (by omega)
      omega)
    (by
      intro x z y hxz hzy hsum
      have h' := nest0 (x + 1) (by omega) (by omega) (a + 1 + x) (a + 1 + z) (by omega)
        (by omega) (by omega) (by omega)
      have e1 : a + (x + 1) = a + 1 + x := by omega
      have e2 : a + N + 1 - (x + 1) = a + 1 + y := by omega
      rw [e1, e2] at h'
      exact h')
    (by
      intro x z y hxz hzy hy hsum
      have h' := nest1 x (by omega) (by omega) (a + 1 + z) (a + 1 + y) (by omega)
        (by omega) (by omega) (by omega)
      have e2 : a + 1 + N + 1 - x = a + 1 + y := by omega
      rw [e2] at h'
      exact h')
  intro x y hx hxy hy
  by_cases hend : x = a + 1 ∧ y = a + N + 1
  · obtain ⟨ex, ey⟩ := hend
    rw [ex, ey]
    exact pat0 (a + 1) (a + N + 1) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega)
  · have h' := hrun (x - (a + 1)) (y - (a + 1)) (by omega) (by omega) (by omega)
    have e1 : a + 1 + (x - (a + 1)) = x := by omega
    have e2 : a + 1 + (y - (a + 1)) = y := by omega
    rw [e1, e2] at h'
    omega

/-- **Lemma 7.1** (in the form used for Case I of Lemma 7). Let `v a v (a + N + 1)` and
`v (a + 1) v (a + N + 2)` be longest chords, `N ≥ 3`. Then `v (a + 3) v (a + N + 2)` is
shorter: the vertex `v (a + N + 2)` is not on three longest chords. -/
theorem two_caps_third (hRun : RunLemma) {N : ℕ} {v : ℕ → Pt} (hv : CcwPolygon (2 * N) v)
    (hN : 3 ≤ N) (S : Finset ℝ)
    (hS : ∀ i j, i < j → j < i + 2 * N → dist (v i) (v j) ∈ S) (hcard : S.card ≤ N) {a : ℕ}
    (hmax : ∀ i j, i < j → j < i + 2 * N → dist (v i) (v j) ≤ dist (v a) (v (a + N + 1)))
    (h2 : dist (v (a + 1)) (v (a + N + 2)) = dist (v a) (v (a + N + 1))) :
    dist (v (a + 3)) (v (a + N + 2)) < dist (v a) (v (a + N + 1)) := by
  have hrun := two_caps_run hRun hv hN S hS hcard hmax h2
  have hSm : ∀ i j, i < j → j < i + 2 * N → dist (v i) (v j) ∈ S := hS
  by_contra hcon
  have h3 : dist (v (a + 3)) (v (a + N + 2)) = dist (v a) (v (a + N + 1)) :=
    le_antisymm (hmax _ _ (by omega) (by omega)) (not_lt.mp hcon)
  have hmax1 : ∀ i j, i < j → j < i + 2 * N →
      dist (v i) (v j) ≤ dist (v (a + 1)) (v (a + 1 + N + 1)) := by
    intro i j hij hj
    have e : a + 1 + N + 1 = a + N + 2 := by omega
    rw [e, h2]
    exact hmax i j hij hj
  obtain ⟨-, hp2⟩ := diameter_pair hv (by omega) S hS hcard (a := a + 1) hmax1
  have e : a + 1 + N + 1 = a + N + 2 := by omega
  rw [e] at hp2
  -- the window `v (a + 1), ..., v (a + N + 1)`: equal sides and equal chords of span 2
  have hs : ∀ i, a + 1 ≤ i → i + 1 < a + 1 + (N + 1) →
      dist (v i) (v (i + 1)) = dist (v (a + 1)) (v (a + 1 + 1)) := by
    intro i hi hi'
    exact eq_of_rk_eq (hS _ _ (by omega) (by omega)) (hS _ _ (by omega) (by omega))
      (by
        have r1 := hrun i (i + 1) hi (by omega) (by omega)
        have r2 := hrun (a + 1) (a + 1 + 1) le_rfl (by omega) (by omega)
        omega)
  have ht : ∀ i, a + 1 ≤ i → i + 2 < a + 1 + (N + 1) →
      dist (v i) (v (i + 2)) = dist (v (a + 1)) (v (a + 1 + 2)) := by
    intro i hi hi'
    exact eq_of_rk_eq (hS _ _ (by omega) (by omega)) (hS _ _ (by omega) (by omega))
      (by
        have r1 := hrun i (i + 2) hi (by omega) (by omega)
        have r2 := hrun (a + 1) (a + 1 + 2) le_rfl (by omega) (by omega)
        omega)
  -- `v (a + N + 2)` is at the largest distance from `v (a + 1)`, `v (a + 2)`, `v (a + 3)`
  have hx1 : dist (v (a + N + 2)) (v (a + 1)) = dist (v (a + N + 2)) (v (a + 1 + 1)) := by
    rw [dist_comm (v (a + N + 2)) (v (a + 1)), dist_comm (v (a + N + 2)) (v (a + 1 + 1)), h2,
      hp2, h2]
  have hx2 : dist (v (a + N + 2)) (v (a + 1)) = dist (v (a + N + 2)) (v (a + 1 + 2)) := by
    have e3 : a + 1 + 2 = a + 3 := by omega
    rw [e3, dist_comm (v (a + N + 2)) (v (a + 1)), dist_comm (v (a + N + 2)) (v (a + 3)), h2,
      h3]
  have hall := arc_window_equidistant hv (m := N + 1) (by omega) (by omega) (a + 1) _ _ hs ht
    (p := a + 1) (q := a + 1 + 1) (u := a + 1 + 2) le_rfl (by omega) (by omega) (by omega)
    hx1 hx2
  have hside := hall (a + N + 1) (by omega) (by omega)
  rw [dist_comm (v (a + N + 2)) (v (a + 1)), h2, dist_comm] at hside
  -- so the side `v (a + N + 1) v (a + N + 2)` is a longest chord
  have hsp := diameter_span hv S hS hcard (a := a + N + 1) (b := a + N + 2) (by omega)
    (by omega) (fun i j hij hj => by
      rw [hside]
      exact hmax i j hij hj)
  omega

/-! ## 5. The cap of a longest chord of span `N + 1`, with the largest distance as a number

From here on `D` is a number with `dist (v i) (v j) ≤ D` for all chords, and a longest chord is
a chord of length `D`. -/

/-- A chord whose span is not `N - 1`, `N` or `N + 1` is shorter than `D`
(Proposition E (1)). -/
theorem short_of_span {N : ℕ} {v : ℕ → Pt} (hv : CcwPolygon (2 * N) v) (S : Finset ℝ)
    (hS : ∀ i j, i < j → j < i + 2 * N → dist (v i) (v j) ∈ S) (hcard : S.card ≤ N) {D : ℝ}
    (hmax : ∀ i j, i < j → j < i + 2 * N → dist (v i) (v j) ≤ D) {i j : ℕ} (hij : i < j)
    (hj : j < i + 2 * N) (hspan : j + 1 < i + N ∨ i + N + 1 < j) : dist (v i) (v j) < D := by
  by_contra hcon
  have e : dist (v i) (v j) = D := le_antisymm (hmax i j hij hj) (not_lt.mp hcon)
  have h := diameter_span hv S hS hcard hij hj (fun i' j' h1 h2 => by
    rw [e]
    exact hmax i' j' h1 h2)
  omega

/-- **Lemma 5.1 in terms of ranks.** Let `v c v (c + N + 1)` be a longest chord, of length `D`.
(a) `v c v (c + N)` and `v (c + 1) v (c + N + 1)` have length `D`, and `D` has exactly `N - 1`
smaller distances. (c) Every centred chord of the cap `v c, ..., v (c + N + 1)` other than its
side has exactly `y - x - 1` smaller distances. (d) Every chord of the cap other than its side
has at least `y - x - 1`. (b) For `i ≥ 1` the chord `v (c + i) v (c + N + 1 - i)` is strictly
longer than every other chord of the cap `v (c + i), ..., v (c + N + 1 - i)`. -/
theorem cap_facts {N : ℕ} {v : ℕ → Pt} (hv : CcwPolygon (2 * N) v) (hN : 2 ≤ N) (S : Finset ℝ)
    (hS : ∀ i j, i < j → j < i + 2 * N → dist (v i) (v j) ∈ S) (hcard : S.card ≤ N) {c : ℕ}
    {D : ℝ} (hmax : ∀ i j, i < j → j < i + 2 * N → dist (v i) (v j) ≤ D)
    (hD : dist (v c) (v (c + N + 1)) = D) :
    (dist (v c) (v (c + N)) = D ∧ dist (v (c + 1)) (v (c + N + 1)) = D) ∧
    rk S D + 1 = N ∧
    (∀ x y, c ≤ x → x < y → y ≤ c + N + 1 → ¬(x = c ∧ y = c + N + 1) →
      x + y ≤ c + (c + N + 1) + 1 → c + (c + N + 1) ≤ x + y + 1 →
      rk S (dist (v x) (v y)) + 1 = y - x) ∧
    (∀ x y, c ≤ x → x < y → y ≤ c + N + 1 → ¬(x = c ∧ y = c + N + 1) →
      y ≤ x + rk S (dist (v x) (v y)) + 1) ∧
    (∀ i, 1 ≤ i → 2 * i < N + 1 → ∀ x y, c + i ≤ x → x < y → y ≤ c + N + 1 - i →
      ¬(x = c + i ∧ y = c + N + 1 - i) →
      dist (v x) (v y) < dist (v (c + i)) (v (c + N + 1 - i))) := by
  have hmax' : ∀ i j, i < j → j < i + 2 * N →
      dist (v i) (v j) ≤ dist (v c) (v (c + N + 1)) := by
    intro i j hij hj
    rw [hD]
    exact hmax i j hij hj
  obtain ⟨p1, p2⟩ := diameter_pair hv hN S hS hcard (a := c) hmax'
  obtain ⟨-, pat⟩ := diameter_pair_pattern hv hN S hS hcard (a := c) hmax'
  have nest := diameter_pair_nested hv S hS hcard (a := c) hmax'
  have low := cap_chord hv hS (a := c) (b := c + N + 1) (by omega)
    (fun t h1 h2 => ⟨hmax' c t h1 (by omega), hmax' t (c + N + 1) h2 (by omega)⟩)
  rw [hD] at p1 p2
  have h := pat c (c + N) le_rfl (by omega) (by omega) (by omega) (by omega) (by omega)
  rw [p1] at h
  exact ⟨⟨p1, p2⟩, by omega, pat, low, nest⟩

/-! ## 6. Lemma 5.3: a vertex on three longest chords

The vertex is `v (a + 1)`. In the notation of the written proof `B_i = v (a + 1 + i)`, so
`B_(-1) = v a`. The hypotheses are `|B_0 B_(N+1)| = D` (`h1`) and `|B_0 B_(N-1)| = D` (`h3`). -/

/-- **Lemma 5.3 (a).** If `v (a + 1) v (a + N)` is a longest chord, then `v a v (a + N)` is a
longest chord. -/
theorem triple_pred {N : ℕ} {v : ℕ → Pt} (hv : CcwPolygon (2 * N) v) (hN : 2 ≤ N)
    (S : Finset ℝ) (hS : ∀ i j, i < j → j < i + 2 * N → dist (v i) (v j) ∈ S)
    (hcard : S.card ≤ N) {a : ℕ} {D : ℝ}
    (hmax : ∀ i j, i < j → j < i + 2 * N → dist (v i) (v j) ≤ D)
    (h3 : dist (v (a + 1)) (v (a + N)) = D) : dist (v a) (v (a + N)) = D := by
  have e1 : v (a + N + N + 1) = v (a + 1) := by
    have e : a + N + N + 1 = a + 1 + 2 * N := by omega
    rw [e, hv.per]
  have e2 : v (a + N + N) = v a := by
    have e : a + N + N = a + 2 * N := by omega
    rw [e, hv.per]
  have hD' : dist (v (a + N)) (v (a + N + N + 1)) = D := by
    rw [e1, dist_comm]
    exact h3
  obtain ⟨⟨p1, -⟩, -⟩ := cap_facts hv hN S hS hcard (c := a + N) hmax hD'
  rw [e2, dist_comm] at p1
  exact p1

/-- **Lemma 5.3 (b), (c), (d).** Let `v (a + 1)` be at the largest distance `D` from `v (a + N)`
and from `v (a + N + 2)`, `N ≥ 4`. (b) The chord `v (a + 1) v (a + N - 1)` has exactly `N - 3` or
exactly `N - 2` smaller distances. (c) It is shorter than `v a v (a + N - 1)`. (d) It is longer
than `v (a + 1) v y` for `a + 2 ≤ y ≤ a + N - 2`. -/
theorem triple_second {N : ℕ} {v : ℕ → Pt} (hv : CcwPolygon (2 * N) v) (hN : 4 ≤ N)
    (S : Finset ℝ) (hS : ∀ i j, i < j → j < i + 2 * N → dist (v i) (v j) ∈ S)
    (hcard : S.card ≤ N) {a : ℕ} {D : ℝ}
    (hmax : ∀ i j, i < j → j < i + 2 * N → dist (v i) (v j) ≤ D)
    (h1 : dist (v (a + 1)) (v (a + N + 2)) = D) (h3 : dist (v (a + 1)) (v (a + N)) = D) :
    (rk S (dist (v (a + 1)) (v (a + N - 1))) + 3 = N ∨
      rk S (dist (v (a + 1)) (v (a + N - 1))) + 2 = N) ∧
    dist (v (a + 1)) (v (a + N - 1)) < dist (v a) (v (a + N - 1)) ∧
    ∀ y, a + 2 ≤ y → y + 2 ≤ a + N →
      dist (v (a + 1)) (v y) < dist (v (a + 1)) (v (a + N - 1)) := by
  have hD : dist (v (a + 1)) (v (a + 1 + N + 1)) = D := by
    have e : a + 1 + N + 1 = a + N + 2 := by omega
    rw [e]
    exact h1
  obtain ⟨-, hrkD, -, -, -⟩ := cap_facts hv (by omega) S hS hcard (c := a + 1) hmax hD
  have hpred := triple_pred hv (by omega) S hS hcard hmax h3
  -- the cap `v (a + 1), ..., v (a + N)`: lower bounds
  have lowK := cap_chord hv hS (a := a + 1) (b := a + N) (by omega)
    (fun t h1' h2' => ⟨by
      rw [h3]
      exact hmax _ _ h1' (by omega), by
      rw [h3]
      exact hmax _ _ h2' (by omega)⟩)
  have hαS : dist (v (a + 1)) (v (a + N - 1)) ∈ S := hS _ _ (by omega) (by omega)
  have hαlt : dist (v (a + 1)) (v (a + N - 1)) < D :=
    short_of_span hv S hS hcard hmax (by omega) (by omega) (Or.inl (by omega))
  have hαr := rk_lt_of_lt hαS hαlt
  have hαl := lowK (a + 1) (a + N - 1) le_rfl (by omega) (by omega) (by omega)
  have hb : rk S (dist (v (a + 1)) (v (a + N - 1))) + 3 = N ∨
      rk S (dist (v (a + 1)) (v (a + N - 1))) + 2 = N := by omega
  -- (c): Fact Q in the quadrilateral `v a, v (a + 1), v (a + N - 1), v (a + N)`
  have hQ := hv.factQ' (i := a) (j := a + 1) (k := a + N - 1) (l := a + N) (by omega)
    (by omega) (by omega) (by omega)
  have hc : dist (v (a + 1)) (v (a + N - 1)) < dist (v a) (v (a + N - 1)) := by linarith
  refine ⟨hb, hc, ?_⟩
  intro y hy1 hy2
  -- (d): Fact Q in the quadrilateral `v a, v (a + 1), v y, v (a + N - 1)`
  have hQ' := hv.factQ' (i := a) (j := a + 1) (k := y) (l := a + N - 1) (by omega)
    (by omega) (by omega) (by omega)
  have hγS : dist (v a) (v (a + N - 1)) ∈ S := hS _ _ (by omega) (by omega)
  have hγr := rk_lt_of_lt hαS hc
  have hδS : dist (v a) (v y) ∈ S := hS _ _ (by omega) (by omega)
  have hδlt : dist (v a) (v y) < D :=
    short_of_span hv S hS hcard hmax (by omega) (by omega) (Or.inl (by omega))
  have hδr := rk_lt_of_lt hδS hδlt
  have hle : dist (v a) (v y) ≤ dist (v a) (v (a + N - 1)) := le_of_rk_le hγS (by omega)
  linarith

/-- **Lemma 5.3 (e).** Under the hypotheses of `triple_second`, let `v (a + 1) v (a + N - 1)`
have exactly `N - 3` smaller distances. Then the chord `v (a + 2) v (a + N - 1)` is strictly
longer than every other chord of the cap `v (a + 2), ..., v (a + N - 1)`, it has at most `N - 4`
smaller distances (so `cap_zigzag` and `cap_nested` apply to this cap), and the chord
`v (a + 1) v (a + N - 2)` has exactly `N - 4` smaller distances. -/
theorem triple_inner {N : ℕ} {v : ℕ → Pt} (hv : CcwPolygon (2 * N) v) (hN : 4 ≤ N)
    (S : Finset ℝ) (hS : ∀ i j, i < j → j < i + 2 * N → dist (v i) (v j) ∈ S)
    (hcard : S.card ≤ N) {a : ℕ} {D : ℝ}
    (hmax : ∀ i j, i < j → j < i + 2 * N → dist (v i) (v j) ≤ D)
    (h1 : dist (v (a + 1)) (v (a + N + 2)) = D) (h3 : dist (v (a + 1)) (v (a + N)) = D)
    (hII : rk S (dist (v (a + 1)) (v (a + N - 1))) + 3 = N) :
    (∀ x y, a + 2 ≤ x → x < y → y ≤ a + N - 1 → ¬(x = a + 2 ∧ y = a + N - 1) →
      dist (v x) (v y) < dist (v (a + 2)) (v (a + N - 1))) ∧
    rk S (dist (v (a + 2)) (v (a + N - 1))) + 1 ≤ a + N - 1 - (a + 2) ∧
    rk S (dist (v (a + 1)) (v (a + N - 2))) + 4 = N := by
  have hD : dist (v (a + 1)) (v (a + 1 + N + 1)) = D := by
    have e : a + 1 + N + 1 = a + N + 2 := by omega
    rw [e]
    exact h1
  obtain ⟨-, -, pat, low, nest⟩ := cap_facts hv (by omega) S hS hcard (c := a + 1) hmax hD
  obtain ⟨-, -, hd⟩ := triple_second hv hN S hS hcard hmax h1 h3
  have hαS : dist (v (a + 1)) (v (a + N - 1)) ∈ S := hS _ _ (by omega) (by omega)
  have hβS : dist (v (a + 2)) (v (a + N)) ∈ S := hS _ _ (by omega) (by omega)
  have hβr := pat (a + 2) (a + N) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega)
  have hαβ : dist (v (a + 1)) (v (a + N - 1)) = dist (v (a + 2)) (v (a + N)) :=
    eq_of_rk_eq hαS hβS (by omega)
  -- every chord of the cap `v (a + 1), ..., v (a + N)` other than its side is at most as long
  -- as `v (a + 1) v (a + N - 1)`
  have hle : ∀ x y, a + 1 ≤ x → x < y → y ≤ a + N → ¬(x = a + 1 ∧ y = a + N) →
      dist (v x) (v y) ≤ dist (v (a + 1)) (v (a + N - 1)) := by
    intro x y hx hxy hy hne
    rcases Nat.lt_or_ge (a + 1) x with h | h
    · have h' := nest 1 le_rfl (by omega) x y (by omega) hxy (by omega) (by omega)
      have hr := pat (a + 1 + 1) (a + 1 + N + 1 - 1) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega)
      have h'' := rk_lt_of_lt (hS x y hxy (by omega)) h'
      exact le_of_rk_le hαS (by omega)
    · obtain rfl : x = a + 1 := by omega
      rcases Nat.lt_or_ge y (a + N - 1) with h' | h'
      · exact le_of_lt (hd y (by omega) (by omega))
      · obtain rfl : y = a + N - 1 := by omega
        exact le_rfl
  -- the inequalities (ii) of Lemma 2' for this cap
  obtain ⟨c1, c2⟩ := cap_ineq hv (a := a + 1) (b := a + N) (by omega)
    (by
      intro x hx hxb
      have h := hle x (a + N) (by omega) hxb le_rfl (by omega)
      have e : a + 1 + 1 = a + 2 := by omega
      rw [e, ← hαβ]
      exact h)
    (by
      intro y hy hyb
      exact hle (a + 1) y le_rfl hy (by omega) (by omega))
  have e2 : a + 1 + 1 = a + 2 := by omega
  rw [e2] at c1 c2
  have hm : ∀ x y, a + 2 ≤ x → x < y → y ≤ a + N - 1 → ¬(x = a + 2 ∧ y = a + N - 1) →
      dist (v x) (v y) < dist (v (a + 2)) (v (a + N - 1)) := by
    intro x y hx hxy hy hne
    rcases Nat.lt_or_ge (a + 2) x with h | h
    · rcases Nat.lt_or_ge y (a + N - 1) with h' | h'
      · exact lt_trans (c1 x y h hxy hy) (c2 (a + 2) y le_rfl (by omega) h')
      · obtain rfl : y = a + N - 1 := by omega
        exact c1 x (a + N - 1) h hxy le_rfl
    · obtain rfl : x = a + 2 := by omega
      exact c2 (a + 2) y le_rfl hxy (by omega)
  -- Fact Q in the quadrilateral `v (a + 1), v (a + 2), v (a + N - 1), v (a + N)`
  have hιS : dist (v (a + 2)) (v (a + N - 1)) ∈ S := hS _ _ (by omega) (by omega)
  have hQ := hv.factQ' (i := a + 1) (j := a + 2) (k := a + N - 1) (l := a + N) (by omega)
    (by omega) (by omega) (by omega)
  have hαlt : dist (v (a + 1)) (v (a + N - 1)) < D :=
    short_of_span hv S hS hcard hmax (by omega) (by omega) (Or.inl (by omega))
  have hιlt : dist (v (a + 2)) (v (a + N - 1)) < dist (v (a + 1)) (v (a + N - 1)) := by
    linarith
  have hιr := rk_lt_of_lt hιS hιlt
  -- the chord `v (a + 1) v (a + N - 2)`
  have hεS : dist (v (a + 1)) (v (a + N - 2)) ∈ S := hS _ _ (by omega) (by omega)
  have hεlt := hd (a + N - 2) (by omega) (by omega)
  have hεr := rk_lt_of_lt hεS hεlt
  have hεl := low (a + 1) (a + N - 2) le_rfl (by omega) (by omega) (by omega)
  exact ⟨hm, by omega, by omega⟩

/-! ## 7. Lemma 7: no vertex is on three longest chords -/

/-- **Lemma 7, Case I.** Under the hypotheses of `triple_second`, the chord
`v (a + 1) v (a + N - 1)` does not have exactly `N - 2` smaller distances. (Otherwise
`v a v (a + N - 1)` is a longest chord, the longest chords from `v (a + N - 1)` to `v a` and from
`v (a + N)` to `v (a + 1)` lie side by side, and Lemma 7.1 says that `v (a + 1)` is not on a
third longest chord.) -/
theorem triple_caseI (hRun : RunLemma) {N : ℕ} {v : ℕ → Pt} (hv : CcwPolygon (2 * N) v)
    (hN : 4 ≤ N) (S : Finset ℝ)
    (hS : ∀ i j, i < j → j < i + 2 * N → dist (v i) (v j) ∈ S) (hcard : S.card ≤ N) {a : ℕ}
    {D : ℝ} (hmax : ∀ i j, i < j → j < i + 2 * N → dist (v i) (v j) ≤ D)
    (h1 : dist (v (a + 1)) (v (a + N + 2)) = D) (h3 : dist (v (a + 1)) (v (a + N)) = D)
    (hI : rk S (dist (v (a + 1)) (v (a + N - 1))) + 2 = N) : False := by
  have hD : dist (v (a + 1)) (v (a + 1 + N + 1)) = D := by
    have e : a + 1 + N + 1 = a + N + 2 := by omega
    rw [e]
    exact h1
  obtain ⟨-, hrkD, -, -, -⟩ := cap_facts hv (by omega) S hS hcard (c := a + 1) hmax hD
  obtain ⟨-, hc, -⟩ := triple_second hv hN S hS hcard hmax h1 h3
  have hαS : dist (v (a + 1)) (v (a + N - 1)) ∈ S := hS _ _ (by omega) (by omega)
  have hγS : dist (v a) (v (a + N - 1)) ∈ S := hS _ _ (by omega) (by omega)
  have hγr := rk_lt_of_lt hαS hc
  -- so `v a v (a + N - 1)` is a longest chord
  have hγ : dist (v a) (v (a + N - 1)) = D :=
    le_antisymm (hmax _ _ (by omega) (by omega)) (le_of_rk_le hγS (by omega))
  have e1 : v (a + N - 1 + N + 1) = v a := by
    have e : a + N - 1 + N + 1 = a + 2 * N := by omega
    rw [e, hv.per]
  have e2 : v (a + N - 1 + N + 2) = v (a + 1) := by
    have e : a + N - 1 + N + 2 = a + 1 + 2 * N := by omega
    rw [e, hv.per]
  have hD1 : dist (v (a + N - 1)) (v (a + N - 1 + N + 1)) = D := by
    rw [e1, dist_comm]
    exact hγ
  have hD2 : dist (v (a + N - 1 + 1)) (v (a + N - 1 + N + 2)) =
      dist (v (a + N - 1)) (v (a + N - 1 + N + 1)) := by
    have e : a + N - 1 + 1 = a + N := by omega
    rw [hD1, e2, e, dist_comm]
    exact h3
  have h := two_caps_third hRun hv (by omega) S hS hcard (a := a + N - 1)
    (fun i j hij hj => by
      rw [hD1]
      exact hmax i j hij hj) hD2
  have e3 : a + N - 1 + 3 = a + N + 2 := by omega
  rw [e3, e2, hD1, dist_comm, h1] at h
  exact lt_irrefl _ h

/-- **Lemma 7, Case II, Step 1.** Under the hypotheses of `triple_inner`, every chord `v x v y`
of the run `v (a + 2), ..., v (a + N)` has exactly `y - x - 1` smaller distances. -/
theorem triple_run (hRun : RunLemma) {N : ℕ} {v : ℕ → Pt} (hv : CcwPolygon (2 * N) v)
    (hN : 4 ≤ N) (S : Finset ℝ)
    (hS : ∀ i j, i < j → j < i + 2 * N → dist (v i) (v j) ∈ S) (hcard : S.card ≤ N) {a : ℕ}
    {D : ℝ} (hmax : ∀ i j, i < j → j < i + 2 * N → dist (v i) (v j) ≤ D)
    (h1 : dist (v (a + 1)) (v (a + N + 2)) = D) (h3 : dist (v (a + 1)) (v (a + N)) = D)
    (hII : rk S (dist (v (a + 1)) (v (a + N - 1))) + 3 = N) :
    ∀ x y, a + 2 ≤ x → x < y → y ≤ a + N → rk S (dist (v x) (v y)) + 1 = y - x := by
  have hD : dist (v (a + 1)) (v (a + 1 + N + 1)) = D := by
    have e : a + 1 + N + 1 = a + N + 2 := by omega
    rw [e]
    exact h1
  obtain ⟨-, -, pat, low, nest⟩ := cap_facts hv (by omega) S hS hcard (c := a + 1) hmax hD
  obtain ⟨hm, hr, -⟩ := triple_inner hv hN S hS hcard hmax h1 h3 hII
  have zig := cap_zigzag hv hS (a := a + 2) (b := a + N - 1) (by omega) hm hr
  have nestK := cap_nested hv hS (a := a + 2) (b := a + N - 1) (by omega) hm hr
  -- (R1): the chords whose two ends are at almost the same distance from the middle of the run
  have hR1 : ∀ x y, a + 2 ≤ x → x < y → y ≤ a + N → 2 * a + N ≤ x + y →
      x + y ≤ 2 * a + N + 4 → rk S (dist (v x) (v y)) + 1 = y - x := by
    intro x y hx hxy hy hlo hhi
    rcases Nat.lt_or_ge (x + y) (2 * a + N + 2) with h | h
    · exact zig x y hx hxy (by omega) (by omega) (by omega)
    · exact pat x y (by omega) hxy (by omega) (by omega) (by omega) (by omega)
  intro x y hx hxy hy
  rcases Nat.lt_or_ge N 5 with h4 | h5
  · exact hR1 x y hx hxy hy (by omega) (by omega)
  · have hrun := run_ranks hRun hv hS (b := a + 2) (L := N - 2) (by omega) (by omega)
      (by
        intro x y hxy hy hne hlo hhi
        have h' := hR1 (a + 2 + x) (a + 2 + y) (by omega) (by omega) (by omega) (by omega)
          (by omega)
        omega)
      (by
        intro x y hxy hy hne
        have h' := low (a + 2 + x) (a + 2 + y) (by omega) (by omega) (by omega) (by omega)
        omega)
      (by
        intro x z y hxz hzy hsum
        obtain ⟨hn, -⟩ := nestK x (by omega)
        have h' := hn (a + 2 + x) (a + 2 + z) le_rfl (by omega) (by omega) (by omega)
        have e2 : a + N - 1 - x = a + 2 + y := by omega
        rw [e2] at h'
        exact h')
      (by
        intro x z y hxz hzy hy hsum
        have h' := nest (x + 1) (by omega) (by omega) (a + 2 + z) (a + 2 + y) (by omega)
          (by omega) (by omega) (by omega)
        have e1 : a + 1 + (x + 1) = a + 2 + x := by omega
        have e2 : a + 1 + N + 1 - (x + 1) = a + 2 + y := by omega
        rw [e1, e2] at h'
        exact h')
    by_cases hend : x = a + 2 ∧ y = a + N
    · obtain ⟨rfl, rfl⟩ := hend
      exact hR1 (a + 2) (a + N) le_rfl (by omega) le_rfl (by omega) (by omega)
    · have h' := hrun (x - (a + 2)) (y - (a + 2)) (by omega) (by omega) (by omega)
      have e1 : a + 2 + (x - (a + 2)) = x := by omega
      have e2 : a + 2 + (y - (a + 2)) = y := by omega
      rw [e1, e2] at h'
      omega

/-- **Lemma 7, Case II.** Under the hypotheses of `triple_second`, the chord
`v (a + 1) v (a + N - 1)` does not have exactly `N - 3` smaller distances. (Steps 1 to 5 of the
written proof: the run `v (a + 2), ..., v (a + N)`; the vertex `v (a + 1)` continues it at the
front; the chord `v (a + 4) v (a + N + 1)`; the vertex `v (a + N + 1)` continues it at the back;
so `v (a + 2) v (a + N + 1)` is as long as `v (a + 1) v (a + N)`, but it is shorter.) -/
theorem triple_caseII (hRun : RunLemma) (hF : ExtendFront) (hB : ExtendBack) {N : ℕ}
    {v : ℕ → Pt} (hv : CcwPolygon (2 * N) v) (hN : 4 ≤ N) (S : Finset ℝ)
    (hS : ∀ i j, i < j → j < i + 2 * N → dist (v i) (v j) ∈ S) (hcard : S.card ≤ N) {a : ℕ}
    {D : ℝ} (hmax : ∀ i j, i < j → j < i + 2 * N → dist (v i) (v j) ≤ D)
    (h1 : dist (v (a + 1)) (v (a + N + 2)) = D) (h3 : dist (v (a + 1)) (v (a + N)) = D)
    (hII : rk S (dist (v (a + 1)) (v (a + N - 1))) + 3 = N) : False := by
  have hD : dist (v (a + 1)) (v (a + 1 + N + 1)) = D := by
    have e : a + 1 + N + 1 = a + N + 2 := by omega
    rw [e]
    exact h1
  obtain ⟨-, hrkD, pat, low, nest⟩ := cap_facts hv (by omega) S hS hcard (c := a + 1) hmax hD
  obtain ⟨-, -, hε⟩ := triple_inner hv hN S hS hcard hmax h1 h3 hII
  have run := triple_run hRun hv hN S hS hcard hmax h1 h3 hII
  -- Step 2: the vertex `v (a + 1)` continues the run at the front
  have front : ∀ j, j + 1 ≤ N - 2 →
      dist (v (a + 1 + 0)) (v (a + 1 + (j + 1))) =
        dist (v (a + 1 + 1)) (v (a + 1 + (j + 2))) := by
    refine hF (N - 2) (N - 4) (fun i => v (a + 1 + i)) (dist (v (a + 2)) (v (a + 3)))
      (dist (v (a + 2)) (v (a + 4))) (by omega) ?_ ?_ ?_ ?_ ?_
    · intro i j k hij hjk hk
      exact hv.ccw (a + 1 + i) (a + 1 + j) (a + 1 + k) (by omega) (by omega) (by omega)
    · intro j hj1 hj2
      exact eq_of_rk_eq (hS _ _ (by omega) (by omega)) (hS _ _ (by omega) (by omega))
        (by
          have r1 := run (a + 1 + j) (a + 1 + (j + 1)) (by omega) (by omega) (by omega)
          have r2 := run (a + 2) (a + 3) (by omega) (by omega) (by omega)
          omega)
    · intro j hj1 hj2
      exact eq_of_rk_eq (hS _ _ (by omega) (by omega)) (hS _ _ (by omega) (by omega))
        (by
          have r1 := run (a + 1 + j) (a + 1 + (j + 2)) (by omega) (by omega) (by omega)
          have r2 := run (a + 2) (a + 4) (by omega) (by omega) (by omega)
          omega)
    · show dist (v (a + 1 + 0)) (v (a + 1 + (N - 4 + 1))) =
        dist (v (a + 1 + 1)) (v (a + 1 + (N - 4 + 2)))
      have e0 : a + 1 + 0 = a + 1 := by omega
      have e1 : a + 1 + (N - 4 + 1) = a + N - 2 := by omega
      rw [e0, e1]
      exact eq_of_rk_eq (hS _ _ (by omega) (by omega)) (hS _ _ (by omega) (by omega))
        (by
          have r2 := run (a + 1 + 1) (a + 1 + (N - 4 + 2)) (by omega) (by omega) (by omega)
          omega)
    · show dist (v (a + 1 + 0)) (v (a + 1 + (N - 4 + 2))) =
        dist (v (a + 1 + 1)) (v (a + 1 + (N - 4 + 3)))
      have e0 : a + 1 + 0 = a + 1 := by omega
      have e1 : a + 1 + (N - 4 + 2) = a + N - 1 := by omega
      rw [e0, e1]
      exact eq_of_rk_eq (hS _ _ (by omega) (by omega)) (hS _ _ (by omega) (by omega))
        (by
          have r2 := run (a + 1 + 1) (a + 1 + (N - 4 + 3)) (by omega) (by omega) (by omega)
          omega)
  -- so every chord from `v (a + 1)` into the run, up to `v (a + N - 1)`, has the regular length
  have run0 : ∀ q, a + 2 ≤ q → q + 1 ≤ a + N →
      rk S (dist (v (a + 1)) (v q)) + 1 = q - (a + 1) := by
    intro q hq1 hq2
    have f := front (q - (a + 2)) (by omega)
    have r := run (a + 1 + 1) (a + 1 + (q - (a + 2) + 2)) (by omega) (by omega) (by omega)
    have e0 : a + 1 + 0 = a + 1 := by omega
    have e1 : a + 1 + (q - (a + 2) + 1) = q := by omega
    rw [e0, e1] at f
    rw [f]
    omega
  have runX : ∀ x y, a + 1 ≤ x → x < y → y ≤ a + N → ¬(x = a + 1 ∧ y = a + N) →
      rk S (dist (v x) (v y)) + 1 = y - x := by
    intro x y hx hxy hy hne
    rcases Nat.lt_or_ge (a + 1) x with h | h
    · exact run x y (by omega) hxy hy
    · obtain rfl : x = a + 1 := by omega
      exact run0 y (by omega) (by omega)
  -- Step 3: the chord `v (a + 4) v (a + N + 1)` has exactly `N - 4` smaller distances
  have step3 : rk S (dist (v (a + 4)) (v (a + N + 1))) + 4 = N := by
    have hζS : dist (v (a + 4)) (v (a + N + 1)) ∈ S := hS _ _ (by omega) (by omega)
    have hl := low (a + 4) (a + N + 1) (by omega) (by omega) (by omega) (by omega)
    have hn := nest 1 le_rfl (by omega) (a + 4) (a + N + 1) (by omega) (by omega) (by omega)
      (by omega)
    have hr := pat (a + 1 + 1) (a + 1 + N + 1 - 1) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega)
    have hu := rk_lt_of_lt hζS hn
    by_contra hcon
    have hζ : rk S (dist (v (a + 4)) (v (a + N + 1))) + 3 = N := by omega
    have hηS : dist (v (a + 3)) (v (a + N + 1)) ∈ S := hS _ _ (by omega) (by omega)
    have hηr := pat (a + 3) (a + N + 1) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega)
    have hζη : dist (v (a + 4)) (v (a + N + 1)) = dist (v (a + 3)) (v (a + N + 1)) :=
      eq_of_rk_eq hζS hηS (by omega)
    -- Fact Q in the quadrilateral `v (a + 3), v (a + 4), v (a + N + 1), v (a + N + 2)`
    have hQ := hv.factQ' (i := a + 3) (j := a + 4) (k := a + N + 1) (l := a + N + 2)
      (by omega) (by omega) (by omega) (by omega)
    have hlt : dist (v (a + 3)) (v (a + N + 2)) < dist (v (a + 4)) (v (a + N + 2)) := by
      linarith
    have hθS : dist (v (a + 3)) (v (a + N + 2)) ∈ S := hS _ _ (by omega) (by omega)
    have hθl := low (a + 3) (a + N + 2) (by omega) (by omega) (by omega) (by omega)
    have hκr := rk_lt_of_lt hθS hlt
    have hκlt : dist (v (a + 4)) (v (a + N + 2)) < D :=
      short_of_span hv S hS hcard hmax (by omega) (by omega) (Or.inl (by omega))
    have hκS : dist (v (a + 4)) (v (a + N + 2)) ∈ S := hS _ _ (by omega) (by omega)
    have hκu := rk_lt_of_lt hκS hκlt
    omega
  -- Step 4: the vertex `v (a + N + 1)` continues the run `v (a + 1), ..., v (a + N)` at the back
  have back : ∀ j, j + 1 ≤ N - 1 →
      dist (v (a + 1 + (j + 1))) (v (a + 1 + (N - 1 + 1))) =
        dist (v (a + 1 + j)) (v (a + 1 + (N - 1))) := by
    refine hB (N - 1) 1 (fun i => v (a + 1 + i)) (dist (v (a + 2)) (v (a + 3)))
      (dist (v (a + 2)) (v (a + 4))) (by omega) ?_ ?_ ?_ ?_ ?_
    · intro i j k hij hjk hk
      exact hv.ccw (a + 1 + i) (a + 1 + j) (a + 1 + k) (by omega) (by omega) (by omega)
    · intro j hj
      exact eq_of_rk_eq (hS _ _ (by omega) (by omega)) (hS _ _ (by omega) (by omega))
        (by
          have r1 := runX (a + 1 + j) (a + 1 + (j + 1)) (by omega) (by omega) (by omega)
            (by omega)
          have r2 := run (a + 2) (a + 3) (by omega) (by omega) (by omega)
          omega)
    · intro j hj
      exact eq_of_rk_eq (hS _ _ (by omega) (by omega)) (hS _ _ (by omega) (by omega))
        (by
          have r1 := runX (a + 1 + j) (a + 1 + (j + 2)) (by omega) (by omega) (by omega)
            (by omega)
          have r2 := run (a + 2) (a + 4) (by omega) (by omega) (by omega)
          omega)
    · show dist (v (a + 1 + (1 + 1))) (v (a + 1 + (N - 1 + 1))) =
        dist (v (a + 1 + 1)) (v (a + 1 + (N - 1)))
      exact eq_of_rk_eq (hS _ _ (by omega) (by omega)) (hS _ _ (by omega) (by omega))
        (by
          have r1 := pat (a + 1 + (1 + 1)) (a + 1 + (N - 1 + 1)) (by omega) (by omega)
            (by omega) (by omega) (by omega) (by omega)
          have r2 := run (a + 1 + 1) (a + 1 + (N - 1)) (by omega) (by omega) (by omega)
          omega)
    · show dist (v (a + 1 + (1 + 2))) (v (a + 1 + (N - 1 + 1))) =
        dist (v (a + 1 + (1 + 1))) (v (a + 1 + (N - 1)))
      have e1 : a + 1 + (1 + 2) = a + 4 := by omega
      have e2 : a + 1 + (N - 1 + 1) = a + N + 1 := by omega
      rw [e1, e2]
      exact eq_of_rk_eq (hS _ _ (by omega) (by omega)) (hS _ _ (by omega) (by omega))
        (by
          have r2 := run (a + 1 + (1 + 1)) (a + 1 + (N - 1)) (by omega) (by omega) (by omega)
          omega)
  -- Step 5: `v (a + 2) v (a + N + 1)` is as long as `v (a + 1) v (a + N)`, and it is shorter
  have b0 := back 0 (by omega)
  have r1 := pat (a + 1 + (0 + 1)) (a + 1 + (N - 1 + 1)) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega)
  have e0 : a + 1 + 0 = a + 1 := by omega
  have e1 : a + 1 + (N - 1) = a + N := by omega
  rw [e0, e1, h3] at b0
  rw [b0] at r1
  omega

/-- **Lemma 7 for one vertex.** In a strictly convex polygon with `2 N ≥ 8` vertices and at most
`N` distances, no vertex `v (a + 1)` is at the largest distance from both `v (a + N)` and
`v (a + N + 2)`. -/
theorem triple_false (hRun : RunLemma) (hF : ExtendFront) (hB : ExtendBack) {N : ℕ}
    {v : ℕ → Pt} (hv : CcwPolygon (2 * N) v) (hN : 4 ≤ N) (S : Finset ℝ)
    (hS : ∀ i j, i < j → j < i + 2 * N → dist (v i) (v j) ∈ S) (hcard : S.card ≤ N) {a : ℕ}
    {D : ℝ} (hmax : ∀ i j, i < j → j < i + 2 * N → dist (v i) (v j) ≤ D)
    (h1 : dist (v (a + 1)) (v (a + N + 2)) = D) (h3 : dist (v (a + 1)) (v (a + N)) = D) :
    False := by
  obtain ⟨hb, -, -⟩ := triple_second hv hN S hS hcard hmax h1 h3
  rcases hb with hII | hI
  · exact triple_caseII hRun hF hB hv hN S hS hcard hmax h1 h3 hII
  · exact triple_caseI hRun hv hN S hS hcard hmax h1 h3 hI

/-- **Fishburn's Lemma 7 from the three statements of plane geometry.** The conclusion is, word
for word, the hypothesis `no_triple` of `M_of_three_parts` (PART 5). The first half is
`triple_false` for the vertex `v (N + 1)`, the second half for the vertex `v 0 = v (2 N)`. -/
theorem no_triple_of_geo (hRun : RunLemma) (hF : ExtendFront) (hB : ExtendBack) :
    ∀ (N : ℕ) (v : ℕ → Pt), CcwPolygon (2 * N) v → 4 ≤ N → ∀ S : Finset ℝ,
      (∀ i j, i < j → j < i + 2 * N → dist (v i) (v j) ∈ S) → S.card ≤ N →
      (∀ i j, dist (v i) (v j) ≤ dist (v 0) (v (N + 1))) →
      dist (v 2) (v (N + 1)) < dist (v 0) (v (N + 1)) ∧
      dist (v 0) (v (N - 1)) < dist (v 0) (v (N + 1)) := by
  intro N v hv hN S hS hcard hmax
  have hmax' : ∀ i j, i < j → j < i + 2 * N → dist (v i) (v j) ≤ dist (v 0) (v (N + 1)) :=
    fun i j _ _ => hmax i j
  constructor
  · by_contra hcon
    have h2 : dist (v 2) (v (N + 1)) = dist (v 0) (v (N + 1)) :=
      le_antisymm (hmax _ _) (not_lt.mp hcon)
    have e1 : v (N + N + 2) = v 2 := by
      have e : N + N + 2 = 2 + 2 * N := by omega
      rw [e, hv.per]
    have e2 : v (N + N) = v 0 := by
      have e : N + N = 0 + 2 * N := by omega
      rw [e, hv.per]
    exact triple_false hRun hF hB hv hN S hS hcard (a := N) hmax'
      (by
        rw [e1, dist_comm (v (N + 1)) (v 2)]
        exact h2)
      (by rw [e2, dist_comm (v (N + 1)) (v 0)])
  · by_contra hcon
    have h2 : dist (v 0) (v (N - 1)) = dist (v 0) (v (N + 1)) :=
      le_antisymm (hmax _ _) (not_lt.mp hcon)
    have e1 : v (2 * N - 1 + 1) = v 0 := by
      have e : 2 * N - 1 + 1 = 0 + 2 * N := by omega
      rw [e, hv.per]
    have e2 : v (2 * N - 1 + N + 2) = v (N + 1) := by
      have e : 2 * N - 1 + N + 2 = N + 1 + 2 * N := by omega
      rw [e, hv.per]
    have e3 : v (2 * N - 1 + N) = v (N - 1) := by
      have e : 2 * N - 1 + N = N - 1 + 2 * N := by omega
      rw [e, hv.per]
    exact triple_false hRun hF hB hv hN S hS hcard (a := 2 * N - 1) hmax'
      (by rw [e1, e2])
      (by
        rw [e1, e3]
        exact h2)

/-- **Statement M from the three statements of plane geometry and the two other parts.** `M`
(PART 5) follows from `RunLemma`, `ExtendFront`, `ExtendBack` and the hypotheses `cap_run` and
`far_vertices` of `M_of_three_parts` (the texts are those of PART 5, copied). None of these five
is proved in this part: PART 7 proves the three statements of plane geometry, PART 8 proves
`far_vertices`, and PART 9 proves `cap_run` from the run lemma and then `M`
(`E133.statement_M`). -/
theorem M_of_geo_and_two_parts (hRun : RunLemma) (hF : ExtendFront) (hB : ExtendBack)
    (cap_run : ∀ (N : ℕ) (v : ℕ → Pt), CcwPolygon (2 * N) v → 4 ≤ N → ∀ S : Finset ℝ,
      (∀ i j, i < j → j < i + 2 * N → dist (v i) (v j) ∈ S) → S.card ≤ N →
      (∀ i j, dist (v i) (v j) ≤ dist (v 0) (v (N + 1))) →
      dist (v 2) (v (N + 1)) < dist (v 0) (v (N + 1)) →
      dist (v 0) (v (N - 1)) < dist (v 0) (v (N + 1)) →
      (∀ i, i ≤ N → dist (v i) (v (i + 1)) = dist (v 0) (v 1)) ∧
      (∀ i, i + 1 ≤ N → dist (v i) (v (i + 2)) = dist (v 0) (v 2)))
    (far_vertices : ∀ (N : ℕ) (v : ℕ → Pt), CcwPolygon (2 * N) v → 4 ≤ N → ∀ S : Finset ℝ,
      (∀ i j, i < j → j < i + 2 * N → dist (v i) (v j) ∈ S) → S.card ≤ N →
      (∀ i j, dist (v i) (v j) ≤ dist (v 0) (v (N + 1))) →
      (∀ i, i ≤ N → dist (v i) (v (i + 1)) = dist (v 0) (v 1)) →
      (∀ i, i + 1 ≤ N → dist (v i) (v (i + 2)) = dist (v 0) (v 2)) →
      ∃ g : ℕ, ∃ s t : ℝ, N + 2 ≤ g ∧ g ≤ 2 * N ∧
        (∀ i, g ≤ i → i + 1 < g + 2 * N → dist (v i) (v (i + 1)) = s) ∧
        (∀ i, g ≤ i → i + 2 < g + 2 * N → dist (v i) (v (i + 2)) = t)) : M :=
  M_of_three_parts (no_triple_of_geo hRun hF hB) cap_run far_vertices

end E101

/-!
# PART 7 (experiment E-134): the geometric lemmas of section 6 of the written proof

The text of `lean/E-134/GeometricLemmas.lean` without its header, its imports and its part A. Part A
of that file is the vocabulary `Pt`, `cross2`, `CcwPolygon`, `rk` of PART 1, the same text, and is
not repeated. Three lemmas of that file are not repeated either, because PART 1 has them:
`geo_dist_sq` (in PART 1: `ec_dist_sq`), `geo_cross_cyc` (`cross2_cyc`) and `geo_pt_ext` (`pt_ext`);
the proofs below name the lemmas of PART 1. Nothing in PART 7 is the work of E-133.
-/

namespace E51

open scoped Classical

/-! ## B. The lemmas of E-134 -/

/-! ### B.0 Coordinates -/

/-- Two distances are equal when their squares, in coordinates, are equal. -/
theorem geo_dist_eq_iff (p q p' q' : Pt) :
    dist p q = dist p' q' ↔
      (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 = (p' 0 - q' 0) ^ 2 + (p' 1 - q' 1) ^ 2 := by
  rw [← ec_dist_sq, ← ec_dist_sq]
  constructor
  · intro h
    rw [h]
  · intro h
    have h1 : |dist p q| = |dist p' q'| := (sq_eq_sq_iff_abs_eq_abs _ _).mp h
    rwa [abs_of_nonneg dist_nonneg, abs_of_nonneg dist_nonneg] at h1

/-- Comparison of two distances through their squares. -/
theorem geo_dist_lt_iff (p q p' q' : Pt) :
    dist p q < dist p' q' ↔
      (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 < (p' 0 - q' 0) ^ 2 + (p' 1 - q' 1) ^ 2 := by
  rw [← ec_dist_sq, ← ec_dist_sq, sq_lt_sq, abs_of_nonneg dist_nonneg,
    abs_of_nonneg dist_nonneg]

/-- The cross product of two differences, in coordinates. -/
theorem geo_cross (a b c : Pt) :
    cross2 (b - a) (c - a) = (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0) := by
  simp only [cross2, PiLp.sub_apply]

theorem geo_pos_eq_of_sq_eq {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (h : x ^ 2 = y ^ 2) : x = y := by
  have hprod : (x - y) * (x + y) = 0 := by linear_combination h
  rcases mul_eq_zero.mp hprod with h1 | h1
  · linarith
  · linarith

/-- A vector that has a nonzero cross product with another one is not zero. -/
theorem geo_sq_pos_of_cross {u0 u1 a0 a1 : ℝ} (h : 0 < u0 * a1 - u1 * a0) :
    0 < u0 ^ 2 + u1 ^ 2 := by
  by_contra hneg
  have e0 : u0 = 0 := by nlinarith [sq_nonneg u0, sq_nonneg u1]
  have e1 : u1 = 0 := by nlinarith [sq_nonneg u0, sq_nonneg u1]
  rw [e0, e1] at h
  simp at h

/-! ### B.1 Lemma G and the trapezoid -/

/-- Lemma G in coordinates. -/
theorem geo_G_real {a0 a1 b0 b1 p0 p1 q0 q1 : ℝ}
    (h1 : (p0 - a0) ^ 2 + (p1 - a1) ^ 2 = (q0 - a0) ^ 2 + (q1 - a1) ^ 2)
    (h2 : (p0 - b0) ^ 2 + (p1 - b1) ^ 2 = (q0 - b0) ^ 2 + (q1 - b1) ^ 2)
    (hp : 0 < (b0 - a0) * (p1 - a1) - (b1 - a1) * (p0 - a0))
    (hq : 0 < (b0 - a0) * (q1 - a1) - (b1 - a1) * (q0 - a0)) : p0 = q0 ∧ p1 = q1 := by
  have hdot : (b0 - a0) * (p0 - a0) + (b1 - a1) * (p1 - a1)
      = (b0 - a0) * (q0 - a0) + (b1 - a1) * (q1 - a1) := by
    linear_combination (h1 - h2) / 2
  have hsq : ((b0 - a0) * (p1 - a1) - (b1 - a1) * (p0 - a0)) ^ 2
      = ((b0 - a0) * (q1 - a1) - (b1 - a1) * (q0 - a0)) ^ 2 := by
    linear_combination ((b0 - a0) ^ 2 + (b1 - a1) ^ 2) * h1
      - ((b0 - a0) * (p0 - a0) + (b1 - a1) * (p1 - a1) + (b0 - a0) * (q0 - a0)
        + (b1 - a1) * (q1 - a1)) * hdot
  have hc := geo_pos_eq_of_sq_eq hp hq hsq
  have hu := geo_sq_pos_of_cross hp
  have k0 : ((b0 - a0) ^ 2 + (b1 - a1) ^ 2) * (p0 - q0) = 0 := by
    linear_combination (b0 - a0) * hdot - (b1 - a1) * hc
  have k1 : ((b0 - a0) ^ 2 + (b1 - a1) ^ 2) * (p1 - q1) = 0 := by
    linear_combination (b1 - a1) * hdot + (b0 - a0) * hc
  constructor
  · rcases mul_eq_zero.mp k0 with h | h
    · linarith
    · linarith
  · rcases mul_eq_zero.mp k1 with h | h
    · linarith
    · linarith

/-- Lemma G in the form `two_dist_side` of `lean/E-87/STATUS.md`: both points on the left of the
directed line from `a` to `b`. -/
theorem geo_two_dist_side {a b p q : Pt} (h1 : dist p a = dist q a) (h2 : dist p b = dist q b)
    (hp : 0 < cross2 (b - a) (p - a)) (hq : 0 < cross2 (b - a) (q - a)) : p = q := by
  have h1' := (geo_dist_eq_iff _ _ _ _).mp h1
  have h2' := (geo_dist_eq_iff _ _ _ _).mp h2
  rw [geo_cross] at hp hq
  obtain ⟨e0, e1⟩ := geo_G_real h1' h2' hp hq
  exact pt_ext e0 e1

/-- The trapezoid, with `q1` at the origin: `u = q2 - q1`, `a = q0 - q1`, `d = q3 - q1`. -/
theorem geo_trapezoid_rel {u0 u1 a0 a1 d0 d1 P0 P1 : ℝ}
    (h0 : 0 < u0 * a1 - u1 * a0) (h3 : 0 < u0 * d1 - u1 * d0)
    (hs : a0 ^ 2 + a1 ^ 2 = (u0 - d0) ^ 2 + (u1 - d1) ^ 2)
    (hd : (a0 - u0) ^ 2 + (a1 - u1) ^ 2 = d0 ^ 2 + d1 ^ 2)
    (hp : P0 ^ 2 + P1 ^ 2 = (P0 - u0) ^ 2 + (P1 - u1) ^ 2) :
    (P0 - a0) ^ 2 + (P1 - a1) ^ 2 = (P0 - d0) ^ 2 + (P1 - d1) ^ 2 := by
  have hsum : u0 * a0 + u1 * a1 + (u0 * d0 + u1 * d1) = u0 ^ 2 + u1 ^ 2 := by
    linear_combination (hs - hd) / 2
  have hsq : (u0 * a1 - u1 * a0) ^ 2 = (u0 * d1 - u1 * d0) ^ 2 := by
    linear_combination (u0 ^ 2 + u1 ^ 2) * hd
      + (u0 ^ 2 + u1 ^ 2 - (u0 * a0 + u1 * a1 - (u0 * d0 + u1 * d1))) * hsum
  have hc := geo_pos_eq_of_sq_eq h0 h3 hsq
  have hu := geo_sq_pos_of_cross h0
  have key : (u0 ^ 2 + u1 ^ 2) *
      ((P0 - a0) ^ 2 + (P1 - a1) ^ 2 - ((P0 - d0) ^ 2 + (P1 - d1) ^ 2)) = 0 := by
    linear_combination (u0 ^ 2 + u1 ^ 2) * hd + (u0 ^ 2 + u1 ^ 2) * hsum
      - (u0 * a0 + u1 * a1 - (u0 * d0 + u1 * d1)) * hp - 2 * (u0 * P1 - u1 * P0) * hc
  rcases mul_eq_zero.mp key with h | h
  · linarith
  · linarith

/-- **The trapezoid** (`trapezoid_bisector` of `lean/E-87/STATUS.md`; the step
`ρ(Q_k) = Q_{k-3}` in the proof of Lemma X (b)). Let `q0` and `q3` lie on the left of the
directed line from `q1` to `q2`, with `|q0 q1| = |q2 q3|` and `|q0 q2| = |q1 q3|`. A point at
the same distance from `q1` and `q2` is at the same distance from `q0` and `q3`. -/
theorem geo_trapezoid_bisector {q0 q1 q2 q3 p : Pt}
    (h0 : 0 < cross2 (q2 - q1) (q0 - q1)) (h3 : 0 < cross2 (q2 - q1) (q3 - q1))
    (hs : dist q0 q1 = dist q2 q3) (hd : dist q0 q2 = dist q1 q3)
    (hp : dist p q1 = dist p q2) : dist p q0 = dist p q3 := by
  have hs' := (geo_dist_eq_iff _ _ _ _).mp hs
  have hd' := (geo_dist_eq_iff _ _ _ _).mp hd
  have hp' := (geo_dist_eq_iff _ _ _ _).mp hp
  rw [geo_cross] at h0 h3
  rw [geo_dist_eq_iff]
  have key := geo_trapezoid_rel (P0 := p 0 - q1 0) (P1 := p 1 - q1 1) h0 h3
    (by linear_combination hs') (by linear_combination hd') (by linear_combination hp')
  linear_combination key

/-! ### B.2 Lemma V

`geo_pentagon_dots` and `geo_pentagon_far` are the texts of `E87.pentagon_real_dots` and
`E87.pentagon_real_far` of `lean/E-87/GeomTools.lean` (experiment E-87 of this workstream,
sha256 2d4edfb0...ec30, real check there at 11:35 UTC), reused with these changes: the names;
in the first one the hypothesis `sbce` is not asked (it gave `b ≠ 0`, which follows from
`sbcf`); three short steps use `geo_pos_eq_of_sq_eq` and `geo_sq_pos_of_cross`. The letters are
those of E-87: the origin is `c = B_1`, and `b = B_0 - B_1`, `e = B_2 - B_1`, `a = X - B_1`,
`f = Y - B_1`. -/

/-- Lemma V in coordinates, first half: two equalities of inner products. -/
theorem geo_pentagon_dots {b0 b1 e0 e1 a0 a1 f0 f1 : ℝ}
    (h1 : b0 ^ 2 + b1 ^ 2 = e0 ^ 2 + e1 ^ 2)
    (h2 : a0 ^ 2 + a1 ^ 2 = f0 ^ 2 + f1 ^ 2)
    (h3 : (a0 - e0) ^ 2 + (a1 - e1) ^ 2 = (f0 - b0) ^ 2 + (f1 - b1) ^ 2)
    (sace : 0 < e0 * a1 - e1 * a0) (sbcf : 0 < f0 * b1 - f1 * b0) :
    a0 * e0 + a1 * e1 = f0 * b0 + f1 * b1 ∧ a0 * b0 + a1 * b1 = f0 * e0 + f1 * e1 := by
  have hp : a0 * e0 + a1 * e1 = f0 * b0 + f1 * b1 := by
    linear_combination (1 / 2 : ℝ) * h2 - (1 / 2 : ℝ) * h1 - (1 / 2 : ℝ) * h3
  have hq2 : (e0 * a1 - e1 * a0) ^ 2 = (f0 * b1 - f1 * b0) ^ 2 := by
    linear_combination (e0 ^ 2 + e1 ^ 2) * h2 - (f0 ^ 2 + f1 ^ 2) * h1
      - (a0 * e0 + a1 * e1 + f0 * b0 + f1 * b1) * hp
  have hq : e0 * a1 - e1 * a0 = f0 * b1 - f1 * b0 := geo_pos_eq_of_sq_eq sace sbcf hq2
  have hb : 0 < b0 ^ 2 + b1 ^ 2 := by
    have h := geo_sq_pos_of_cross (u0 := b1) (u1 := b0) (a0 := f1) (a1 := f0) (by linarith)
    linarith
  have K1' : (b0 ^ 2 + b1 ^ 2) * (a0 * b0 + a1 * b1 - (f0 * e0 + f1 * e1)) = 0 := by
    linear_combination (a0 * b0 + a1 * b1) * h1 + (e0 * b0 + e1 * b1) * hp
      + (e0 * b1 - e1 * b0) * hq
  have hz := (mul_eq_zero.mp K1').resolve_left hb.ne'
  exact ⟨hp, by linear_combination hz⟩

/-- Lemma V in coordinates, second half: the two strict inequalities. -/
theorem geo_pentagon_far {b0 b1 e0 e1 a0 a1 f0 f1 : ℝ}
    (h1 : b0 ^ 2 + b1 ^ 2 = e0 ^ 2 + e1 ^ 2)
    (hp : a0 * e0 + a1 * e1 = f0 * b0 + f1 * b1)
    (K1 : a0 * b0 + a1 * b1 = f0 * e0 + f1 * e1)
    (hab : (a0 - b0) ^ 2 + (a1 - b1) ^ 2 = a0 ^ 2 + a1 ^ 2)
    (sbce : 0 < e0 * b1 - e1 * b0)
    (sabe : 0 < (b0 - a0) * (e1 - a1) - (b1 - a1) * (e0 - a0))
    (saef : 0 < (e0 - a0) * (f1 - a1) - (e1 - a1) * (f0 - a0)) :
    (f0 - a0) ^ 2 + (f1 - a1) ^ 2 < b0 ^ 2 + b1 ^ 2 ∧
      4 * ((f0 - a0) ^ 2 + (f1 - a1) ^ 2) < (e0 - b0) ^ 2 + (e1 - b1) ^ 2 := by
  have hd : 0 < (e0 - b0) ^ 2 + (e1 - b1) ^ 2 :=
    geo_sq_pos_of_cross (u0 := e0 - b0) (u1 := e1 - b1) (a0 := b0) (a1 := b1) (by linarith)
  have hY : b0 * e1 - b1 * e0 < 0 := by linarith only [sbce]
  have hpar' : ((f0 - a0) * (e1 - b1) - (f1 - a1) * (e0 - b0)) *
      (2 * (b0 * e1 - b1 * e0)) = 0 := by
    linear_combination (-((e0 - b0) ^ 2 + (e1 - b1) ^ 2)) * K1
      - ((e0 - b0) ^ 2 + (e1 - b1) ^ 2) * hp
      + ((f0 - a0) * (e0 - b0) + (f1 - a1) * (e1 - b1)) * h1
  have hpar : (f0 - a0) * (e1 - b1) - (f1 - a1) * (e0 - b0) = 0 := by
    have h2Y : 2 * (b0 * e1 - b1 * e0) ≠ 0 := by
      intro h
      linarith only [h, hY]
    exact (mul_eq_zero.mp hpar').resolve_right h2Y
  have hxd : (f0 - a0) * (e0 - b0) + (f1 - a1) * (e1 - b1)
      = -2 * (a0 * (e0 - b0) + a1 * (e1 - b1)) := by
    linear_combination (-1 : ℝ) * K1 + hp
  have hid16 : ((e0 - a0) * (f1 - a1) - (e1 - a1) * (f0 - a0)) *
      ((e0 - b0) ^ 2 + (e1 - b1) ^ 2)
      = ((b0 - a0) * (e1 - a1) - (b1 - a1) * (e0 - a0)) *
        (-2 * (a0 * (e0 - b0) + a1 * (e1 - b1))) := by
    linear_combination ((b0 - a0) * (e1 - a1) - (b1 - a1) * (e0 - a0)) * hxd
      - ((e0 - a0) * (e0 - b0) + (e1 - a1) * (e1 - b1)) * hpar
  have had : a0 * (e0 - b0) + a1 * (e1 - b1) < 0 := by
    by_contra hcon
    have hcon' : 0 ≤ a0 * (e0 - b0) + a1 * (e1 - b1) := not_lt.mp hcon
    have hpos := mul_pos saef hd
    have hnn := mul_nonneg sabe.le hcon'
    linarith only [hpos, hnn, hid16]
  have hG : ((e0 - b0) ^ 2 + (e1 - b1) ^ 2) *
      (4 * (a0 * (e0 - b0) + a1 * (e1 - b1)) + ((e0 - b0) ^ 2 + (e1 - b1) ^ 2))
      = 4 * ((b0 * e1 - b1 * e0) *
        (2 * (a0 * (e1 - b1) - a1 * (e0 - b0)) - (b0 * e1 - b1 * e0))) := by
    linear_combination (-4 * (a0 * (e0 - b0) + a1 * (e1 - b1))
        - (b0 ^ 2 + b1 ^ 2 - e0 ^ 2 - e1 ^ 2) - 2 * ((e0 - b0) ^ 2 + (e1 - b1) ^ 2)) * h1
      + 4 * ((e0 - b0) ^ 2 + (e1 - b1) ^ 2) * hab
  have h2XY : 2 * (a0 * (e1 - b1) - a1 * (e0 - b0)) - (b0 * e1 - b1 * e0) < 0 := by
    linarith only [sabe, hY]
  have hlow : 0 < 4 * (a0 * (e0 - b0) + a1 * (e1 - b1))
      + ((e0 - b0) ^ 2 + (e1 - b1) ^ 2) := by
    by_contra hcon
    have hcon' : 4 * (a0 * (e0 - b0) + a1 * (e1 - b1))
        + ((e0 - b0) ^ 2 + (e1 - b1) ^ 2) ≤ 0 := not_lt.mp hcon
    have hYpos := mul_pos_of_neg_of_neg hY h2XY
    have hle := mul_nonneg hd.le (neg_nonneg.mpr hcon')
    linarith only [hYpos, hle, hG]
  have h16 : 16 * (a0 * (e0 - b0) + a1 * (e1 - b1)) ^ 2
      < ((e0 - b0) ^ 2 + (e1 - b1) ^ 2) ^ 2 := by
    have hup : 0 < ((e0 - b0) ^ 2 + (e1 - b1) ^ 2)
        - 4 * (a0 * (e0 - b0) + a1 * (e1 - b1)) := by linarith only [had, hd]
    have hprod2 := mul_pos hlow hup
    linarith only [hprod2]
  have hx2 : ((f0 - a0) ^ 2 + (f1 - a1) ^ 2) * ((e0 - b0) ^ 2 + (e1 - b1) ^ 2)
      = 4 * (a0 * (e0 - b0) + a1 * (e1 - b1)) ^ 2 := by
    linear_combination ((f0 - a0) * (e0 - b0) + (f1 - a1) * (e1 - b1)
        - 2 * (a0 * (e0 - b0) + a1 * (e1 - b1))) * hxd
      + ((f0 - a0) * (e1 - b1) - (f1 - a1) * (e0 - b0)) * hpar
  have hC2b : 4 * ((f0 - a0) ^ 2 + (f1 - a1) ^ 2) < (e0 - b0) ^ 2 + (e1 - b1) ^ 2 := by
    by_contra hcon
    have hcon' := not_lt.mp hcon
    have hmul := mul_le_mul_of_nonneg_right hcon' hd.le
    linarith only [hmul, hx2, h16]
  have hdm : (e0 - b0) ^ 2 + (e1 - b1) ^ 2 + ((e0 + b0) ^ 2 + (e1 + b1) ^ 2)
      = 4 * (b0 ^ 2 + b1 ^ 2) := by
    linear_combination (-2 : ℝ) * h1
  have hC2a : (f0 - a0) ^ 2 + (f1 - a1) ^ 2 < b0 ^ 2 + b1 ^ 2 := by
    linarith only [hC2b, hdm, sq_nonneg (e0 + b0), sq_nonneg (e1 + b1)]
  exact ⟨hC2a, hC2b⟩

/-- **Lemma V, first statement, for five points.** Only two of the conditions of convex
position are used: `y` lies on the left of the directed line from `b0` to `b1`, and `x` on the
left of the directed line from `b1` to `b2`. -/
theorem geo_lemma_V_eq {x b0 b1 b2 y : Pt}
    (hy : 0 < cross2 (b1 - b0) (y - b0)) (hx : 0 < cross2 (b2 - b1) (x - b1))
    (h1 : dist b0 b1 = dist b1 b2) (h2 : dist x b1 = dist y b1) (h3 : dist x b2 = dist y b0) :
    dist x b0 = dist y b2 := by
  have h1' := (geo_dist_eq_iff _ _ _ _).mp h1
  have h2' := (geo_dist_eq_iff _ _ _ _).mp h2
  have h3' := (geo_dist_eq_iff _ _ _ _).mp h3
  rw [geo_cross] at hy hx
  have e1 : (b0 0 - b1 0) ^ 2 + (b0 1 - b1 1) ^ 2
      = (b2 0 - b1 0) ^ 2 + (b2 1 - b1 1) ^ 2 := by
    linear_combination h1'
  have e3 : (x 0 - b1 0 - (b2 0 - b1 0)) ^ 2 + (x 1 - b1 1 - (b2 1 - b1 1)) ^ 2
      = (y 0 - b1 0 - (b0 0 - b1 0)) ^ 2 + (y 1 - b1 1 - (b0 1 - b1 1)) ^ 2 := by
    linear_combination h3'
  have sy : 0 < (y 0 - b1 0) * (b0 1 - b1 1) - (y 1 - b1 1) * (b0 0 - b1 0) := by linarith
  obtain ⟨_, K1⟩ := geo_pentagon_dots e1 h2' e3 hx sy
  rw [geo_dist_eq_iff]
  linear_combination h2' + e1 - 2 * K1

/-- **Lemma V, second statement, for five points.** In addition to the two conditions of
`geo_lemma_V_eq`: the triples `(b0, b1, b2)`, `(b0, b2, x)` and `(b2, y, x)` are
counterclockwise. -/
theorem geo_lemma_V_lt {x b0 b1 b2 y : Pt}
    (hb : 0 < cross2 (b1 - b0) (b2 - b0))
    (hy : 0 < cross2 (b1 - b0) (y - b0)) (hx : 0 < cross2 (b2 - b1) (x - b1))
    (hx2 : 0 < cross2 (b2 - b0) (x - b0)) (hyx : 0 < cross2 (y - b2) (x - b2))
    (h1 : dist b0 b1 = dist b1 b2) (h2 : dist x b1 = dist y b1) (h3 : dist x b2 = dist y b0)
    (h4 : dist x b0 = dist x b1) : dist x y < dist b0 b1 := by
  have h1' := (geo_dist_eq_iff _ _ _ _).mp h1
  have h2' := (geo_dist_eq_iff _ _ _ _).mp h2
  have h3' := (geo_dist_eq_iff _ _ _ _).mp h3
  have h4' := (geo_dist_eq_iff _ _ _ _).mp h4
  rw [geo_cross] at hb hy hx hx2 hyx
  have e1 : (b0 0 - b1 0) ^ 2 + (b0 1 - b1 1) ^ 2
      = (b2 0 - b1 0) ^ 2 + (b2 1 - b1 1) ^ 2 := by
    linear_combination h1'
  have e3 : (x 0 - b1 0 - (b2 0 - b1 0)) ^ 2 + (x 1 - b1 1 - (b2 1 - b1 1)) ^ 2
      = (y 0 - b1 0 - (b0 0 - b1 0)) ^ 2 + (y 1 - b1 1 - (b0 1 - b1 1)) ^ 2 := by
    linear_combination h3'
  have e4 : (x 0 - b1 0 - (b0 0 - b1 0)) ^ 2 + (x 1 - b1 1 - (b0 1 - b1 1)) ^ 2
      = (x 0 - b1 0) ^ 2 + (x 1 - b1 1) ^ 2 := by
    linear_combination h4'
  have sy : 0 < (y 0 - b1 0) * (b0 1 - b1 1) - (y 1 - b1 1) * (b0 0 - b1 0) := by linarith
  have sb : 0 < (b2 0 - b1 0) * (b0 1 - b1 1) - (b2 1 - b1 1) * (b0 0 - b1 0) := by linarith
  have sx2 : 0 < (b0 0 - b1 0 - (x 0 - b1 0)) * (b2 1 - b1 1 - (x 1 - b1 1))
      - (b0 1 - b1 1 - (x 1 - b1 1)) * (b2 0 - b1 0 - (x 0 - b1 0)) := by linarith
  have syx : 0 < (b2 0 - b1 0 - (x 0 - b1 0)) * (y 1 - b1 1 - (x 1 - b1 1))
      - (b2 1 - b1 1 - (x 1 - b1 1)) * (y 0 - b1 0 - (x 0 - b1 0)) := by linarith
  obtain ⟨hp, K1⟩ := geo_pentagon_dots e1 h2' e3 hx sy
  obtain ⟨m1, _⟩ := geo_pentagon_far e1 hp K1 e4 sb sx2 syx
  rw [geo_dist_lt_iff]
  linarith

/-- **Lemma V** as in the text: `X = w i0`, `B_0 = w i1`, `B_1 = w i2`, `B_2 = w i3`,
`Y = w i4` are five points in strictly convex position, in this (counterclockwise) order. -/
theorem geo_lemma_V {w : ℕ → Pt} {i0 i1 i2 i3 i4 : ℕ} (h01 : i0 < i1) (h12 : i1 < i2)
    (h23 : i2 < i3) (h34 : i3 < i4)
    (hw : ∀ i j l, i0 ≤ i → i < j → j < l → l ≤ i4 → 0 < cross2 (w j - w i) (w l - w i))
    (h1 : dist (w i1) (w i2) = dist (w i2) (w i3))
    (h2 : dist (w i0) (w i2) = dist (w i4) (w i2))
    (h3 : dist (w i0) (w i3) = dist (w i4) (w i1)) :
    dist (w i0) (w i1) = dist (w i4) (w i3) ∧
    (dist (w i0) (w i1) = dist (w i0) (w i2) → dist (w i0) (w i4) < dist (w i1) (w i2)) := by
  have hy : 0 < cross2 (w i2 - w i1) (w i4 - w i1) :=
    hw i1 i2 i4 (by omega) h12 (by omega) le_rfl
  have hx : 0 < cross2 (w i3 - w i2) (w i0 - w i2) := by
    rw [cross2_cyc]
    exact hw i0 i2 i3 le_rfl (by omega) h23 (by omega)
  refine ⟨geo_lemma_V_eq hy hx h1 h2 h3, fun h4 => ?_⟩
  have hb : 0 < cross2 (w i2 - w i1) (w i3 - w i1) := hw i1 i2 i3 (by omega) h12 h23 (by omega)
  have hx2 : 0 < cross2 (w i3 - w i1) (w i0 - w i1) := by
    rw [cross2_cyc]
    exact hw i0 i1 i3 le_rfl h01 (by omega) (by omega)
  have hyx : 0 < cross2 (w i4 - w i3) (w i0 - w i3) := by
    rw [cross2_cyc]
    exact hw i0 i3 i4 le_rfl (by omega) h34 le_rfl
  exact geo_lemma_V_lt hb hy hx hx2 hyx h1 h2 h3 h4

/-! ### B.3 Runs: (RR1) and a part of (RR2) -/

/-- `y` is the image of `x` under the rotation (direct isometry) with matrix `(p, -q; q, p)`
and translation `(t0, t1)`. The rotation is kept as four real numbers. -/
def geo_Rot (p q t0 t1 : ℝ) (x y : Pt) : Prop :=
  y 0 = p * x 0 - q * x 1 + t0 ∧ y 1 = q * x 0 + p * x 1 + t1

theorem geo_rot_dist_real {p q t0 t1 a0 a1 a0' a1' b0 b1 b0' b1' : ℝ} (hpq : p ^ 2 + q ^ 2 = 1)
    (ha0 : a0' = p * a0 - q * a1 + t0) (ha1 : a1' = q * a0 + p * a1 + t1)
    (hb0 : b0' = p * b0 - q * b1 + t0) (hb1 : b1' = q * b0 + p * b1 + t1) :
    (a0' - b0') ^ 2 + (a1' - b1') ^ 2 = (a0 - b0) ^ 2 + (a1 - b1) ^ 2 := by
  subst ha0 ha1 hb0 hb1
  linear_combination ((a0 - b0) ^ 2 + (a1 - b1) ^ 2) * hpq

/-- A rotation keeps distances. -/
theorem geo_rot_dist {p q t0 t1 : ℝ} (hpq : p ^ 2 + q ^ 2 = 1) {x x' y y' : Pt}
    (hx : geo_Rot p q t0 t1 x x') (hy : geo_Rot p q t0 t1 y y') : dist x' y' = dist x y := by
  rw [geo_dist_eq_iff]
  exact geo_rot_dist_real hpq hx.1 hx.2 hy.1 hy.2

theorem geo_rot_ext_real {p q t0 t1 a0 a1 a0' a1' b0 b1 b0' b1' z0 z1 w0 w1 : ℝ}
    (hpq : p ^ 2 + q ^ 2 = 1)
    (ha0 : a0' = p * a0 - q * a1 + t0) (ha1 : a1' = q * a0 + p * a1 + t1)
    (hb0 : b0' = p * b0 - q * b1 + t0) (hb1 : b1' = q * b0 + p * b1 + t1)
    (h1 : (w0 - a0') ^ 2 + (w1 - a1') ^ 2 = (z0 - a0) ^ 2 + (z1 - a1) ^ 2)
    (h2 : (w0 - b0') ^ 2 + (w1 - b1') ^ 2 = (z0 - b0) ^ 2 + (z1 - b1) ^ 2)
    (hs : 0 < (b0 - a0) * (z1 - a1) - (b1 - a1) * (z0 - a0))
    (hs' : 0 < (b0' - a0') * (w1 - a1') - (b1' - a1') * (w0 - a0')) :
    w0 = p * z0 - q * z1 + t0 ∧ w1 = q * z0 + p * z1 + t1 := by
  subst ha0 ha1 hb0 hb1
  refine geo_G_real (a0 := p * a0 - q * a1 + t0) (a1 := q * a0 + p * a1 + t1)
    (b0 := p * b0 - q * b1 + t0) (b1 := q * b0 + p * b1 + t1) ?_ ?_ hs' ?_
  · linear_combination h1 - ((z0 - a0) ^ 2 + (z1 - a1) ^ 2) * hpq
  · linear_combination h2 - ((z0 - b0) ^ 2 + (z1 - b1) ^ 2) * hpq
  · have e : (p * b0 - q * b1 + t0 - (p * a0 - q * a1 + t0)) *
          (q * z0 + p * z1 + t1 - (q * a0 + p * a1 + t1)) -
        (q * b0 + p * b1 + t1 - (q * a0 + p * a1 + t1)) *
          (p * z0 - q * z1 + t0 - (p * a0 - q * a1 + t0))
        = (b0 - a0) * (z1 - a1) - (b1 - a1) * (z0 - a0) := by
      linear_combination ((b0 - a0) * (z1 - a1) - (b1 - a1) * (z0 - a0)) * hpq
    rw [e]
    exact hs

/-- **The extension step** ((RR4) of E-45, (E) of E-87). A rotation maps `x0` to `x1` and `y0`
to `y1`. If `z'` has the distances from `x1`, `y1` that `z` has from `x0`, `y0`, and `z` lies
on the left of `x0 y0` and `z'` on the left of `x1 y1`, then the rotation maps `z` to `z'`. -/
theorem geo_rot_ext {p q t0 t1 : ℝ} (hpq : p ^ 2 + q ^ 2 = 1) {x0 x1 y0 y1 z z' : Pt}
    (hx : geo_Rot p q t0 t1 x0 x1) (hy : geo_Rot p q t0 t1 y0 y1)
    (h1 : dist z' x1 = dist z x0) (h2 : dist z' y1 = dist z y0)
    (hs : 0 < cross2 (y0 - x0) (z - x0)) (hs' : 0 < cross2 (y1 - x1) (z' - x1)) :
    geo_Rot p q t0 t1 z z' := by
  have h1' := (geo_dist_eq_iff _ _ _ _).mp h1
  have h2' := (geo_dist_eq_iff _ _ _ _).mp h2
  rw [geo_cross] at hs hs'
  exact geo_rot_ext_real hpq hx.1 hx.2 hy.1 hy.2 h1' h2' hs hs'

/-- Three points `A, B, C` in counterclockwise order with `|AB| = |BC|`: there is a rotation
with `A ↦ B ↦ C`, and its angle is strictly between `0` and `π`. -/
theorem geo_rot_three {A B C : Pt} (h : dist A B = dist B C)
    (hc : 0 < cross2 (B - A) (C - A)) :
    ∃ p q t0 t1 : ℝ, 0 < q ∧ p ^ 2 + q ^ 2 = 1 ∧ geo_Rot p q t0 t1 A B ∧
      geo_Rot p q t0 t1 B C := by
  have h' := (geo_dist_eq_iff _ _ _ _).mp h
  rw [geo_cross] at hc
  have hn : 0 < (B 0 - A 0) ^ 2 + (B 1 - A 1) ^ 2 := geo_sq_pos_of_cross hc
  obtain ⟨p, hp⟩ : ∃ p : ℝ, p * ((B 0 - A 0) ^ 2 + (B 1 - A 1) ^ 2)
      = (B 0 - A 0) * (C 0 - B 0) + (B 1 - A 1) * (C 1 - B 1) :=
    ⟨_, div_mul_cancel₀ _ hn.ne'⟩
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q * ((B 0 - A 0) ^ 2 + (B 1 - A 1) ^ 2)
      = (B 0 - A 0) * (C 1 - B 1) - (B 1 - A 1) * (C 0 - B 0) :=
    ⟨_, div_mul_cancel₀ _ hn.ne'⟩
  have hqpos : 0 < q := by
    by_contra hcon
    have h1 := mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hcon) hn.le
    have h2 : (B 0 - A 0) * (C 1 - B 1) - (B 1 - A 1) * (C 0 - B 0)
        = (B 0 - A 0) * (C 1 - A 1) - (B 1 - A 1) * (C 0 - A 0) := by ring
    linarith
  have hpq : p ^ 2 + q ^ 2 = 1 := by
    have k : ((B 0 - A 0) ^ 2 + (B 1 - A 1) ^ 2) ^ 2 * (p ^ 2 + q ^ 2 - 1) = 0 := by
      linear_combination
        (p * ((B 0 - A 0) ^ 2 + (B 1 - A 1) ^ 2)
          + ((B 0 - A 0) * (C 0 - B 0) + (B 1 - A 1) * (C 1 - B 1))) * hp
        + (q * ((B 0 - A 0) ^ 2 + (B 1 - A 1) ^ 2)
          + ((B 0 - A 0) * (C 1 - B 1) - (B 1 - A 1) * (C 0 - B 0))) * hq
        - ((B 0 - A 0) ^ 2 + (B 1 - A 1) ^ 2) * h'
    rcases mul_eq_zero.mp k with h1 | h1
    · have := pow_eq_zero_iff (two_ne_zero) |>.mp h1
      linarith
    · linarith
  refine ⟨p, q, B 0 - (p * A 0 - q * A 1), B 1 - (q * A 0 + p * A 1), hqpos, hpq, ⟨?_, ?_⟩,
    ⟨?_, ?_⟩⟩
  · ring
  · ring
  · have k : ((B 0 - A 0) ^ 2 + (B 1 - A 1) ^ 2) *
        (C 0 - (p * B 0 - q * B 1 + (B 0 - (p * A 0 - q * A 1)))) = 0 := by
      linear_combination (-(B 0 - A 0)) * hp + (B 1 - A 1) * hq
    rcases mul_eq_zero.mp k with h1 | h1
    · linarith
    · linarith
  · have k : ((B 0 - A 0) ^ 2 + (B 1 - A 1) ^ 2) *
        (C 1 - (q * B 0 + p * B 1 + (B 1 - (q * A 0 + p * A 1)))) = 0 := by
      linear_combination (-(B 0 - A 0)) * hq - (B 1 - A 1) * hp
    rcases mul_eq_zero.mp k with h1 | h1
    · linarith
    · linarith

/-- (RR1) with the rotation as `geo_Rot`. -/
theorem geo_run_rot {w : ℕ → Pt} {a c : ℕ} (hac : a + 2 ≤ c)
    (hw : ∀ i j l, a ≤ i → i < j → j < l → l ≤ c → 0 < cross2 (w j - w i) (w l - w i))
    {s t : ℝ} (h1 : ∀ i, a ≤ i → i + 1 ≤ c → dist (w i) (w (i + 1)) = s)
    (h2 : ∀ i, a ≤ i → i + 2 ≤ c → dist (w i) (w (i + 2)) = t) :
    ∃ p q t0 t1 : ℝ, 0 < q ∧ p ^ 2 + q ^ 2 = 1 ∧
      ∀ i, a ≤ i → i + 1 ≤ c → geo_Rot p q t0 t1 (w i) (w (i + 1)) := by
  have hAB : dist (w a) (w (a + 1)) = dist (w (a + 1)) (w (a + 2)) := by
    rw [h1 a le_rfl (by omega)]
    exact (h1 (a + 1) (by omega) (by omega)).symm
  obtain ⟨p, q, t0, t1, hq, hpq, hR0, hR1⟩ :=
    geo_rot_three hAB (hw a (a + 1) (a + 2) le_rfl (by omega) (by omega) hac)
  refine ⟨p, q, t0, t1, hq, hpq, ?_⟩
  have key : ∀ i, a ≤ i → i + 2 ≤ c → geo_Rot p q t0 t1 (w i) (w (i + 1)) ∧
      geo_Rot p q t0 t1 (w (i + 1)) (w (i + 2)) := by
    intro i hi
    induction i, hi using Nat.le_induction with
    | base => intro _; exact ⟨hR0, hR1⟩
    | succ i hi ih =>
      intro hn
      obtain ⟨r0, r1⟩ := ih (by omega)
      refine ⟨r1, ?_⟩
      have e1 : dist (w (i + 3)) (w (i + 1)) = dist (w (i + 2)) (w i) := by
        rw [dist_comm (w (i + 3)) (w (i + 1)), dist_comm (w (i + 2)) (w i),
          h2 i hi (by omega)]
        exact h2 (i + 1) (by omega) (by omega)
      have e2 : dist (w (i + 3)) (w (i + 2)) = dist (w (i + 2)) (w (i + 1)) := by
        rw [dist_comm (w (i + 3)) (w (i + 2)), dist_comm (w (i + 2)) (w (i + 1)),
          h1 (i + 1) (by omega) (by omega)]
        exact h1 (i + 2) (by omega) (by omega)
      exact geo_rot_ext hpq r0 r1 e1 e2
        (hw i (i + 1) (i + 2) hi (by omega) (by omega) (by omega))
        (hw (i + 1) (i + 2) (i + 3) (by omega) (by omega) (by omega) (by omega))
  intro i hi hic
  by_cases h : i + 2 ≤ c
  · exact (key i hi h).1
  · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    exact (key j (by omega) (by omega)).2

/-- In a run, a chord and the chord one step further are equally long. -/
theorem geo_run_chord_shift {w : ℕ → Pt} {a c : ℕ} (hac : a + 2 ≤ c)
    (hw : ∀ i j l, a ≤ i → i < j → j < l → l ≤ c → 0 < cross2 (w j - w i) (w l - w i))
    {s t : ℝ} (h1 : ∀ i, a ≤ i → i + 1 ≤ c → dist (w i) (w (i + 1)) = s)
    (h2 : ∀ i, a ≤ i → i + 2 ≤ c → dist (w i) (w (i + 2)) = t)
    {i j : ℕ} (hi : a ≤ i) (hij : i ≤ j) (hj : j + 1 ≤ c) :
    dist (w (i + 1)) (w (j + 1)) = dist (w i) (w j) := by
  obtain ⟨p, q, t0, t1, _, hpq, hR⟩ := geo_run_rot hac hw h1 h2
  exact geo_rot_dist hpq (hR i hi (by omega)) (hR j (by omega) hj)

/-- **A part of (RR2).** In a run, two chords of the same span are equally long:
`|B_i B_j| = c(j - i)`. -/
theorem geo_run_chord_eq {w : ℕ → Pt} {a c : ℕ} (hac : a + 2 ≤ c)
    (hw : ∀ i j l, a ≤ i → i < j → j < l → l ≤ c → 0 < cross2 (w j - w i) (w l - w i))
    {s t : ℝ} (h1 : ∀ i, a ≤ i → i + 1 ≤ c → dist (w i) (w (i + 1)) = s)
    (h2 : ∀ i, a ≤ i → i + 2 ≤ c → dist (w i) (w (i + 2)) = t)
    {i j i' j' : ℕ} (hi : a ≤ i) (hij : i ≤ j) (hj : j ≤ c) (hi' : a ≤ i') (hij' : i' ≤ j')
    (hj' : j' ≤ c) (hspan : j - i = j' - i') : dist (w i) (w j) = dist (w i') (w j') := by
  have key : ∀ d i j, a ≤ i → i ≤ j → j + d ≤ c →
      dist (w (i + d)) (w (j + d)) = dist (w i) (w j) := by
    intro d
    induction d with
    | zero => intro i j _ _ _; rfl
    | succ d ih =>
      intro i j hi hij hj
      have h3 : dist (w (i + d + 1)) (w (j + d + 1)) = dist (w (i + d)) (w (j + d)) :=
        geo_run_chord_shift hac hw h1 h2 (by omega) (by omega) (by omega)
      exact h3.trans (ih i j hi hij (by omega))
  rcases le_total i i' with h | h
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    have hj'' : j' = j + d := by omega
    subst hj''
    exact (key d i j hi hij hj').symm
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    have hj'' : j = j' + d := by omega
    subst hj''
    exact key d i' j' hi' hij' hj

/-! ### B.4 Lemma X for a point `z` of the plane

The run is `Q_0 = w a, ..., Q_k = w c`. The point `z` need not be a vertex: of the hypothesis
that `Z, Q_0, ..., Q_k` occur in this order on the polygon, only `hside` is used: `z` lies on
the left of one directed side of the run. -/

/-- Lemma X (a) with the rotation of the run: it maps `z` to `w a`. -/
theorem geo_X_a_rot {w : ℕ → Pt} {a c : ℕ}
    (hw : ∀ i j l, a ≤ i → i < j → j < l → l ≤ c → 0 < cross2 (w j - w i) (w l - w i))
    {s t : ℝ} (h1 : ∀ i, a ≤ i → i + 1 ≤ c → dist (w i) (w (i + 1)) = s)
    (h2 : ∀ i, a ≤ i → i + 2 ≤ c → dist (w i) (w (i + 2)) = t)
    {b : ℕ} (hab : a ≤ b) (hbc : b + 2 ≤ c) {z : Pt}
    (hside : 0 < cross2 (w (b + 1) - w b) (z - w b))
    (hz1 : dist z (w b) = dist (w a) (w (b + 1)))
    (hz2 : dist z (w (b + 1)) = dist (w a) (w (b + 2))) :
    ∃ p q t0 t1 : ℝ, p ^ 2 + q ^ 2 = 1 ∧ geo_Rot p q t0 t1 z (w a) ∧
      ∀ i, a ≤ i → i + 1 ≤ c → geo_Rot p q t0 t1 (w i) (w (i + 1)) := by
  obtain ⟨p, q, t0, t1, _, hpq, hR⟩ := geo_run_rot (by omega) hw h1 h2
  refine ⟨p, q, t0, t1, hpq, ?_, hR⟩
  have hc : 0 < cross2 (w (b + 2) - w (b + 1)) (w a - w (b + 1)) := by
    rw [cross2_cyc]
    exact hw a (b + 1) (b + 2) le_rfl (by omega) (by omega) hbc
  exact geo_rot_ext hpq (hR b hab (by omega)) (hR (b + 1) (by omega) (by omega)) hz1.symm
    hz2.symm hside hc

/-- Lemma X (a') with the rotation of the run: it maps `w c` to `z`. -/
theorem geo_X_a'_rot {w : ℕ → Pt} {a c : ℕ}
    (hw : ∀ i j l, a ≤ i → i < j → j < l → l ≤ c → 0 < cross2 (w j - w i) (w l - w i))
    {s t : ℝ} (h1 : ∀ i, a ≤ i → i + 1 ≤ c → dist (w i) (w (i + 1)) = s)
    (h2 : ∀ i, a ≤ i → i + 2 ≤ c → dist (w i) (w (i + 2)) = t)
    {b : ℕ} (hab : a ≤ b) (hbc : b + 2 ≤ c) {z : Pt}
    (hside : 0 < cross2 (w (b + 2) - w (b + 1)) (z - w (b + 1)))
    (hz1 : dist z (w (b + 2)) = dist (w c) (w (b + 1)))
    (hz2 : dist z (w (b + 1)) = dist (w c) (w b)) :
    ∃ p q t0 t1 : ℝ, p ^ 2 + q ^ 2 = 1 ∧ geo_Rot p q t0 t1 (w c) z ∧
      ∀ i, a ≤ i → i + 1 ≤ c → geo_Rot p q t0 t1 (w i) (w (i + 1)) := by
  obtain ⟨p, q, t0, t1, _, hpq, hR⟩ := geo_run_rot (by omega) hw h1 h2
  refine ⟨p, q, t0, t1, hpq, ?_, hR⟩
  exact geo_rot_ext hpq (hR b hab (by omega)) (hR (b + 1) (by omega) (by omega)) hz2 hz1
    (hw b (b + 1) c hab (by omega) (by omega) le_rfl) hside

/-- **Lemma X (a).** `Q_i = w b`, `Q_{i+1} = w (b + 1)`, `Q_{i+2} = w (b + 2)`. -/
theorem geo_lemma_X_a {w : ℕ → Pt} {a c : ℕ}
    (hw : ∀ i j l, a ≤ i → i < j → j < l → l ≤ c → 0 < cross2 (w j - w i) (w l - w i))
    {s t : ℝ} (h1 : ∀ i, a ≤ i → i + 1 ≤ c → dist (w i) (w (i + 1)) = s)
    (h2 : ∀ i, a ≤ i → i + 2 ≤ c → dist (w i) (w (i + 2)) = t)
    {b : ℕ} (hab : a ≤ b) (hbc : b + 2 ≤ c) {z : Pt}
    (hside : 0 < cross2 (w (b + 1) - w b) (z - w b))
    (hz1 : dist z (w b) = dist (w a) (w (b + 1)))
    (hz2 : dist z (w (b + 1)) = dist (w a) (w (b + 2))) :
    dist z (w a) = s ∧ dist z (w (a + 1)) = t := by
  obtain ⟨p, q, t0, t1, hpq, hz, hR⟩ := geo_X_a_rot hw h1 h2 hab hbc hside hz1 hz2
  constructor
  · rw [← geo_rot_dist hpq hz (hR a le_rfl (by omega))]
    exact h1 a le_rfl (by omega)
  · rw [← geo_rot_dist hpq hz (hR (a + 1) (by omega) (by omega))]
    exact h2 a le_rfl (by omega)

/-- **Lemma X (a').** `Q_{i-2} = w b`, `Q_{i-1} = w (b + 1)`, `Q_i = w (b + 2)`. The conclusion
is `|Q_k Z'| = s` and `|Q_{k-1} Z'| = t`. -/
theorem geo_lemma_X_a' {w : ℕ → Pt} {a c : ℕ}
    (hw : ∀ i j l, a ≤ i → i < j → j < l → l ≤ c → 0 < cross2 (w j - w i) (w l - w i))
    {s t : ℝ} (h1 : ∀ i, a ≤ i → i + 1 ≤ c → dist (w i) (w (i + 1)) = s)
    (h2 : ∀ i, a ≤ i → i + 2 ≤ c → dist (w i) (w (i + 2)) = t)
    {b : ℕ} (hab : a ≤ b) (hbc : b + 2 ≤ c) {z : Pt}
    (hside : 0 < cross2 (w (b + 2) - w (b + 1)) (z - w (b + 1)))
    (hz1 : dist z (w (b + 2)) = dist (w c) (w (b + 1)))
    (hz2 : dist z (w (b + 1)) = dist (w c) (w b)) :
    dist (w c) z = s ∧ ∀ c', c' + 1 = c → dist (w c') z = t := by
  obtain ⟨p, q, t0, t1, hpq, hz, hR⟩ := geo_X_a'_rot hw h1 h2 hab hbc hside hz1 hz2
  obtain ⟨c1, rfl⟩ : ∃ c1, c = c1 + 1 := ⟨c - 1, by omega⟩
  constructor
  · rw [geo_rot_dist hpq (hR c1 (by omega) le_rfl) hz]
    exact h1 c1 (by omega) le_rfl
  · intro c' hc'
    obtain ⟨c2, rfl⟩ : ∃ c2, c' = c2 + 1 := ⟨c' - 1, by omega⟩
    have e : c1 + 1 = c2 + 2 := by omega
    rw [geo_rot_dist hpq (hR c2 (by omega) (by omega)) hz, e]
    exact h2 c2 (by omega) (by omega)

/-- **Lemma X (b).** The run is `w a, ..., w (b + 3)` with `a ≤ b`, so `k ≥ 3`, and
`Q_{k-3} = w b`, `Q_{k-2} = w (b + 1)`, `Q_{k-1} = w (b + 2)`, `Q_k = w (b + 3)`. -/
theorem geo_lemma_X_b {w : ℕ → Pt} {a b : ℕ} (hab : a ≤ b)
    (hw : ∀ i j l, a ≤ i → i < j → j < l → l ≤ b + 3 → 0 < cross2 (w j - w i) (w l - w i))
    {s t : ℝ} (h1 : ∀ i, a ≤ i → i + 1 ≤ b + 3 → dist (w i) (w (i + 1)) = s)
    (h2 : ∀ i, a ≤ i → i + 2 ≤ b + 3 → dist (w i) (w (i + 2)) = t) {z : Pt}
    (hside : 0 < cross2 (w (b + 2) - w (b + 1)) (z - w (b + 1)))
    (hz1 : dist z (w (b + 2)) = dist (w a) (w (b + 3)))
    (hz2 : dist z (w (b + 1)) = dist (w a) (w (b + 2)) ∨
      dist z (w (b + 1)) = dist (w a) (w (b + 3)))
    (hz3 : dist z (w b) ≠ dist z (w (b + 3))) :
    dist z (w a) = s ∧ dist z (w (a + 1)) = t := by
  rcases hz2 with hz2 | hz2
  · exact geo_lemma_X_a hw h1 h2 (b := b + 1) (by omega) (by omega) hside hz2 hz1
  · exfalso
    apply hz3
    have h0 : 0 < cross2 (w (b + 2) - w (b + 1)) (w b - w (b + 1)) := by
      rw [cross2_cyc]
      exact hw b (b + 1) (b + 2) hab (by omega) (by omega) (by omega)
    have h3 := hw (b + 1) (b + 2) (b + 3) (by omega) (by omega) (by omega) le_rfl
    have hs : dist (w b) (w (b + 1)) = dist (w (b + 2)) (w (b + 3)) := by
      rw [h1 b hab (by omega)]
      exact (h1 (b + 2) (by omega) (by omega)).symm
    have hd : dist (w b) (w (b + 2)) = dist (w (b + 1)) (w (b + 3)) := by
      rw [h2 b hab (by omega)]
      exact (h2 (b + 1) (by omega) (by omega)).symm
    exact geo_trapezoid_bisector h0 h3 hs hd (hz2.trans hz1.symm)

/-- **Lemma X (b').** The run is `w a, ..., w c` with `a + 3 ≤ c`. The number `c(k - 1)` of the
text is written `|Q_1 Q_k| = dist (w (a + 1)) (w c)`, which is the same number in a run. -/
theorem geo_lemma_X_b' {w : ℕ → Pt} {a c : ℕ} (hac : a + 3 ≤ c)
    (hw : ∀ i j l, a ≤ i → i < j → j < l → l ≤ c → 0 < cross2 (w j - w i) (w l - w i))
    {s t : ℝ} (h1 : ∀ i, a ≤ i → i + 1 ≤ c → dist (w i) (w (i + 1)) = s)
    (h2 : ∀ i, a ≤ i → i + 2 ≤ c → dist (w i) (w (i + 2)) = t) {z : Pt}
    (hside : 0 < cross2 (w (a + 2) - w (a + 1)) (z - w (a + 1)))
    (hz1 : dist z (w (a + 1)) = dist (w a) (w c))
    (hz2 : dist z (w (a + 2)) = dist (w (a + 1)) (w c) ∨
      dist z (w (a + 2)) = dist (w a) (w c))
    (hz3 : dist z (w (a + 3)) ≠ dist z (w a)) :
    dist (w c) z = s ∧ ∀ c', c' + 1 = c → dist (w c') z = t := by
  rcases hz2 with hz2 | hz2
  · exact geo_lemma_X_a' hw h1 h2 (b := a) le_rfl (by omega) hside
      (hz2.trans (dist_comm _ _)) (hz1.trans (dist_comm _ _))
  · exfalso
    apply hz3
    have h0 : 0 < cross2 (w (a + 2) - w (a + 1)) (w a - w (a + 1)) := by
      rw [cross2_cyc]
      exact hw a (a + 1) (a + 2) le_rfl (by omega) (by omega) (by omega)
    have h3 := hw (a + 1) (a + 2) (a + 3) (by omega) (by omega) (by omega) hac
    have hs : dist (w a) (w (a + 1)) = dist (w (a + 2)) (w (a + 3)) := by
      rw [h1 a le_rfl (by omega)]
      exact (h1 (a + 2) (by omega) (by omega)).symm
    have hd : dist (w a) (w (a + 2)) = dist (w (a + 1)) (w (a + 3)) := by
      rw [h2 a le_rfl (by omega)]
      exact (h2 (a + 1) (by omega) (by omega)).symm
    exact (geo_trapezoid_bisector h0 h3 hs hd (hz1.trans hz2.symm)).symm

/-! ### B.5 Lemma X as in the text: `Z` is a point `w z` of the convex chain -/

/-- **Lemma X (b)**, `Z = w z` before the run `w a, ..., w (b + 3)`. -/
theorem geo_lemma_X_b_left {w : ℕ → Pt} {z a b : ℕ} (hza : z < a) (hab : a ≤ b)
    (hw : ∀ i j l, z ≤ i → i < j → j < l → l ≤ b + 3 → 0 < cross2 (w j - w i) (w l - w i))
    {s t : ℝ} (h1 : ∀ i, a ≤ i → i + 1 ≤ b + 3 → dist (w i) (w (i + 1)) = s)
    (h2 : ∀ i, a ≤ i → i + 2 ≤ b + 3 → dist (w i) (w (i + 2)) = t)
    (hz1 : dist (w z) (w (b + 2)) = dist (w a) (w (b + 3)))
    (hz2 : dist (w z) (w (b + 1)) = dist (w a) (w (b + 2)) ∨
      dist (w z) (w (b + 1)) = dist (w a) (w (b + 3)))
    (hz3 : dist (w z) (w b) ≠ dist (w z) (w (b + 3))) :
    dist (w z) (w a) = s ∧ dist (w z) (w (a + 1)) = t := by
  refine geo_lemma_X_b hab (fun i j l hi hij hjl hl => hw i j l (by omega) hij hjl hl) h1 h2
    ?_ hz1 hz2 hz3
  rw [cross2_cyc]
  exact hw z (b + 1) (b + 2) le_rfl (by omega) (by omega) (by omega)

/-- **Lemma X (b')**, `Z' = w z` after the run `w a, ..., w c`, `a + 3 ≤ c < z`. -/
theorem geo_lemma_X_b_right {w : ℕ → Pt} {a c z : ℕ} (hac : a + 3 ≤ c) (hcz : c < z)
    (hw : ∀ i j l, a ≤ i → i < j → j < l → l ≤ z → 0 < cross2 (w j - w i) (w l - w i))
    {s t : ℝ} (h1 : ∀ i, a ≤ i → i + 1 ≤ c → dist (w i) (w (i + 1)) = s)
    (h2 : ∀ i, a ≤ i → i + 2 ≤ c → dist (w i) (w (i + 2)) = t)
    (hz1 : dist (w z) (w (a + 1)) = dist (w a) (w c))
    (hz2 : dist (w z) (w (a + 2)) = dist (w (a + 1)) (w c) ∨
      dist (w z) (w (a + 2)) = dist (w a) (w c))
    (hz3 : dist (w z) (w (a + 3)) ≠ dist (w z) (w a)) :
    dist (w c) (w z) = s ∧ ∀ c', c' + 1 = c → dist (w c') (w z) = t :=
  geo_lemma_X_b' hac (fun i j l hi hij hjl hl => hw i j l hi hij hjl (by omega)) h1 h2
    (hw (a + 1) (a + 2) z (by omega) (by omega) (by omega) le_rfl) hz1 hz2 hz3

/-! ### B.6 Proposition R

The proof is that of the text: the windows `T_a = W_a, ..., W_{L-a}` are runs, from the middle
outwards. `geo_RHyp L w e` collects the hypotheses for the window `w 0, ..., w L`; a pair
`(x, y)` comes with its span `j = y - x`, and the excepted pair `(0, L)` is the pair of span
`L`. The order `e'_1 < e'_2 < ...` of the numbers is not used in the proof. -/

/-- The hypotheses (R1) to (R4) of Proposition R for the window `w 0, ..., w L`. -/
structure geo_RHyp (L : ℕ) (w : ℕ → Pt) (e : ℕ → ℝ) : Prop where
  hw : ∀ i j l, i < j → j < l → l ≤ L → 0 < cross2 (w j - w i) (w l - w i)
  R1 : ∀ x y j, x + j = y → 1 ≤ j → y ≤ L → j < L → L ≤ x + y + 2 → x + y ≤ L + 2 →
    dist (w x) (w y) = e j
  R2 : ∀ x y j, x + j = y → 1 ≤ j → y ≤ L → j < L → e j ≤ dist (w x) (w y)
  R3a : ∀ x z y, x < z → z < y → x + y + 1 = L → dist (w x) (w z) < dist (w x) (w y)
  R3b : ∀ x z y, x < z → z < y → y ≤ L → x + y = L + 1 → dist (w z) (w y) < dist (w x) (w y)
  R4a : ∀ x y, x < y → y ≤ L → e 1 ≤ dist (w x) (w y)
  R4b : ∀ x y j, x < y → y ≤ L → 1 ≤ j → j + 2 ≤ L → e j < dist (w x) (w y) →
    e (j + 1) ≤ dist (w x) (w y)

/-- Start of the proof, `L = 2 a + 3` odd: the four middle points `w a, ..., w (a + 3)`. -/
theorem geo_R_start_odd {L : ℕ} {w : ℕ → Pt} {e : ℕ → ℝ} (H : geo_RHyp L w e) {a : ℕ}
    (hL : 2 * a + 3 = L) :
    (∀ i, a ≤ i → i + 1 ≤ a + 3 → dist (w i) (w (i + 1)) = e 1) ∧
    (∀ i, a ≤ i → i + 2 ≤ a + 3 → dist (w i) (w (i + 2)) = e 2) :=
  ⟨fun i hi hic => H.R1 i (i + 1) 1 rfl le_rfl (by omega) (by omega) (by omega) (by omega),
    fun i hi hic =>
      H.R1 i (i + 2) 2 rfl (by omega) (by omega) (by omega) (by omega) (by omega)⟩

/-- Start of the proof, `L = 2 a + 4` even: the five middle points `w a, ..., w (a + 4)`, with
Lemma V in its strong form. -/
theorem geo_R_start_even {L : ℕ} {w : ℕ → Pt} {e : ℕ → ℝ} (H : geo_RHyp L w e) {a : ℕ}
    (hL : 2 * a + 4 = L) :
    (∀ i, a ≤ i → i + 1 ≤ a + 4 → dist (w i) (w (i + 1)) = e 1) ∧
    (∀ i, a ≤ i → i + 2 ≤ a + 4 → dist (w i) (w (i + 2)) = e 2) := by
  have s1 : dist (w (a + 1)) (w (a + 2)) = e 1 :=
    H.R1 (a + 1) (a + 2) 1 (by omega) le_rfl (by omega) (by omega) (by omega) (by omega)
  have s2 : dist (w (a + 2)) (w (a + 3)) = e 1 :=
    H.R1 (a + 2) (a + 3) 1 (by omega) le_rfl (by omega) (by omega) (by omega) (by omega)
  have t0 : dist (w a) (w (a + 2)) = e 2 :=
    H.R1 a (a + 2) 2 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have t1 : dist (w (a + 1)) (w (a + 3)) = e 2 :=
    H.R1 (a + 1) (a + 3) 2 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have t2 : dist (w (a + 2)) (w (a + 4)) = e 2 :=
    H.R1 (a + 2) (a + 4) 2 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have u0 : dist (w a) (w (a + 3)) = e 3 :=
    H.R1 a (a + 3) 3 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have u1 : dist (w (a + 1)) (w (a + 4)) = e 3 :=
    H.R1 (a + 1) (a + 4) 3 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  obtain ⟨v1, v2⟩ := geo_lemma_V (w := w) (i0 := a) (i1 := a + 1) (i2 := a + 2) (i3 := a + 3)
    (i4 := a + 4) (by omega) (by omega) (by omega) (by omega)
    (fun i j l _ hij hjl hl => H.hw i j l hij hjl (by omega)) (s1.trans s2.symm)
    (t0.trans ((dist_comm _ _).trans t2).symm) (u0.trans ((dist_comm _ _).trans u1).symm)
  have d3 : dist (w a) (w (a + 1)) < e 3 := by
    have h := H.R3a a (a + 1) (a + 3) (by omega) (by omega) (by omega)
    rwa [u0] at h
  have d1 : e 1 ≤ dist (w a) (w (a + 1)) := H.R4a a (a + 1) (by omega) (by omega)
  have s0 : dist (w a) (w (a + 1)) = e 1 := by
    rcases eq_or_lt_of_le d1 with h | h
    · exact h.symm
    · exfalso
      have d2 : e 2 ≤ dist (w a) (w (a + 1)) :=
        H.R4b a (a + 1) 1 (by omega) (by omega) le_rfl (by omega) h
      rcases eq_or_lt_of_le d2 with h' | h'
      · have h5 := v2 (h'.symm.trans t0.symm)
        rw [s1] at h5
        have h6 := H.R4a a (a + 4) (by omega) (by omega)
        linarith
      · have d4 : e 3 ≤ dist (w a) (w (a + 1)) :=
          H.R4b a (a + 1) 2 (by omega) (by omega) (by omega) (by omega) h'
        linarith
  have s3 : dist (w (a + 3)) (w (a + 4)) = e 1 := (dist_comm _ _).trans (v1.symm.trans s0)
  constructor
  · intro i hi hic
    have hcases : i = a ∨ i = a + 1 ∨ i = a + 2 ∨ i = a + 3 := by omega
    rcases hcases with rfl | rfl | rfl | rfl
    · exact s0
    · exact s1
    · exact s2
    · exact s3
  · intro i hi hic
    have hcases : i = a ∨ i = a + 1 ∨ i = a + 2 := by omega
    rcases hcases with rfl | rfl | rfl
    · exact t0
    · exact t1
    · exact t2

/-- The step of the proof, with `L = 2 a + n + 5`: if the window `w (a + 1), ..., w (a + n + 4)`
is a run, so is the window `w a, ..., w (a + n + 5)`. This is Lemma X (b) for `Z = w a` and
Lemma X (b') for `Z' = w (a + n + 5)`. -/
theorem geo_R_step {L : ℕ} {w : ℕ → Pt} {e : ℕ → ℝ} (H : geo_RHyp L w e) {a n : ℕ}
    (hL : 2 * a + n + 5 = L)
    (hs : ∀ i, a + 1 ≤ i → i + 1 ≤ a + n + 4 → dist (w i) (w (i + 1)) = e 1)
    (ht : ∀ i, a + 1 ≤ i → i + 2 ≤ a + n + 4 → dist (w i) (w (i + 2)) = e 2) :
    (∀ i, a ≤ i → i + 1 ≤ a + n + 5 → dist (w i) (w (i + 1)) = e 1) ∧
    (∀ i, a ≤ i → i + 2 ≤ a + n + 5 → dist (w i) (w (i + 2)) = e 2) := by
  have c0 : dist (w (a + 1)) (w (a + n + 4)) = e (n + 3) :=
    H.R1 (a + 1) (a + n + 4) (n + 3) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega)
  have c1 : dist (w (a + 1)) (w (a + n + 3)) = e (n + 2) :=
    H.R1 (a + 1) (a + n + 3) (n + 2) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega)
  have c2 : dist (w (a + 2)) (w (a + n + 4)) = e (n + 2) :=
    H.R1 (a + 2) (a + n + 4) (n + 2) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega)
  have z1 : dist (w a) (w (a + n + 3)) = e (n + 3) :=
    H.R1 a (a + n + 3) (n + 3) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega)
  have z2 : dist (w a) (w (a + n + 4)) = e (n + 4) :=
    H.R1 a (a + n + 4) (n + 4) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega)
  have z3 : e (n + 2) ≤ dist (w a) (w (a + n + 2)) :=
    H.R2 a (a + n + 2) (n + 2) (by omega) (by omega) (by omega) (by omega)
  have z4 : dist (w a) (w (a + n + 2)) < e (n + 4) := by
    have h := H.R3a a (a + n + 2) (a + n + 4) (by omega) (by omega) (by omega)
    rwa [z2] at h
  have z5 : dist (w a) (w (a + n + 1)) < dist (w a) (w (a + n + 4)) :=
    H.R3a a (a + n + 1) (a + n + 4) (by omega) (by omega) (by omega)
  have zalt : dist (w a) (w (a + n + 2)) = e (n + 2) ∨
      dist (w a) (w (a + n + 2)) = e (n + 3) := by
    rcases eq_or_lt_of_le z3 with h | h
    · exact Or.inl h.symm
    · have h3 : e (n + 3) ≤ dist (w a) (w (a + n + 2)) :=
        H.R4b a (a + n + 2) (n + 2) (by omega) (by omega) (by omega) (by omega) h
      rcases eq_or_lt_of_le h3 with h' | h'
      · exact Or.inr h'.symm
      · have h4 : e (n + 4) ≤ dist (w a) (w (a + n + 2)) :=
          H.R4b a (a + n + 2) (n + 3) (by omega) (by omega) (by omega) (by omega) h'
        linarith
  obtain ⟨f1, f2⟩ := geo_lemma_X_b_left (w := w) (z := a) (a := a + 1) (b := a + n + 1)
    (s := e 1) (t := e 2) (by omega) (by omega)
    (fun i j l _ hij hjl hl => H.hw i j l hij hjl (by omega))
    (fun i hi hic => hs i hi (by omega)) (fun i hi hic => ht i hi (by omega))
    (z1.trans c0.symm) (zalt.imp (fun h => h.trans c1.symm) (fun h => h.trans c0.symm))
    (ne_of_lt z5)
  have y1 : dist (w (a + 2)) (w (a + n + 5)) = e (n + 3) :=
    H.R1 (a + 2) (a + n + 5) (n + 3) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega)
  have y2 : dist (w (a + 1)) (w (a + n + 5)) = e (n + 4) :=
    H.R1 (a + 1) (a + n + 5) (n + 4) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega)
  have y3 : e (n + 2) ≤ dist (w (a + 3)) (w (a + n + 5)) :=
    H.R2 (a + 3) (a + n + 5) (n + 2) (by omega) (by omega) (by omega) (by omega)
  have y4 : dist (w (a + 3)) (w (a + n + 5)) < e (n + 4) := by
    have h := H.R3b (a + 1) (a + 3) (a + n + 5) (by omega) (by omega) (by omega) (by omega)
    rwa [y2] at h
  have y5 : dist (w (a + 4)) (w (a + n + 5)) < dist (w (a + 1)) (w (a + n + 5)) :=
    H.R3b (a + 1) (a + 4) (a + n + 5) (by omega) (by omega) (by omega) (by omega)
  have yalt : dist (w (a + 3)) (w (a + n + 5)) = e (n + 2) ∨
      dist (w (a + 3)) (w (a + n + 5)) = e (n + 3) := by
    rcases eq_or_lt_of_le y3 with h | h
    · exact Or.inl h.symm
    · have h3 : e (n + 3) ≤ dist (w (a + 3)) (w (a + n + 5)) :=
        H.R4b (a + 3) (a + n + 5) (n + 2) (by omega) (by omega) (by omega) (by omega) h
      rcases eq_or_lt_of_le h3 with h' | h'
      · exact Or.inr h'.symm
      · have h4 : e (n + 4) ≤ dist (w (a + 3)) (w (a + n + 5)) :=
          H.R4b (a + 3) (a + n + 5) (n + 3) (by omega) (by omega) (by omega) (by omega) h'
        linarith
  have hz3 : dist (w (a + n + 5)) (w (a + 4)) ≠ dist (w (a + n + 5)) (w (a + 1)) := by
    rw [dist_comm (w (a + n + 5)) (w (a + 4)), dist_comm (w (a + n + 5)) (w (a + 1))]
    exact ne_of_lt y5
  obtain ⟨g1, g2⟩ := geo_lemma_X_b_right (w := w) (a := a + 1) (c := a + n + 4)
    (z := a + n + 5) (s := e 1) (t := e 2) (by omega) (by omega)
    (fun i j l _ hij hjl hl => H.hw i j l hij hjl (by omega)) hs ht
    (((dist_comm _ _).trans y1).trans c0.symm)
    (yalt.imp (fun h => ((dist_comm _ _).trans h).trans c2.symm)
      (fun h => ((dist_comm _ _).trans h).trans c0.symm))
    hz3
  constructor
  · intro i hi hic
    have hcases : i = a ∨ (a + 1 ≤ i ∧ i + 1 ≤ a + n + 4) ∨ i = a + n + 4 := by omega
    rcases hcases with rfl | ⟨k1, k2⟩ | rfl
    · exact f1
    · exact hs i k1 k2
    · exact g1
  · intro i hi hic
    have hcases : i = a ∨ (a + 1 ≤ i ∧ i + 2 ≤ a + n + 4) ∨ i = a + n + 3 := by omega
    rcases hcases with rfl | ⟨k1, k2⟩ | rfl
    · exact f2
    · exact ht i k1 k2
    · exact g2 (a + n + 3) rfl

/-- Every window `w a, ..., w c` with `a + c = L` and at least four points is a run with side
`e 1` and chord of span 2 `e 2`. The number `d` counts the steps from the middle. -/
theorem geo_R_windows {L : ℕ} {w : ℕ → Pt} {e : ℕ → ℝ} (H : geo_RHyp L w e) :
    ∀ d a c, a + c = L → (c = a + 3 + 2 * d ∨ c = a + 4 + 2 * d) →
      (∀ i, a ≤ i → i + 1 ≤ c → dist (w i) (w (i + 1)) = e 1) ∧
      (∀ i, a ≤ i → i + 2 ≤ c → dist (w i) (w (i + 2)) = e 2) := by
  intro d
  induction d with
  | zero =>
    intro a c hL hc
    rcases hc with hc | hc
    · obtain ⟨k1, k2⟩ := geo_R_start_odd H (a := a) (by omega)
      exact ⟨fun i hi hic => k1 i hi (by omega), fun i hi hic => k2 i hi (by omega)⟩
    · obtain ⟨k1, k2⟩ := geo_R_start_even H (a := a) (by omega)
      exact ⟨fun i hi hic => k1 i hi (by omega), fun i hi hic => k2 i hi (by omega)⟩
  | succ d ih =>
    intro a c hL hc
    obtain ⟨n, hn⟩ : ∃ n, c = a + n + 5 := ⟨c - a - 5, by omega⟩
    obtain ⟨h1, h2⟩ := ih (a + 1) (a + n + 4) (by omega) (by omega)
    obtain ⟨k1, k2⟩ := geo_R_step H (a := a) (n := n) (by omega) h1 h2
    exact ⟨fun i hi hic => k1 i hi (by omega), fun i hi hic => k2 i hi (by omega)⟩

/-- Proposition R for the window `w 0, ..., w L`: every pair of span `j < L` has distance
`e j`. -/
theorem geo_R_all {L : ℕ} {w : ℕ → Pt} {e : ℕ → ℝ} (hL : 3 ≤ L) (H : geo_RHyp L w e) :
    ∀ x y j, x + j = y → 1 ≤ j → y ≤ L → j < L → dist (w x) (w y) = e j := by
  obtain ⟨hs, ht⟩ := geo_R_windows H ((L - 3) / 2) 0 L (by omega) (by omega)
  intro x y j hxy hj hy hjL
  have hmid : dist (w ((L - j) / 2)) (w ((L - j) / 2 + j)) = e j :=
    H.R1 ((L - j) / 2) ((L - j) / 2 + j) j rfl hj (by omega) hjL (by omega) (by omega)
  rw [← hmid]
  exact geo_run_chord_eq (a := 0) (c := L) (by omega)
    (fun i j l _ hij hjl hl => H.hw i j l hij hjl hl) hs ht (Nat.zero_le _) (by omega) hy
    (Nat.zero_le _) (by omega) (by omega) (by omega)

/-! ### B.7 From a polygon to a convex chain -/

/-! ### B.8 The three statements of `lean/E-101/GeoInterface.lean` (E-101, 29 Nov 2026, 11:07 UTC)

The texts after the colon are those of the definitions `E101.RunLemma`, `E101.ExtendFront`
and `E101.ExtendBack` of that file, copied without change (statements only), so that
`theorem t : E101.RunLemma := E51.geo_RunLemma` is accepted, and the same for the other two.
`geo_RunLemma` is Proposition R for the window `w 0, ..., w L`; `geo_ExtendFront` and
`geo_ExtendBack` are Lemma X (a) and (a') with the conclusion written for every chord. -/

/-- `E101.RunLemma`: Proposition R for the window `w 0, ..., w L`. The third hypothesis (the
order of the numbers `e j`) is not used in the proof. -/
theorem geo_RunLemma :
    ∀ (L : ℕ) (w : ℕ → EuclideanSpace ℝ (Fin 2)) (e : ℕ → ℝ), 3 ≤ L →
    (∀ i j k, i < j → j < k → k ≤ L →
      0 < (w j - w i) 0 * (w k - w i) 1 - (w j - w i) 1 * (w k - w i) 0) →
    (∀ j, 1 ≤ j → j + 2 ≤ L → e j < e (j + 1)) →
    (∀ x y, x < y → y ≤ L → ¬(x = 0 ∧ y = L) → L ≤ x + y + 2 → x + y ≤ L + 2 →
      dist (w x) (w y) = e (y - x)) →
    (∀ x y, x < y → y ≤ L → ¬(x = 0 ∧ y = L) → e (y - x) ≤ dist (w x) (w y)) →
    (∀ x z y, x < z → z < y → x + y + 1 = L → dist (w x) (w z) < dist (w x) (w y)) →
    (∀ x z y, x < z → z < y → y ≤ L → x + y = L + 1 → dist (w z) (w y) < dist (w x) (w y)) →
    (∀ x y, x < y → y ≤ L → e 1 ≤ dist (w x) (w y)) →
    (∀ x y j, x < y → y ≤ L → 1 ≤ j → j + 2 ≤ L → e j < dist (w x) (w y) →
      e (j + 1) ≤ dist (w x) (w y)) →
    ∀ x y, x < y → y ≤ L → ¬(x = 0 ∧ y = L) → dist (w x) (w y) = e (y - x) := by
  intro L w e hL hw _ R1 R2 R3a R3b R4a R4b x y hxy hy hne
  have H : geo_RHyp L w e :=
    { hw := fun i j l hij hjl hl => hw i j l hij hjl hl
      R1 := fun x y j hj h1 hyL hjL h2 h3 => by
        have h := R1 x y (by omega) hyL (by rintro ⟨h4, h5⟩; omega) h2 h3
        rwa [show y - x = j by omega] at h
      R2 := fun x y j hj h1 hyL hjL => by
        have h := R2 x y (by omega) hyL (by rintro ⟨h4, h5⟩; omega)
        rwa [show y - x = j by omega] at h
      R3a := R3a
      R3b := R3b
      R4a := R4a
      R4b := R4b }
  exact geo_R_all hL H x y (y - x) (by omega) (by omega) hy
    (by by_contra hcon; exact hne ⟨by omega, by omega⟩)

/-- `E101.ExtendFront`: Lemma X (a) for the run `w 1, ..., w (m + 1)` and the point `w 0`. -/
theorem geo_ExtendFront :
    ∀ (m i : ℕ) (w : ℕ → EuclideanSpace ℝ (Fin 2)) (s t : ℝ), i + 2 ≤ m →
    (∀ a b c, a < b → b < c → c ≤ m + 1 →
      0 < (w b - w a) 0 * (w c - w a) 1 - (w b - w a) 1 * (w c - w a) 0) →
    (∀ j, 1 ≤ j → j ≤ m → dist (w j) (w (j + 1)) = s) →
    (∀ j, 1 ≤ j → j + 1 ≤ m → dist (w j) (w (j + 2)) = t) →
    dist (w 0) (w (i + 1)) = dist (w 1) (w (i + 2)) →
    dist (w 0) (w (i + 2)) = dist (w 1) (w (i + 3)) →
    ∀ j, j + 1 ≤ m → dist (w 0) (w (j + 1)) = dist (w 1) (w (j + 2)) := by
  intro m i w s t him hw h1 h2 hz1 hz2 j hj
  have hw' : ∀ i j l, 1 ≤ i → i < j → j < l → l ≤ m + 1 →
      0 < cross2 (w j - w i) (w l - w i) :=
    fun i j l _ hij hjl hl => hw i j l hij hjl hl
  have hside : 0 < cross2 (w (i + 1 + 1) - w (i + 1)) (w 0 - w (i + 1)) := by
    rw [cross2_cyc]
    exact hw 0 (i + 1) (i + 1 + 1) (by omega) (by omega) (by omega)
  obtain ⟨p, q, t0, t1, hpq, hz, hR⟩ := geo_X_a_rot (a := 1) (c := m + 1) (b := i + 1) hw'
    (fun k hk _ => h1 k hk (by omega)) (fun k hk _ => h2 k hk (by omega)) (by omega) (by omega)
    hside hz1 hz2
  exact (geo_rot_dist hpq hz (hR (j + 1) (by omega) (by omega))).symm

/-- `E101.ExtendBack`: Lemma X (a') for the run `w 0, ..., w m` and the point `w (m + 1)`. -/
theorem geo_ExtendBack :
    ∀ (m i : ℕ) (w : ℕ → EuclideanSpace ℝ (Fin 2)) (s t : ℝ), i + 2 ≤ m →
    (∀ a b c, a < b → b < c → c ≤ m + 1 →
      0 < (w b - w a) 0 * (w c - w a) 1 - (w b - w a) 1 * (w c - w a) 0) →
    (∀ j, j + 1 ≤ m → dist (w j) (w (j + 1)) = s) →
    (∀ j, j + 2 ≤ m → dist (w j) (w (j + 2)) = t) →
    dist (w (i + 1)) (w (m + 1)) = dist (w i) (w m) →
    dist (w (i + 2)) (w (m + 1)) = dist (w (i + 1)) (w m) →
    ∀ j, j + 1 ≤ m → dist (w (j + 1)) (w (m + 1)) = dist (w j) (w m) := by
  intro m i w s t him hw h1 h2 hz1 hz2 j hj
  have hw' : ∀ i j l, 0 ≤ i → i < j → j < l → l ≤ m →
      0 < cross2 (w j - w i) (w l - w i) :=
    fun i j l _ hij hjl hl => hw i j l hij hjl (by omega)
  have hside : 0 < cross2 (w (i + 2) - w (i + 1)) (w (m + 1) - w (i + 1)) :=
    hw (i + 1) (i + 2) (m + 1) (by omega) (by omega) le_rfl
  obtain ⟨p, q, t0, t1, hpq, hz, hR⟩ := geo_X_a'_rot (a := 0) (c := m) (b := i) hw'
    (fun k _ hk => h1 k hk) (fun k _ hk => h2 k hk) (Nat.zero_le _) him hside
    ((dist_comm _ _).trans (hz2.trans (dist_comm _ _)))
    ((dist_comm _ _).trans (hz1.trans (dist_comm _ _)))
  exact geo_rot_dist hpq (hR j (Nat.zero_le _) hj) hz

end E51

/-!
# PART 8 (experiment E-133): Lemma 8, the vertices outside the cap

Written proof that is followed: `writeup/E-45-fishburn-even-case.md`, section 9 (Lemma 8) and the
derivation of statement M from Theorem B in section 10; `writeup/E-87-even-case-part-two.md`,
section 5, step (6), for the order of the far vertices.

Setting. `v` lists the `2 N ≥ 8` vertices of a strictly convex polygon counterclockwise, all
distances lie in a set `S` of at most `N` numbers, `v 0 v (N + 1)` is a longest chord, the `N + 1`
sides of the cap `v 0, ..., v (N + 1)` are equally long and its `N` chords of span 2 are equally
long.

Steps.
* `cap_polar`: the cap consists of `N + 2` consecutive vertices `G 0, ..., G (N + 1)` of a
  regular polygon with `2 N + 1` vertices, `G p = cpt c0 c1 ρ (θ + p φ)`, `(2 N + 1) φ = 2 π`
  (the arc lemmas of E-88 in PART 4, and `diameter_pair` of E-101).
* `far_on_polygon`: a vertex `X` outside the cap is one of the `G m` (steps (1) to (5) of the
  written proof). Step (1), `X` is not the centre, is the cross product `centre_cross`. Steps (2)
  to (4) are done in another way than in the text: `step_diff` shows that the sign of
  `|X G (p + 1)|² - |X G p|²` is the sign of `σ p = (X - c) × (cos, sin)(θ + (p + 1/2) φ)`,
  `three_term` and `two_zeros` show that the signs of `σ 0, ..., σ N` change at most once, and
  `count_lemma` concludes that two neighbouring distances `|X G i|`, `|X G (i + 1)|` are
  neighbours in `S`. The case of two equal neighbouring distances of the written step (4) does not
  come up. Step (5) is `E51.geo_two_dist_side` (PART 7).
* `polygon_order`, `gap_lemma`: the far vertices are in increasing position, so one position `g`
  is left out (the proof of Theorem B).
* `far_vertices_thm`: the conclusion of statement M (section 10 of the text).
-/

namespace E133

open E51 E71 E101

open scoped Classical

/-! ## 1. Points of a circle -/

/-- The point of the circle with centre `(c0, c1)` and radius `ρ` at the angle `ψ`. -/
noncomputable def cpt (c0 c1 ρ ψ : ℝ) : Pt :=
  WithLp.toLp 2 ![c0 + ρ * Real.cos ψ, c1 + ρ * Real.sin ψ]

theorem cpt_0 (c0 c1 ρ ψ : ℝ) : cpt c0 c1 ρ ψ 0 = c0 + ρ * Real.cos ψ := rfl

theorem cpt_1 (c0 c1 ρ ψ : ℝ) : cpt c0 c1 ρ ψ 1 = c1 + ρ * Real.sin ψ := rfl

theorem cpt_dist_sq (c0 c1 ρ ψ1 ψ2 : ℝ) :
    dist (cpt c0 c1 ρ ψ1) (cpt c0 c1 ρ ψ2) ^ 2 = ρ ^ 2 * (2 - 2 * Real.cos (ψ2 - ψ1)) := by
  rw [ec_dist_sq, cpt_0, cpt_1, cpt_0, cpt_1, Real.cos_sub]
  linear_combination ρ ^ 2 * Real.sin_sq_add_cos_sq ψ1 + ρ ^ 2 * Real.sin_sq_add_cos_sq ψ2

theorem cpt_dist (c0 c1 ρ ψ1 ψ2 : ℝ) :
    dist (cpt c0 c1 ρ ψ1) (cpt c0 c1 ρ ψ2)
      = Real.sqrt (ρ ^ 2 * (2 - 2 * Real.cos (ψ2 - ψ1))) := by
  rw [← cpt_dist_sq, Real.sqrt_sq dist_nonneg]

theorem cpt_periodic (c0 c1 ρ ψ : ℝ) : cpt c0 c1 ρ (ψ + 2 * Real.pi) = cpt c0 c1 ρ ψ := by
  apply pt_ext
  · rw [cpt_0, cpt_0, Real.cos_add_two_pi]
  · rw [cpt_1, cpt_1, Real.sin_add_two_pi]

/-- Twice the signed area of the triangle with vertices at the angles `ψ`, `ψ + 2B`,
`ψ + 2(A+B)` of the circle. -/
theorem cpt_cross (c0 c1 ρ ψ A B : ℝ) :
    cross2 (cpt c0 c1 ρ (ψ + 2 * B) - cpt c0 c1 ρ ψ)
        (cpt c0 c1 ρ (ψ + 2 * (A + B)) - cpt c0 c1 ρ ψ)
      = ρ ^ 2 * (4 * Real.sin A * Real.sin B * Real.sin (A + B)) := by
  simp only [cross2, PiLp.sub_apply, cpt_0, cpt_1]
  exact ec_cross_formula c0 c1 ρ ψ A B

/-- The difference of the squared distances from a point `(X0, X1)` to the points of the circle
at the angles `B + h` and `B - h`. -/
theorem step_diff (X0 X1 c0 c1 ρ B h : ℝ) :
    ((X0 - (c0 + ρ * Real.cos (B + h))) ^ 2 + (X1 - (c1 + ρ * Real.sin (B + h))) ^ 2)
      - ((X0 - (c0 + ρ * Real.cos (B - h))) ^ 2 + (X1 - (c1 + ρ * Real.sin (B - h))) ^ 2)
      = 4 * ρ * Real.sin h * ((X0 - c0) * Real.sin B - (X1 - c1) * Real.cos B) := by
  rw [Real.cos_add, Real.sin_add, Real.cos_sub, Real.sin_sub]
  ring

theorem three_term (x0 x1 A u w : ℝ) :
    Real.sin (u + w) * (x0 * Real.sin A - x1 * Real.cos A)
      = Real.sin w * (x0 * Real.sin (A - u) - x1 * Real.cos (A - u))
        + Real.sin u * (x0 * Real.sin (A + w) - x1 * Real.cos (A + w)) := by
  rw [Real.sin_add, Real.sin_sub, Real.cos_sub, Real.sin_add, Real.cos_add]
  ring

theorem two_zeros {x0 x1 A u : ℝ} (hu : Real.sin u ≠ 0)
    (h1 : x0 * Real.sin A - x1 * Real.cos A = 0)
    (h2 : x0 * Real.sin (A + u) - x1 * Real.cos (A + u) = 0) : x0 = 0 ∧ x1 = 0 := by
  rw [Real.sin_add, Real.cos_add] at h2
  have h3 : Real.sin u * (x0 * Real.cos A + x1 * Real.sin A) = 0 := by
    linear_combination h2 - Real.cos u * h1
  have h4 : x0 * Real.cos A + x1 * Real.sin A = 0 := (mul_eq_zero.mp h3).resolve_left hu
  constructor
  · linear_combination Real.cos A * h4 + Real.sin A * h1 - x0 * Real.sin_sq_add_cos_sq A
  · linear_combination Real.sin A * h4 - Real.cos A * h1 - x1 * Real.sin_sq_add_cos_sq A

/-! ## 2. The cap in polar form -/

/-- **The cap in polar form** (the last sentence of Lemma 6 of E-45). If the `N + 1` sides of the
cap `v 0, ..., v (N + 1)` are equal and its `N` chords of span 2 are equal, the cap consists of
`N + 2` consecutive vertices of a regular `(2 N + 1)`-gon. -/
theorem cap_polar {N : ℕ} {v : ℕ → Pt} (hv : CcwPolygon (2 * N) v) (hN : 4 ≤ N)
    (S : Finset ℝ) (hS : ∀ i j, i < j → j < i + 2 * N → dist (v i) (v j) ∈ S)
    (hcard : S.card ≤ N) (hmax : ∀ i j, dist (v i) (v j) ≤ dist (v 0) (v (N + 1)))
    {s t : ℝ} (h1 : ∀ i, i ≤ N → dist (v i) (v (i + 1)) = s)
    (h2 : ∀ i, i + 1 ≤ N → dist (v i) (v (i + 2)) = t) :
    ∃ c0 c1 ρ θ φ : ℝ, 0 < ρ ∧ 0 < φ ∧ (2 * (N : ℝ) + 1) * φ = 2 * Real.pi ∧
      ∀ i : ℕ, i ≤ N + 1 → v i = cpt c0 c1 ρ (θ + i * φ) := by
  have hS' : ∀ i, i + 1 < N + 2 → (v (i + 1) 0 - v i 0) ^ 2 + (v (i + 1) 1 - v i 1) ^ 2
      = s ^ 2 := by
    intro i hi
    have h' := congrArg (fun r => r ^ 2) (h1 i (by omega))
    simp only [ec_dist_sq] at h'
    linear_combination h'
  have hD' : ∀ i, i + 2 < N + 2 → (v (i + 2) 0 - v i 0) ^ 2 + (v (i + 2) 1 - v i 1) ^ 2
      = t ^ 2 := by
    intro i hi
    have h' := congrArg (fun r => r ^ 2) (h2 i (by omega))
    simp only [ec_dist_sq] at h'
    linear_combination h'
  have hC' : ∀ i, i + 2 < N + 2 → 0 < (v (i + 1) 0 - v i 0) * (v (i + 2) 1 - v (i + 1) 1)
      - (v (i + 1) 1 - v i 1) * (v (i + 2) 0 - v (i + 1) 0) := by
    intro i hi
    have h := hv.ccw i (i + 1) (i + 2) (by omega) (by omega) (by omega)
    simp only [cross2, PiLp.sub_apply] at h
    linarith
  obtain ⟨p, q, hq, hpq, h01, hrot⟩ :=
    arc_real_rotation (fun i => v i 0) (fun i => v i 1) (m := N + 2) (by omega) hS' hD' hC'
  obtain ⟨c0, c1, ρ, hρ, h0, hrec⟩ :=
    arc_real_centre (fun i => v i 0) (fun i => v i 1) hq hpq h01 hrot
  obtain ⟨θ, φ, hφ0, hφπ, hform⟩ :=
    arc_real_angles (fun i => v i 0) (fun i => v i 1) hq hpq hρ h0 hrec
  have hform' : ∀ i : ℕ, i < N + 2 →
      v i 0 = c0 + ρ * Real.cos (θ + i * φ) ∧ v i 1 = c1 + ρ * Real.sin (θ + i * φ) := hform
  have hccw : ∀ j, 1 ≤ j → j + 1 < N + 2 →
      0 < (v j 0 - v 0 0) * (v (j + 1) 1 - v 0 1) - (v j 1 - v 0 1) * (v (j + 1) 0 - v 0 0) := by
    intro j hj1 hjn
    have h := hv.ccw 0 j (j + 1) (by omega) (by omega) (by omega)
    simp only [cross2, PiLp.sub_apply] at h
    exact h
  have hlt := arc_real_lt_pi (fun i => v i 0) (fun i => v i 1) hρ hφ0 hφπ hform hccw
  have hdp := (diameter_pair hv (by omega) S hS hcard (a := 0)
    (fun i j _ _ => by simpa using hmax i j)).1
  rw [Nat.zero_add] at hdp
  have hchord : ∀ w : ℕ, w < N + 2 → (v w 0 - v 0 0) ^ 2 + (v w 1 - v 0 1) ^ 2
      = ρ ^ 2 * (2 - 2 * Real.cos ((w : ℝ) * φ)) := by
    intro w hw
    have e0 := hform' 0 (by omega)
    have ew := hform' w hw
    simp only [Nat.cast_zero, zero_mul, add_zero] at e0
    rw [ew.1, ew.2, e0.1, e0.2]
    exact arc_chord_sq c0 c1 ρ θ ((w : ℝ) * φ)
  have hsq : dist (v 0) (v N) ^ 2 = dist (v 0) (v (N + 1)) ^ 2 := by rw [hdp]
  rw [ec_dist_sq, ec_dist_sq] at hsq
  have hcN := hchord N (by omega)
  have hcN1 := hchord (N + 1) (by omega)
  have hcos : Real.cos ((N : ℝ) * φ) = Real.cos (((N + 1 : ℕ) : ℝ) * φ) := by
    have h : ρ ^ 2 * (2 - 2 * Real.cos ((N : ℝ) * φ))
        = ρ ^ 2 * (2 - 2 * Real.cos (((N + 1 : ℕ) : ℝ) * φ)) := by
      rw [← hcN, ← hcN1]
      linear_combination hsq
    have h' := mul_left_cancel₀ (pow_ne_zero 2 hρ.ne') h
    linarith
  obtain ⟨hk0, hkπ⟩ := hlt N (by omega) (by omega)
  obtain ⟨hk0', hkπ'⟩ := hlt (N + 1) (by omega) (by omega)
  have hne : (N : ℝ) * φ / 2 ≠ ((N + 1 : ℕ) : ℝ) * φ / 2 := by
    intro h
    push_cast at h
    have : φ = 0 := by linarith
    exact hφ0.ne' this
  have hcos2 : Real.cos (2 * ((N : ℝ) * φ / 2))
      = Real.cos (2 * (((N + 1 : ℕ) : ℝ) * φ / 2)) := by
    have e1 : 2 * ((N : ℝ) * φ / 2) = (N : ℝ) * φ := by ring
    have e2 : 2 * (((N + 1 : ℕ) : ℝ) * φ / 2) = ((N + 1 : ℕ) : ℝ) * φ := by ring
    rw [e1, e2]
    exact hcos
  have hsumA := arc_angle_sum hk0 hkπ hk0' hkπ' hne hcos2
  have hclose : (2 * (N : ℝ) + 1) * φ = 2 * Real.pi := by
    push_cast at hsumA
    linear_combination 2 * hsumA
  refine ⟨c0, c1, ρ, θ, φ, hρ, hφ0, hclose, ?_⟩
  intro i hi
  obtain ⟨e0, e1⟩ := hform' i (by omega)
  exact pt_ext (by rw [cpt_0]; exact e0) (by rw [cpt_1]; exact e1)

/-! ## 3. The count -/

/-- **The count** (step (4) of Lemma 8 of E-45 and of E-87, in the form used here).
`r 0, ..., r (N + 1)` are natural numbers below `N`. The step from `r p` to `r (p + 1)` goes up
when `σ p > 0` and down when `σ p < 0`. Each `σ p'` is a combination with positive coefficients
of `σ p` and `σ p''` for `p < p' < p''`, and at most one `σ p` is zero. Then some step changes
`r` by exactly one. -/
theorem count_lemma {N : ℕ} (r : ℕ → ℕ) (σ : ℕ → ℝ)
    (hr : ∀ p, p ≤ N + 1 → r p < N)
    (hpos : ∀ p, p ≤ N → 0 < σ p → r p < r (p + 1))
    (hneg : ∀ p, p ≤ N → σ p < 0 → r (p + 1) < r p)
    (h3 : ∀ p p' p'', p < p' → p' < p'' → p'' ≤ N →
      ∃ κ lam μ : ℝ, 0 < κ ∧ 0 < lam ∧ 0 < μ ∧ κ * σ p' = lam * σ p + μ * σ p'')
    (hz : ∀ p p', p < p' → p' ≤ N → ¬(σ p = 0 ∧ σ p' = 0)) :
    ∃ i, i ≤ N ∧ (r (i + 1) = r i + 1 ∨ r i = r (i + 1) + 1) := by
  by_contra hno
  push Not at hno
  have up : ∀ p, p ≤ N → 0 < σ p → r p + 2 ≤ r (p + 1) := by
    intro p hp h
    have h1 := hpos p hp h
    have h2 := (hno p hp).1
    omega
  have dn : ∀ p, p ≤ N → σ p < 0 → r (p + 1) + 2 ≤ r p := by
    intro p hp h
    have h1 := hneg p hp h
    have h2 := (hno p hp).2
    omega
  have blockup : ∀ a n, a + n ≤ N + 1 → (∀ p, a ≤ p → p < a + n → 0 < σ p) →
      r a + 2 * n ≤ r (a + n) := by
    intro a n
    induction n with
    | zero => intro _ _; simp
    | succ n ih =>
      intro hn hall
      have h1 := ih (by omega) (fun p hp1 hp2 => hall p hp1 (by omega))
      have h2 := up (a + n) (by omega) (hall (a + n) (by omega) (by omega))
      have e : a + (n + 1) = a + n + 1 := by omega
      rw [e]
      omega
  have blockdn : ∀ a n, a + n ≤ N + 1 → (∀ p, a ≤ p → p < a + n → σ p < 0) →
      r (a + n) + 2 * n ≤ r a := by
    intro a n
    induction n with
    | zero => intro _ _; simp
    | succ n ih =>
      intro hn hall
      have h1 := ih (by omega) (fun p hp1 hp2 => hall p hp1 (by omega))
      have h2 := dn (a + n) (by omega) (hall (a + n) (by omega) (by omega))
      have e : a + (n + 1) = a + n + 1 := by omega
      rw [e]
      omega
  obtain ⟨h, hh1, hh2⟩ : ∃ h, N ≤ 2 * h ∧ 2 * h ≤ N + 1 := ⟨(N + 1) / 2, by omega, by omega⟩
  obtain ⟨n2, hn2⟩ : ∃ n2, h + n2 = N + 1 := ⟨N + 1 - h, by omega⟩
  by_cases c1 : ∀ p, p < h → 0 < σ p
  · have h1 := blockup 0 h (by omega) (fun p _ hp => c1 p (by omega))
    have h2 := hr (0 + h) (by omega)
    omega
  by_cases c2 : ∀ p, p < h → σ p < 0
  · have h1 := blockdn 0 h (by omega) (fun p _ hp => c2 p (by omega))
    have h2 := hr 0 (by omega)
    omega
  push Not at c1 c2
  obtain ⟨p1, hp1, hσ1⟩ := c1
  obtain ⟨p2, hp2, hσ2⟩ := c2
  have hside : (∀ q, h ≤ q → q ≤ N → 0 < σ q) ∨ (∀ q, h ≤ q → q ≤ N → σ q < 0) := by
    rcases lt_trichotomy p1 p2 with hlt | heq | hgt
    · left
      intro q hq1 hq2
      obtain ⟨κ, lam, μ, hκ, hlam, hμ, e⟩ := h3 p1 p2 q hlt (by omega) hq2
      by_contra hneg'
      push Not at hneg'
      have a1 : 0 ≤ κ * σ p2 := mul_nonneg hκ.le hσ2
      have a2 : 0 ≤ lam * (-(σ p1)) := mul_nonneg hlam.le (by linarith)
      have a3 : 0 ≤ μ * (-(σ q)) := mul_nonneg hμ.le (by linarith)
      have z1 : κ * σ p2 = 0 := by linarith
      have z2 : lam * σ p1 = 0 := by linarith
      have y1 : σ p2 = 0 := (mul_eq_zero.mp z1).resolve_left hκ.ne'
      have y2 : σ p1 = 0 := (mul_eq_zero.mp z2).resolve_left hlam.ne'
      exact hz p1 p2 hlt (by omega) ⟨y2, y1⟩
    · subst heq
      have hz1 : σ p1 = 0 := le_antisymm hσ1 hσ2
      have hNne : σ N ≠ 0 := fun hN0 => hz p1 N (by omega) le_rfl ⟨hz1, hN0⟩
      rcases lt_or_gt_of_ne hNne with hNneg | hNpos
      · right
        intro q hq1 hq2
        rcases Nat.lt_or_ge q N with hqN | hqN
        · obtain ⟨κ, lam, μ, hκ, hlam, hμ, e⟩ := h3 p1 q N (by omega) hqN le_rfl
          rw [hz1, mul_zero, zero_add] at e
          have a1 : μ * σ N < 0 := mul_neg_of_pos_of_neg hμ hNneg
          by_contra hge
          push Not at hge
          have a2 : 0 ≤ κ * σ q := mul_nonneg hκ.le hge
          linarith
        · have e : q = N := by omega
          rw [e]
          exact hNneg
      · left
        intro q hq1 hq2
        rcases Nat.lt_or_ge q N with hqN | hqN
        · obtain ⟨κ, lam, μ, hκ, hlam, hμ, e⟩ := h3 p1 q N (by omega) hqN le_rfl
          rw [hz1, mul_zero, zero_add] at e
          have a1 : 0 < μ * σ N := mul_pos hμ hNpos
          by_contra hle
          push Not at hle
          have a2 : 0 ≤ κ * (-(σ q)) := mul_nonneg hκ.le (by linarith)
          linarith
        · have e : q = N := by omega
          rw [e]
          exact hNpos
    · right
      intro q hq1 hq2
      obtain ⟨κ, lam, μ, hκ, hlam, hμ, e⟩ := h3 p2 p1 q hgt (by omega) hq2
      by_contra hpos'
      push Not at hpos'
      have a1 : 0 ≤ κ * (-(σ p1)) := mul_nonneg hκ.le (by linarith)
      have a2 : 0 ≤ lam * σ p2 := mul_nonneg hlam.le hσ2
      have a3 : 0 ≤ μ * σ q := mul_nonneg hμ.le hpos'
      have z1 : κ * σ p1 = 0 := by linarith
      have z2 : lam * σ p2 = 0 := by linarith
      have y1 : σ p1 = 0 := (mul_eq_zero.mp z1).resolve_left hκ.ne'
      have y2 : σ p2 = 0 := (mul_eq_zero.mp z2).resolve_left hlam.ne'
      exact hz p2 p1 hgt (by omega) ⟨y2, y1⟩
  rcases hside with hall | hall
  · have h1 := blockup h n2 (by omega) (fun p hp1 hp2 => hall p hp1 (by omega))
    rw [hn2] at h1
    have h2 := hr (N + 1) le_rfl
    omega
  · have h1 := blockdn h n2 (by omega) (fun p hp1 hp2 => hall p hp1 (by omega))
    rw [hn2] at h1
    have h2 := hr h (by omega)
    omega

/-! ## 4. Chords of the circle -/

/-- The length of the chord of the circle of radius `ρ` with the angle `α` at the centre. -/
noncomputable def chd (ρ α : ℝ) : ℝ := Real.sqrt (ρ ^ 2 * (2 - 2 * Real.cos α))

theorem cpt_dist_chd (c0 c1 ρ ψ1 ψ2 : ℝ) :
    dist (cpt c0 c1 ρ ψ1) (cpt c0 c1 ρ ψ2) = chd ρ (ψ2 - ψ1) := cpt_dist c0 c1 ρ ψ1 ψ2

theorem chd_two_pi_sub (ρ α : ℝ) : chd ρ (2 * Real.pi - α) = chd ρ α := by
  unfold chd
  rw [Real.cos_two_pi_sub]

theorem chd_lt {ρ α β : ℝ} (hρ : 0 < ρ) (h0 : 0 ≤ α) (hlt : α < β) (hπ : β ≤ Real.pi) :
    chd ρ α < chd ρ β := by
  unfold chd
  have hcos : Real.cos β < Real.cos α :=
    Real.strictAntiOn_cos ⟨h0, by linarith⟩ ⟨by linarith, hπ⟩ hlt
  have hρ2 : 0 < ρ ^ 2 := by positivity
  have h1 := Real.cos_le_one α
  apply Real.sqrt_lt_sqrt
  · exact mul_nonneg hρ2.le (by linarith)
  · exact mul_lt_mul_of_pos_left (by linarith) hρ2

/-- If the `N` chords `chd ρ (j φ)`, `1 ≤ j ≤ N`, increase with `j` and lie in a set `S` of at
most `N` numbers, every element of `S` is one of them. -/
theorem chd_surj {N : ℕ} {ρ φ : ℝ} (S : Finset ℝ) (hcard : S.card ≤ N)
    (hmono : ∀ j j' : ℕ, j < j' → j' ≤ N → chd ρ (j * φ) < chd ρ (j' * φ))
    (hmem : ∀ j : ℕ, 1 ≤ j → j ≤ N → chd ρ (j * φ) ∈ S) :
    ∀ d ∈ S, ∃ j : ℕ, 1 ≤ j ∧ j ≤ N ∧ d = chd ρ (j * φ) := by
  have hinj : Set.InjOn (fun j : ℕ => chd ρ (j * φ)) (Finset.Icc 1 N : Finset ℕ) := by
    intro j hj j' hj' h
    simp only [Finset.coe_Icc, Set.mem_Icc] at hj hj'
    rcases lt_trichotomy j j' with h1 | h1 | h1
    · exact absurd h (ne_of_lt (hmono j j' h1 hj'.2))
    · exact h1
    · exact absurd h.symm (ne_of_lt (hmono j' j h1 hj.2))
  have hsub : (Finset.Icc 1 N).image (fun j : ℕ => chd ρ (j * φ)) ⊆ S := by
    intro d hd
    rw [Finset.mem_image] at hd
    obtain ⟨j, hj, rfl⟩ := hd
    rw [Finset.mem_Icc] at hj
    exact hmem j hj.1 hj.2
  have hc : ((Finset.Icc 1 N).image (fun j : ℕ => chd ρ (j * φ))).card = N := by
    rw [Finset.card_image_of_injOn hinj, Nat.card_Icc]
    omega
  have heq := Finset.eq_of_subset_of_card_le hsub (by rw [hc]; exact hcard)
  intro d hd
  rw [← heq, Finset.mem_image] at hd
  obtain ⟨j, hj, rfl⟩ := hd
  rw [Finset.mem_Icc] at hj
  exact ⟨j, hj.1, hj.2, rfl⟩

theorem chd_rank_step {N : ℕ} {ρ φ : ℝ} (S : Finset ℝ)
    (hmono : ∀ j j' : ℕ, j < j' → j' ≤ N → chd ρ (j * φ) < chd ρ (j' * φ))
    (hmem : ∀ j : ℕ, 1 ≤ j → j ≤ N → chd ρ (j * φ) ∈ S)
    {a b : ℕ} (ha : 1 ≤ a) (haN : a ≤ N) (hb : 1 ≤ b) (hbN : b ≤ N)
    (h : rk S (chd ρ (b * φ)) = rk S (chd ρ (a * φ)) + 1) : b = a + 1 := by
  rcases lt_trichotomy a b with h1 | h1 | h1
  · by_contra hne
    have h2 : a + 1 < b := by omega
    have r1 := rk_lt_of_lt (hmem a ha haN) (hmono a (a + 1) (by omega) (by omega))
    have r2 := rk_lt_of_lt (hmem (a + 1) (by omega) (by omega)) (hmono (a + 1) b h2 hbN)
    omega
  · subst h1
    omega
  · have r1 := rk_lt_of_lt (hmem b hb hbN) (hmono b a h1 haN)
    omega

/-- The centre of the circle and a chord: the cross product is `ρ² sin` of the angle. -/
theorem centre_cross (c0 c1 ρ ψ ψ' : ℝ) {X : Pt} (h0 : X 0 = c0) (h1 : X 1 = c1) :
    cross2 (cpt c0 c1 ρ ψ' - cpt c0 c1 ρ ψ) (X - cpt c0 c1 ρ ψ)
      = ρ ^ 2 * Real.sin (ψ' - ψ) := by
  simp only [cross2, PiLp.sub_apply, cpt_0, cpt_1, h0, h1]
  rw [Real.sin_sub]
  ring

/-! ## 5. A far vertex is a vertex of the regular polygon -/

/-- **A far vertex lies on the regular polygon** (steps (1) to (5) of Lemma 8 of E-45).
`G p = cpt c0 c1 ρ (θ + p φ)` are the vertices of a regular `(2 N + 1)`-gon. A point `X` whose
distances to `G 0, ..., G (N + 1)` lie in `S`, where `S` has at most `N` elements and contains
the `N` chord lengths of the polygon, which is not the centre and lies strictly to the left of
the sides `G p G (p + 1)`, `p ≤ N`, is a vertex of the polygon. -/
theorem far_on_polygon {N : ℕ} (hN : 1 ≤ N) {c0 c1 ρ θ φ : ℝ} (hρ : 0 < ρ) (hφ : 0 < φ)
    (hclose : (2 * (N : ℝ) + 1) * φ = 2 * Real.pi)
    (S : Finset ℝ) (hcard : S.card ≤ N)
    (hmem : ∀ j : ℕ, 1 ≤ j → j ≤ N → chd ρ (j * φ) ∈ S)
    {X : Pt}
    (hXS : ∀ p : ℕ, p ≤ N + 1 → dist X (cpt c0 c1 ρ (θ + p * φ)) ∈ S)
    (hXc : ¬(X 0 = c0 ∧ X 1 = c1))
    (hleft : ∀ p : ℕ, p ≤ N →
      0 < cross2 (cpt c0 c1 ρ (θ + ((p + 1 : ℕ) : ℝ) * φ) - cpt c0 c1 ρ (θ + p * φ))
        (X - cpt c0 c1 ρ (θ + p * φ))) :
    ∃ m : ℕ, m ≤ 2 * N ∧ X = cpt c0 c1 ρ (θ + m * φ) := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hNφ : (N : ℝ) * φ < Real.pi := by nlinarith
  have hφπ : φ < Real.pi := by nlinarith
  have hsin : 0 < Real.sin (φ / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hang : ∀ a b : ℕ, a < b → b ≤ N →
      0 < ((b : ℝ) - a) * φ ∧ ((b : ℝ) - a) * φ < Real.pi := by
    intro a b hab hb
    have h1 : (a : ℝ) < b := by exact_mod_cast hab
    have h2 : (b : ℝ) ≤ N := by exact_mod_cast hb
    have h3 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
    refine ⟨mul_pos (by linarith) hφ, ?_⟩
    have h4 : ((b : ℝ) - a) * φ ≤ N * φ := mul_le_mul_of_nonneg_right (by linarith) hφ.le
    linarith
  have hmono : ∀ j j' : ℕ, j < j' → j' ≤ N → chd ρ (j * φ) < chd ρ (j' * φ) := by
    intro j j' hjj hj'
    have h1 : (j : ℝ) < j' := by exact_mod_cast hjj
    have h2 : (j' : ℝ) ≤ N := by exact_mod_cast hj'
    apply chd_lt hρ (by positivity)
    · exact mul_lt_mul_of_pos_right h1 hφ
    · have h4 : (j' : ℝ) * φ ≤ N * φ := mul_le_mul_of_nonneg_right h2 hφ.le
      linarith
  have hsurj := chd_surj S hcard hmono hmem
  have hstep : ∀ p : ℕ, dist X (cpt c0 c1 ρ (θ + ((p + 1 : ℕ) : ℝ) * φ)) ^ 2
      - dist X (cpt c0 c1 ρ (θ + p * φ)) ^ 2
      = 4 * ρ * Real.sin (φ / 2) * ((X 0 - c0) * Real.sin (θ + ((p : ℝ) + 1 / 2) * φ)
          - (X 1 - c1) * Real.cos (θ + ((p : ℝ) + 1 / 2) * φ)) := by
    intro p
    simp only [ec_dist_sq, cpt_0, cpt_1]
    have h := step_diff (X 0) (X 1) c0 c1 ρ (θ + ((p : ℝ) + 1 / 2) * φ) (φ / 2)
    have e1 : θ + ((p : ℝ) + 1 / 2) * φ + φ / 2 = θ + ((p + 1 : ℕ) : ℝ) * φ := by
      push_cast
      ring
    have e2 : θ + ((p : ℝ) + 1 / 2) * φ - φ / 2 = θ + (p : ℝ) * φ := by ring
    rw [e1, e2] at h
    exact h
  have hr : ∀ p : ℕ, p ≤ N + 1 → rk S (dist X (cpt c0 c1 ρ (θ + p * φ))) < N := fun p hp =>
    lt_of_lt_of_le (rk_lt_card (hXS p hp)) hcard
  have hpos : ∀ p : ℕ, p ≤ N → 0 < (X 0 - c0) * Real.sin (θ + ((p : ℝ) + 1 / 2) * φ)
        - (X 1 - c1) * Real.cos (θ + ((p : ℝ) + 1 / 2) * φ) →
      rk S (dist X (cpt c0 c1 ρ (θ + p * φ)))
        < rk S (dist X (cpt c0 c1 ρ (θ + ((p + 1 : ℕ) : ℝ) * φ))) := by
    intro p hp hσ
    apply rk_lt_of_lt (hXS p (by omega))
    have h := hstep p
    have h2 : 0 < 4 * ρ * Real.sin (φ / 2) * ((X 0 - c0) * Real.sin (θ + ((p : ℝ) + 1 / 2) * φ)
          - (X 1 - c1) * Real.cos (θ + ((p : ℝ) + 1 / 2) * φ)) :=
      mul_pos (mul_pos (mul_pos (by norm_num) hρ) hsin) hσ
    exact (sq_lt_sq₀ dist_nonneg dist_nonneg).mp (by linarith)
  have hneg : ∀ p : ℕ, p ≤ N → (X 0 - c0) * Real.sin (θ + ((p : ℝ) + 1 / 2) * φ)
        - (X 1 - c1) * Real.cos (θ + ((p : ℝ) + 1 / 2) * φ) < 0 →
      rk S (dist X (cpt c0 c1 ρ (θ + ((p + 1 : ℕ) : ℝ) * φ)))
        < rk S (dist X (cpt c0 c1 ρ (θ + p * φ))) := by
    intro p hp hσ
    apply rk_lt_of_lt (hXS (p + 1) (by omega))
    have h := hstep p
    have h2 : 4 * ρ * Real.sin (φ / 2) * ((X 0 - c0) * Real.sin (θ + ((p : ℝ) + 1 / 2) * φ)
          - (X 1 - c1) * Real.cos (θ + ((p : ℝ) + 1 / 2) * φ)) < 0 :=
      mul_neg_of_pos_of_neg (mul_pos (mul_pos (by norm_num) hρ) hsin) hσ
    exact (sq_lt_sq₀ dist_nonneg dist_nonneg).mp (by linarith)
  have h3 : ∀ p p' p'' : ℕ, p < p' → p' < p'' → p'' ≤ N →
      ∃ κ lam μ : ℝ, 0 < κ ∧ 0 < lam ∧ 0 < μ ∧
        κ * ((X 0 - c0) * Real.sin (θ + ((p' : ℝ) + 1 / 2) * φ)
          - (X 1 - c1) * Real.cos (θ + ((p' : ℝ) + 1 / 2) * φ))
        = lam * ((X 0 - c0) * Real.sin (θ + ((p : ℝ) + 1 / 2) * φ)
          - (X 1 - c1) * Real.cos (θ + ((p : ℝ) + 1 / 2) * φ))
        + μ * ((X 0 - c0) * Real.sin (θ + ((p'' : ℝ) + 1 / 2) * φ)
          - (X 1 - c1) * Real.cos (θ + ((p'' : ℝ) + 1 / 2) * φ)) := by
    intro p p' p'' h1 h2 h3
    obtain ⟨a1, a2⟩ := hang p p' h1 (by omega)
    obtain ⟨b1, b2⟩ := hang p' p'' h2 h3
    obtain ⟨d1, d2⟩ := hang p p'' (by omega) h3
    refine ⟨Real.sin (((p' : ℝ) - p) * φ + ((p'' : ℝ) - p') * φ),
      Real.sin (((p'' : ℝ) - p') * φ), Real.sin (((p' : ℝ) - p) * φ), ?_, ?_, ?_, ?_⟩
    · exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    · exact Real.sin_pos_of_pos_of_lt_pi b1 b2
    · exact Real.sin_pos_of_pos_of_lt_pi a1 a2
    · have h := three_term (X 0 - c0) (X 1 - c1) (θ + ((p' : ℝ) + 1 / 2) * φ)
        (((p' : ℝ) - p) * φ) (((p'' : ℝ) - p') * φ)
      have e1 : θ + ((p' : ℝ) + 1 / 2) * φ - ((p' : ℝ) - p) * φ
          = θ + ((p : ℝ) + 1 / 2) * φ := by ring
      have e2 : θ + ((p' : ℝ) + 1 / 2) * φ + ((p'' : ℝ) - p') * φ
          = θ + ((p'' : ℝ) + 1 / 2) * φ := by ring
      rw [e1, e2] at h
      exact h
  have hz : ∀ p p' : ℕ, p < p' → p' ≤ N →
      ¬((X 0 - c0) * Real.sin (θ + ((p : ℝ) + 1 / 2) * φ)
          - (X 1 - c1) * Real.cos (θ + ((p : ℝ) + 1 / 2) * φ) = 0 ∧
        (X 0 - c0) * Real.sin (θ + ((p' : ℝ) + 1 / 2) * φ)
          - (X 1 - c1) * Real.cos (θ + ((p' : ℝ) + 1 / 2) * φ) = 0) := by
    intro p p' h1 h2 ⟨z1, z2⟩
    obtain ⟨a1, a2⟩ := hang p p' h1 h2
    have hu : Real.sin (((p' : ℝ) - p) * φ) ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi a1 a2).ne'
    have e : θ + ((p' : ℝ) + 1 / 2) * φ
        = θ + ((p : ℝ) + 1 / 2) * φ + ((p' : ℝ) - p) * φ := by ring
    rw [e] at z2
    obtain ⟨x0, x1⟩ := two_zeros hu z1 z2
    exact hXc ⟨by linarith, by linarith⟩
  obtain ⟨i, hi, hcase⟩ := count_lemma (N := N)
    (fun p : ℕ => rk S (dist X (cpt c0 c1 ρ (θ + (p : ℝ) * φ))))
    (fun p : ℕ => (X 0 - c0) * Real.sin (θ + ((p : ℝ) + 1 / 2) * φ)
      - (X 1 - c1) * Real.cos (θ + ((p : ℝ) + 1 / 2) * φ)) hr hpos hneg h3 hz
  obtain ⟨a, ha1, haN, hda⟩ := hsurj _ (hXS i (by omega))
  obtain ⟨b, hb1, hbN, hdb⟩ := hsurj _ (hXS (i + 1) (by omega))
  rw [hda, hdb] at hcase
  have haR : (1 : ℝ) ≤ a := by exact_mod_cast ha1
  have haNR : (a : ℝ) ≤ N := by exact_mod_cast haN
  have hbR : (1 : ℝ) ≤ b := by exact_mod_cast hb1
  have hbNR : (b : ℝ) ≤ N := by exact_mod_cast hbN
  have e1 : θ + ((i + 1 : ℕ) : ℝ) * φ = θ + (i : ℝ) * φ + 2 * (φ / 2) := by
    push_cast
    ring
  rcases hcase with hc | hc
  · -- the distance goes up one rank: `X = G (i - a)`
    have hb := chd_rank_step S hmono hmem ha1 haN hb1 hbN hc
    have hb' : (b : ℝ) = a + 1 := by exact_mod_cast hb
    obtain ⟨k, hk⟩ : ∃ k, a + k = 2 * N + 1 := ⟨2 * N + 1 - a, by omega⟩
    have hk' : (a : ℝ) + k = 2 * N + 1 := by exact_mod_cast hk
    have hX : X = cpt c0 c1 ρ (θ + ((i + k : ℕ) : ℝ) * φ) := by
      apply geo_two_dist_side (a := cpt c0 c1 ρ (θ + i * φ))
        (b := cpt c0 c1 ρ (θ + ((i + 1 : ℕ) : ℝ) * φ))
      · rw [hda, dist_comm (cpt c0 c1 ρ (θ + ((i + k : ℕ) : ℝ) * φ)), cpt_dist_chd,
          ← chd_two_pi_sub ρ ((a : ℝ) * φ)]
        congr 1
        push_cast
        linear_combination (-φ) * hk' - hclose
      · rw [hdb, dist_comm (cpt c0 c1 ρ (θ + ((i + k : ℕ) : ℝ) * φ)), cpt_dist_chd,
          ← chd_two_pi_sub ρ ((b : ℝ) * φ)]
        congr 1
        push_cast
        linear_combination (-φ) * hk' - hclose - φ * hb'
      · exact hleft i hi
      · have e2 : θ + ((i + k : ℕ) : ℝ) * φ
            = θ + (i : ℝ) * φ + 2 * (((k : ℝ) - 1) * φ / 2 + φ / 2) := by
          push_cast
          ring
        rw [e1, e2, cpt_cross]
        have hk1 : (N : ℝ) ≤ (k : ℝ) - 1 := by linarith
        have hk2 : (k : ℝ) - 1 ≤ 2 * N - 1 := by linarith
        have q1 : 0 < ((k : ℝ) - 1) * φ := mul_pos (by linarith) hφ
        have q2 : ((k : ℝ) - 1) * φ ≤ (2 * N - 1) * φ :=
          mul_le_mul_of_nonneg_right hk2 hφ.le
        have hA : 0 < Real.sin (((k : ℝ) - 1) * φ / 2) :=
          Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
        have hAB : 0 < Real.sin (((k : ℝ) - 1) * φ / 2 + φ / 2) :=
          Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
        have hρ2 : 0 < ρ ^ 2 := by positivity
        exact mul_pos hρ2 (mul_pos (mul_pos (mul_pos (by norm_num) hA) hsin) hAB)
    rcases Nat.lt_or_ge (i + k) (2 * N + 1) with hlt | hge
    · exact ⟨i + k, by omega, hX⟩
    · obtain ⟨m, hm⟩ : ∃ m, i + k = m + (2 * N + 1) := ⟨i + k - (2 * N + 1), by omega⟩
      refine ⟨m, by omega, ?_⟩
      rw [hX, ← cpt_periodic c0 c1 ρ (θ + (m : ℝ) * φ)]
      congr 1
      rw [hm]
      push_cast
      linear_combination hclose
  · -- the distance goes down one rank: `X = G (i + 1 + b)`
    have ha := chd_rank_step S hmono hmem hb1 hbN ha1 haN hc
    have ha' : (a : ℝ) = b + 1 := by exact_mod_cast ha
    have hX : X = cpt c0 c1 ρ (θ + ((i + a : ℕ) : ℝ) * φ) := by
      apply geo_two_dist_side (a := cpt c0 c1 ρ (θ + i * φ))
        (b := cpt c0 c1 ρ (θ + ((i + 1 : ℕ) : ℝ) * φ))
      · rw [hda, dist_comm (cpt c0 c1 ρ (θ + ((i + a : ℕ) : ℝ) * φ)), cpt_dist_chd]
        congr 1
        push_cast
        ring
      · rw [hdb, dist_comm (cpt c0 c1 ρ (θ + ((i + a : ℕ) : ℝ) * φ)), cpt_dist_chd]
        congr 1
        push_cast
        linear_combination (-φ) * ha'
      · exact hleft i hi
      · have e2 : θ + ((i + a : ℕ) : ℝ) * φ
            = θ + (i : ℝ) * φ + 2 * ((b : ℝ) * φ / 2 + φ / 2) := by
          push_cast
          linear_combination φ * ha'
        rw [e1, e2, cpt_cross]
        have q1 : 0 < (b : ℝ) * φ := mul_pos (by linarith) hφ
        have q2 : (b : ℝ) * φ ≤ N * φ := mul_le_mul_of_nonneg_right hbNR hφ.le
        have q3 : (a : ℝ) * φ ≤ N * φ := mul_le_mul_of_nonneg_right haNR hφ.le
        have q4 : (a : ℝ) * φ = (b : ℝ) * φ + φ := by rw [ha']; ring
        have hA : 0 < Real.sin ((b : ℝ) * φ / 2) :=
          Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
        have hAB : 0 < Real.sin ((b : ℝ) * φ / 2 + φ / 2) :=
          Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
        have hρ2 : 0 < ρ ^ 2 := by positivity
        exact mul_pos hρ2 (mul_pos (mul_pos (mul_pos (by norm_num) hA) hsin) hAB)
    exact ⟨i + a, by omega, hX⟩

/-! ## 6. The order of the far vertices and the gap -/

/-- Two vertices `G m`, `G m'` of the regular polygon that are in counterclockwise order as seen
from `G 0` have `m < m'`. -/
theorem polygon_order {N : ℕ} {c0 c1 ρ θ φ : ℝ} (hφ : 0 < φ)
    (hclose : (2 * (N : ℝ) + 1) * φ = 2 * Real.pi) {m m' : ℕ} (hm : m ≤ 2 * N)
    (h : 0 < cross2 (cpt c0 c1 ρ (θ + m * φ) - cpt c0 c1 ρ θ)
      (cpt c0 c1 ρ (θ + m' * φ) - cpt c0 c1 ρ θ)) : m < m' := by
  by_contra hge
  push Not at hge
  rw [cross2_swap] at h
  have e1 : θ + (m' : ℝ) * φ = θ + 2 * ((m' : ℝ) * φ / 2) := by ring
  have e2 : θ + (m : ℝ) * φ = θ + 2 * (((m : ℝ) - m') * φ / 2 + (m' : ℝ) * φ / 2) := by ring
  rw [e1, e2, cpt_cross] at h
  have g1 : (m' : ℝ) ≤ m := by exact_mod_cast hge
  have g2 : (m : ℝ) ≤ 2 * N := by exact_mod_cast hm
  have g3 : (0 : ℝ) ≤ m' := Nat.cast_nonneg m'
  have q1 : 0 ≤ (m' : ℝ) * φ := mul_nonneg g3 hφ.le
  have q2 : 0 ≤ ((m : ℝ) - m') * φ := mul_nonneg (by linarith) hφ.le
  have q3 : (m : ℝ) * φ ≤ 2 * N * φ := mul_le_mul_of_nonneg_right g2 hφ.le
  have q4 : ((m : ℝ) - m') * φ = (m : ℝ) * φ - (m' : ℝ) * φ := by ring
  have hA : 0 ≤ Real.sin (((m : ℝ) - m') * φ / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have hB : 0 ≤ Real.sin ((m' : ℝ) * φ / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have hAB : 0 ≤ Real.sin (((m : ℝ) - m') * φ / 2 + (m' : ℝ) * φ / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have hnn : 0 ≤ ρ ^ 2 * (4 * Real.sin (((m : ℝ) - m') * φ / 2) * Real.sin ((m' : ℝ) * φ / 2)
      * Real.sin (((m : ℝ) - m') * φ / 2 + (m' : ℝ) * φ / 2)) :=
    mul_nonneg (sq_nonneg ρ) (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hA) hB) hAB)
  linarith

/-- **The gap.** A strictly increasing map of `N + 2, ..., 2 N - 1` into `N + 2, ..., 2 N` is
the identity below some `g` and the shift by one from `g` on. -/
theorem gap_lemma {N : ℕ} (hN : 2 ≤ N) (μ : ℕ → ℕ)
    (hrange : ∀ x, N + 2 ≤ x → x < 2 * N → N + 2 ≤ μ x ∧ μ x ≤ 2 * N)
    (hmono : ∀ x x', N + 2 ≤ x → x < x' → x' < 2 * N → μ x < μ x') :
    ∃ g, N + 2 ≤ g ∧ g ≤ 2 * N ∧ (∀ x, N + 2 ≤ x → x < g → μ x = x) ∧
      (∀ x, g ≤ x → x < 2 * N → μ x = x + 1) := by
  have lower : ∀ k, N + 2 + k < 2 * N → N + 2 + k ≤ μ (N + 2 + k) := by
    intro k
    induction k with
    | zero => intro h; exact (hrange _ (by omega) h).1
    | succ k ih =>
      intro h
      have h1 := ih (by omega)
      have h2 := hmono (N + 2 + k) (N + 2 + (k + 1)) (by omega) (by omega) h
      omega
  have lower' : ∀ x, N + 2 ≤ x → x < 2 * N → x ≤ μ x := by
    intro x h1 h2
    obtain ⟨k, rfl⟩ : ∃ k, x = N + 2 + k := ⟨x - (N + 2), by omega⟩
    exact lower k h2
  have upper : ∀ k x, N + 2 ≤ x → x + k + 1 = 2 * N → μ x ≤ x + 1 := by
    intro k
    induction k with
    | zero =>
      intro x h1 h2
      have h3 := (hrange x h1 (by omega)).2
      omega
    | succ k ih =>
      intro x h1 h2
      have h3 := ih (x + 1) (by omega) (by omega)
      have h4 := hmono x (x + 1) h1 (by omega) (by omega)
      omega
  have upper' : ∀ x, N + 2 ≤ x → x < 2 * N → μ x ≤ x + 1 := by
    intro x h1 h2
    exact upper (2 * N - x - 1) x h1 (by omega)
  have stepP : ∀ x, N + 2 ≤ x → x + 1 < 2 * N → μ x = x + 1 → μ (x + 1) = x + 2 := by
    intro x h1 h2 h3
    have h4 := hmono x (x + 1) h1 (by omega) h2
    have h5 := upper' (x + 1) (by omega) h2
    omega
  by_cases hex : ∃ x, N + 2 ≤ x ∧ x < 2 * N ∧ μ x = x + 1
  · obtain ⟨g, ⟨hg1, hg2, hg3⟩, hmin⟩ : ∃ g, (N + 2 ≤ g ∧ g < 2 * N ∧ μ g = g + 1) ∧
        ∀ x, x < g → ¬(N + 2 ≤ x ∧ x < 2 * N ∧ μ x = x + 1) :=
      ⟨Nat.find hex, Nat.find_spec hex, fun x hx => Nat.find_min hex hx⟩
    refine ⟨g, hg1, hg2.le, ?_, ?_⟩
    · intro x h1 h2
      have h3 := hmin x h2
      have h4 := lower' x h1 (by omega)
      have h5 := upper' x h1 (by omega)
      by_contra hne
      exact h3 ⟨h1, by omega, by omega⟩
    · have hind : ∀ k, g + k < 2 * N → μ (g + k) = g + k + 1 := by
        intro k
        induction k with
        | zero => intro _; exact hg3
        | succ k ih =>
          intro h
          have h1 := ih (by omega)
          have h2 := stepP (g + k) (by omega) (by omega) h1
          have e : g + (k + 1) = g + k + 1 := by omega
          rw [e, h2]
      intro x h1 h2
      obtain ⟨k, rfl⟩ : ∃ k, x = g + k := ⟨x - g, by omega⟩
      exact hind k h2
  · push Not at hex
    refine ⟨2 * N, by omega, le_rfl, ?_, ?_⟩
    · intro x h1 h2
      have h3 := hex x h1 h2
      have h4 := lower' x h1 h2
      have h5 := upper' x h1 h2
      omega
    · intro x h1 h2
      omega

/-! ## 7. Lemma 8 -/

/-- **Lemma 8 of E-45 (Fishburn's Lemma 8)**, in the form of the hypothesis `far_vertices` of
`E101.M_of_three_parts`. If the cap `v 0, ..., v (N + 1)` of a convex `2 N`-gon with at most `N`
distances has equal sides and equal chords of span 2, the polygon is a regular `(2 N + 1)`-gon
with one vertex removed: there is a place `g` with `N + 2 ≤ g ≤ 2 N` such that the `2 N`
vertices `v g, ..., v (g + 2 N - 1)` have equal consecutive sides and equal chords of span 2. -/
theorem far_vertices_thm (N : ℕ) (v : ℕ → Pt) (hv : CcwPolygon (2 * N) v) (hN : 4 ≤ N)
    (S : Finset ℝ) (hS : ∀ i j, i < j → j < i + 2 * N → dist (v i) (v j) ∈ S)
    (hcard : S.card ≤ N) (hmax : ∀ i j, dist (v i) (v j) ≤ dist (v 0) (v (N + 1)))
    (hs : ∀ i, i ≤ N → dist (v i) (v (i + 1)) = dist (v 0) (v 1))
    (ht : ∀ i, i + 1 ≤ N → dist (v i) (v (i + 2)) = dist (v 0) (v 2)) :
    ∃ g : ℕ, ∃ s t : ℝ, N + 2 ≤ g ∧ g ≤ 2 * N ∧
      (∀ i, g ≤ i → i + 1 < g + 2 * N → dist (v i) (v (i + 1)) = s) ∧
      (∀ i, g ≤ i → i + 2 < g + 2 * N → dist (v i) (v (i + 2)) = t) := by
  obtain ⟨c0, c1, ρ, θ, φ, hρ, hφ, hclose, hcap⟩ := cap_polar hv hN S hS hcard hmax hs ht
  have hmem : ∀ j : ℕ, 1 ≤ j → j ≤ N → chd ρ (j * φ) ∈ S := by
    intro j h1 h2
    have h := hS 0 j (by omega) (by omega)
    rw [hcap 0 (by omega), hcap j (by omega), cpt_dist_chd] at h
    have e : θ + (j : ℝ) * φ - (θ + ((0 : ℕ) : ℝ) * φ) = j * φ := by
      push_cast
      ring
    rw [e] at h
    exact h
  have hfar : ∀ x, ∃ m : ℕ, N + 2 ≤ x → x < 2 * N →
      (N + 2 ≤ m ∧ m ≤ 2 * N ∧ v x = cpt c0 c1 ρ (θ + m * φ)) := by
    intro x
    by_cases hx : N + 2 ≤ x ∧ x < 2 * N
    · obtain ⟨hx1, hx2⟩ := hx
      have hXS : ∀ p : ℕ, p ≤ N + 1 → dist (v x) (cpt c0 c1 ρ (θ + p * φ)) ∈ S := by
        intro p hp
        rw [← hcap p hp, dist_comm]
        exact hS p x (by omega) (by omega)
      have hXc : ¬(v x 0 = c0 ∧ v x 1 = c1) := by
        rintro ⟨z0, z1⟩
        have h := hv.ccw 0 (N + 1) x (by omega) (by omega) (by omega)
        rw [hcap 0 (by omega), hcap (N + 1) le_rfl, centre_cross c0 c1 ρ _ _ z0 z1] at h
        have e : θ + ((N + 1 : ℕ) : ℝ) * φ - (θ + ((0 : ℕ) : ℝ) * φ) = φ / 2 + Real.pi := by
          push_cast
          linear_combination hclose / 2
        rw [e, Real.sin_add_pi] at h
        have hN1 : (4 : ℝ) ≤ N := by exact_mod_cast hN
        have hφπ : φ < Real.pi := by nlinarith
        have hsin : 0 < Real.sin (φ / 2) :=
          Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
        have hρ2 : 0 < ρ ^ 2 := by positivity
        have : ρ ^ 2 * -Real.sin (φ / 2) < 0 := by nlinarith
        linarith
      have hleft : ∀ p : ℕ, p ≤ N →
          0 < cross2 (cpt c0 c1 ρ (θ + ((p + 1 : ℕ) : ℝ) * φ) - cpt c0 c1 ρ (θ + p * φ))
            (v x - cpt c0 c1 ρ (θ + p * φ)) := by
        intro p hp
        rw [← hcap p (by omega), ← hcap (p + 1) (by omega)]
        exact hv.ccw p (p + 1) x (by omega) (by omega) (by omega)
      obtain ⟨m, hm, hXm⟩ := far_on_polygon (by omega) hρ hφ hclose S hcard hmem hXS hXc hleft
      refine ⟨m, fun _ _ => ⟨?_, hm, hXm⟩⟩
      by_contra hlt
      push Not at hlt
      have hne : v m ≠ v x := hv.ne (by omega) (by omega) (by omega)
      exact hne (by rw [hcap m (by omega), hXm])
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ hx⟩
  choose μ hμ using hfar
  have hmono : ∀ x x', N + 2 ≤ x → x < x' → x' < 2 * N → μ x < μ x' := by
    intro x x' h1 h2 h3
    obtain ⟨a1, a2, a3⟩ := hμ x h1 (by omega)
    obtain ⟨b1, b2, b3⟩ := hμ x' (by omega) h3
    have h := hv.ccw 0 x x' (by omega) h2 (by omega)
    rw [a3, b3, hcap 0 (by omega)] at h
    simp only [Nat.cast_zero, zero_mul, add_zero] at h
    exact polygon_order hφ hclose a2 h
  obtain ⟨g, hg1, hg2, hlow, hhigh⟩ := gap_lemma (by omega) μ
    (fun x h1 h2 => ⟨(hμ x h1 h2).1, (hμ x h1 h2).2.1⟩) hmono
  have hall : ∀ i, g ≤ i → i < g + 2 * N → v i = cpt c0 c1 ρ (θ + ((i : ℝ) + 1) * φ) := by
    intro i h1 h2
    rcases Nat.lt_or_ge i (2 * N) with h3 | h3
    · have h4 := (hμ i (by omega) h3).2.2
      rw [h4, hhigh i h1 h3]
      push_cast
      rfl
    · obtain ⟨k, rfl⟩ : ∃ k, i = k + 2 * N := ⟨i - 2 * N, by omega⟩
      rw [hv.per]
      have hk : v k = cpt c0 c1 ρ (θ + (k : ℝ) * φ) := by
        rcases Nat.lt_or_ge k (N + 2) with h4 | h4
        · exact hcap k (by omega)
        · have h5 := (hμ k h4 (by omega)).2.2
          rw [h5, hlow k h4 (by omega)]
      rw [hk, ← cpt_periodic]
      congr 1
      push_cast
      linear_combination (-1 : ℝ) * hclose
  refine ⟨g, chd ρ φ, chd ρ (2 * φ), hg1, hg2, ?_, ?_⟩
  · intro i h1 h2
    rw [hall i h1 (by omega), hall (i + 1) (by omega) (by omega), cpt_dist_chd]
    congr 1
    push_cast
    ring
  · intro i h1 h2
    rw [hall i h1 (by omega), hall (i + 2) (by omega) (by omega), cpt_dist_chd]
    congr 1
    push_cast
    ring

/-! ## 8. Statement `M` from the two other parts -/

end E133

/-!
# PART 9 (experiment E-133): Lemma 6 from the run lemma, and statement M from the run lemma

Written proof that is followed: `writeup/E-45-fishburn-even-case.md`, section 8 (Lemma 6): the
run lemma (Proposition R of its section 6) is applied to the window `v 0, ..., v (N + 1)`, and
its hypotheses (R1) to (R3) are Lemmas 5.1 and 5.2 of section 5 (`double_diameter_pattern`,
`double_diameter_lower`, `double_diameter_nested` of PART 3, by E-101).
-/

namespace E133

open E51 E71 E101

open scoped Classical

/-! ## 9. Lemma 6 from the run lemma -/

/-- The chord of span `j` in the middle of the cap `v 0, ..., v (N + 1)`: the chord
`v x v (x + j)` with `x = (N + 1 - j) / 2` rounded down, so that `2 x + j` is `N` or `N + 1`. -/
noncomputable def midChord (N : ℕ) (v : ℕ → Pt) (j : ℕ) : ℝ :=
  dist (v ((N + 1 - j) / 2)) (v ((N + 1 - j) / 2 + j))

/-- **Lemma 6 of E-45 from Proposition R**, in the form of the hypothesis `cap_run` of
`E101.M_of_three_parts`, under the hypothesis `E101.RunLemma` (Proposition R; PART 7 proves it).
The run lemma is applied to the window `v 0, ..., v (N + 1)` with `e j = midChord N v j`, the
distance with `j - 1` smaller distances. (R1) is `double_diameter_pattern`, (R2) is
`double_diameter_lower`, (R3) is `double_diameter_nested` (all three by E-101, PART 3), and (R4)
holds because the `e j` are all the distances. -/
theorem cap_run_of_runLemma (hR : RunLemma) (N : ℕ) (v : ℕ → Pt) (hv : CcwPolygon (2 * N) v)
    (hN : 4 ≤ N) (S : Finset ℝ) (hS : ∀ i j, i < j → j < i + 2 * N → dist (v i) (v j) ∈ S)
    (hcard : S.card ≤ N) (hmax : ∀ i j, dist (v i) (v j) ≤ dist (v 0) (v (N + 1)))
    (h2 : dist (v 2) (v (N + 1)) < dist (v 0) (v (N + 1)))
    (h0 : dist (v 0) (v (N - 1)) < dist (v 0) (v (N + 1))) :
    (∀ i, i ≤ N → dist (v i) (v (i + 1)) = dist (v 0) (v 1)) ∧
    (∀ i, i + 1 ≤ N → dist (v i) (v (i + 2)) = dist (v 0) (v 2)) := by
  have hmax' : ∀ i j, i < j → j < i + 2 * N → dist (v i) (v j) ≤ dist (v 0) (v (N + 1)) :=
    fun i j _ _ => hmax i j
  have hpat := double_diameter_pattern hv (by omega) S hS hcard hmax' h0 h2
  have hlow := double_diameter_lower hv (by omega) S hS hmax'
  obtain ⟨hnA, hnB⟩ := double_diameter_nested hv (by omega) S hS hcard hmax' h0 h2
  have hSc : ∀ x y, x < y → y ≤ N + 1 → dist (v x) (v y) ∈ S :=
    fun x y hxy hy => hS x y hxy (by omega)
  have heS : ∀ j, 1 ≤ j → j ≤ N → midChord N v j ∈ S := fun j h1 h2 =>
    hSc ((N + 1 - j) / 2) ((N + 1 - j) / 2 + j) (by omega) (by omega)
  have herk : ∀ j, 1 ≤ j → j ≤ N → rk S (midChord N v j) + 1 = j := by
    intro j h1 h2
    have h := hpat ((N + 1 - j) / 2) ((N + 1 - j) / 2 + j) (by omega) (by omega) (by omega)
      (by omega) (by omega)
    unfold midChord
    omega
  have key : ∀ x y, x < y → y ≤ N + 1 → ¬(x = 0 ∧ y = N + 1) →
      dist (v x) (v y) = midChord N v (y - x) := by
    apply hR (N + 1) v (midChord N v) (by omega)
    · intro i j k hij hjk hk
      exact hv.ccw i j k hij hjk (by omega)
    · intro j h1 h2
      have a := herk j h1 (by omega)
      have b := herk (j + 1) (by omega) (by omega)
      exact lt_of_rk_lt (S := S) (by omega)
    · intro x y hxy hy hne h1 h2
      apply eq_of_rk_eq (hSc x y hxy hy) (heS (y - x) (by omega) (by omega))
      have a := hpat x y hxy hy hne (by omega) (by omega)
      have b := herk (y - x) (by omega) (by omega)
      omega
    · intro x y hxy hy hne
      apply le_of_rk_le (hSc x y hxy hy)
      have a := hlow x y hxy hy hne
      have b := herk (y - x) (by omega) (by omega)
      omega
    · intro x z y hxz hzy hsum
      have h := hnA x (by omega) x z le_rfl hxz (by omega) (by omega)
      have e : N - x = y := by omega
      rw [e] at h
      exact h
    · intro x z y hxz hzy hy hsum
      obtain ⟨i, rfl⟩ : ∃ i, x = 1 + i := ⟨x - 1, by omega⟩
      have h := hnB i (by omega) z y (by omega) hzy (by omega) (by omega)
      have e : N + 1 - i = y := by omega
      rw [e] at h
      exact h
    · intro x y hxy hy
      apply le_of_rk_le (hSc x y hxy hy)
      have b := herk 1 le_rfl (by omega)
      omega
    · intro x y j hxy hy h1 h2 hlt
      apply le_of_rk_le (hSc x y hxy hy)
      have a := rk_lt_of_lt (heS j h1 (by omega)) hlt
      have b := herk j h1 (by omega)
      have c := herk (j + 1) (by omega) (by omega)
      omega
  constructor
  · intro i hi
    have a := key i (i + 1) (by omega) (by omega) (by omega)
    have b := key 0 1 (by omega) (by omega) (by omega)
    have e : i + 1 - i = 1 - 0 := by omega
    rw [a, b, e]
  · intro i hi
    have a := key i (i + 2) (by omega) (by omega) (by omega)
    have b := key 0 2 (by omega) (by omega) (by omega)
    have e : i + 2 - i = 2 - 0 := by omega
    rw [a, b, e]

/-! ## 10. Statement M and the second half of the even case, from the run lemma -/

/-- **Statement M from the run lemma.** `E101.M` (PART 5) follows from `E101.RunLemma`
(Proposition R of section 6 of the written proof; PART 7 proves it). Lemma 7 is
`E101.no_triple_of_geo` (PART 6) with `E51.geo_ExtendFront` and `E51.geo_ExtendBack` (PART 7),
Lemma 6 is `cap_run_of_runLemma`, Lemma 8 is `far_vertices_thm` (PART 8). -/
theorem M_of_runLemma (hR : E101.RunLemma) : E101.M :=
  M_of_geo_and_two_parts hR E51.geo_ExtendFront E51.geo_ExtendBack (cap_run_of_runLemma hR)
    far_vertices_thm

/-- The same in the vocabulary of PART 2. -/
theorem doubleDiameterRegular_of_runLemma (hR : E101.RunLemma) : DoubleDiameterRegular :=
  doubleDiameterRegular_of_M (M_of_runLemma hR)

/-- (R-even) with coordinates, from the run lemma. -/
theorem rEven_of_runLemma (hR : E101.RunLemma) : REven :=
  rEven_of_M (M_of_runLemma hR)

/-! ## 11. Statement M and the second half of the even case -/

/-- **Statement M.** The run lemma is `E51.geo_RunLemma` (PART 7, by E-134). -/
theorem statement_M : E101.M :=
  M_of_runLemma E51.geo_RunLemma

/-- The same in the vocabulary of PART 2. -/
theorem doubleDiameterRegular : DoubleDiameterRegular :=
  doubleDiameterRegular_of_runLemma E51.geo_RunLemma

/-- (R-even) with coordinates. -/
theorem rEven : REven :=
  rEven_of_runLemma E51.geo_RunLemma

end E133

/-!
# PART 10 (experiment E-59): the step from the rigidity theorems

The text of `lean/E-59/desk/with-reuse-note/erdos-132.R1.H1.R1.H3.R1.lean` from its description
(the next heading) to its theorem `clauseB`, with the namespace named `E59`. That file was written
as a reduction of the step, with the three rigidity statements as hypotheses `H1`, `H2`, `H3`.
In this file the three are theorems: `E51.R_odd_regular` (PART 1; `H1` is its case of at least 9
points), `E71.evenI` (PART 2) and `E133.evenII` (PART 9). So
* the definitions `H1`, `H2`, `H3` are left out; `clauseA` names `E51.R_odd_regular` and `clauseB`
  names `E133.rEven` (PART 9) where they had a hypothesis;
* `rEven_of_parts`, the even statement from its two halves, is left out: its conclusion is
  `E133.rEven`;
* `pt_ext` and `dist_sq_coord` are left out: they are `E51.pt_ext` and `E51.ec_dist_sq` (PART 1);
* the theorem `main` is the last theorem of this file.
The description is changed where it spoke of the hypotheses. Nothing else in PART 10 is the work
of E-155. (Comments of PART 2, PART 5 and PART 9 speak of `E59.H1`, `E59.EvenI` and `E59.EvenII`:
these are the names of the three statements in `lean/E-59/H3FromRigidity.lean`, the first form of
this text. This file has no definitions with these names.)
-/

/-! ## Extremal convex polygons: the step follows from three rigidity statements

Step erdos-132.R1.H1.R1.H3 is about a set C in strictly convex position with the least possible
number of distances: at most |C|/2 (rounded down) when |C| is odd and at least 9 (its first
clause), exactly |C|/2 when |C| is even and at least 8 (its second clause). It says how further
points can sit next to C.

The proof takes from PART 1, PART 2 and PART 9 the three statements that identify C:

* odd case (`E51.R_odd_regular`): C is the vertex set of a regular polygon (the equality case of
  Altman's theorem, E. Altman, Amer. Math. Monthly 70 (1963)).
* even case, no point on two pairs at the largest distance (`E71.evenI`): C is the vertex set
  of a regular polygon.
* even case, some point on two pairs at the largest distance (`E133.evenII`): C is a regular
  polygon with |C| + 1 vertices without one vertex (P. Fishburn, Comput. Geom. 5 (1995),
  Theorem 2; false for six points).

`E133.rEven` is the two even cases in one statement. In all of them the regular polygon is given
with coordinates (`E51.IsRegularArc`): centre c, radius ρ, first angle θ, vertex number j at
c + ρ (cos (θ + 2πj/N), sin (θ + 2πj/N)).

The rest of the proof is elementary geometry of the regular polygon. Its core is core_two_new: let
T be the vertex set of a regular N-gon, N at least 8, and S a set of at most N/2 chord lengths
of it. Then every point y other than the centre and the vertices has at least two vertices at
distances outside S. Proof: suppose at most one vertex is at a distance outside S. More than
|S| vertices are at distances in S, so two vertices are equally far from y, and y lies on a
symmetry axis (axis_form). The vertices come in mirror pairs; the two vertices of a pair are
equally far from y, so that distance is in S (not_both_new). Along the axis these distances
increase strictly, and N/2 consecutive ones are in S (axis_contra); so they are the chord
lengths in order (squeeze), and three consecutive equalities force y onto the circle
(three_consec), where y is a vertex.

First clause: the centre is at the radius from every vertex, and the radius is not a chord
length when N is odd (half_not_chord). Second clause: the point x is the centre of the regular
N-gon, or the missing vertex of the regular (N+1)-gon. In both cases the distances of C are
rare in C with x, because a point has at most two points of a circle at a given distance
(rare_of_circle), and a further point y is handled by core_two_new again.
-/

namespace E59

open scoped Classical
open OMA.S_erdos_132 (pairMultiplicity rareDistances)

theorem exists_pt (a b : ℝ) : ∃ p : EuclideanSpace ℝ (Fin 2), p 0 = a ∧ p 1 = b :=
  ⟨!₂[a, b], by simp, by simp⟩

theorem eq_of_sq_eq {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a ^ 2 = b ^ 2) : a = b := by
  have h2 : (a - b) * (a + b) = 0 := by linear_combination h
  rcases mul_eq_zero.mp h2 with h3 | h3 <;> linarith

/-- Squared distance from any point `y` to a point of the circle with centre `c`, radius `ρ`. -/
theorem dist_sq_vertex (c y p : EuclideanSpace ℝ (Fin 2)) (ρ A : ℝ)
    (hp0 : p 0 = c 0 + ρ * Real.cos A) (hp1 : p 1 = c 1 + ρ * Real.sin A) :
    dist y p ^ 2 = (y 0 - c 0) ^ 2 + (y 1 - c 1) ^ 2 + ρ ^ 2
      - 2 * ρ * ((y 0 - c 0) * Real.cos A + (y 1 - c 1) * Real.sin A) := by
  rw [E51.ec_dist_sq, hp0, hp1]
  have h2 := Real.cos_sq_add_sin_sq A
  linear_combination (ρ ^ 2) * h2

/-- The same when `y` is given in polar form around `c`. -/
theorem dist_sq_axis (c y p : EuclideanSpace ℝ (Fin 2)) (ρ s ψ A : ℝ)
    (hy0 : y 0 - c 0 = s * Real.cos ψ) (hy1 : y 1 - c 1 = s * Real.sin ψ)
    (hp0 : p 0 = c 0 + ρ * Real.cos A) (hp1 : p 1 = c 1 + ρ * Real.sin A) :
    dist y p ^ 2 = s ^ 2 + ρ ^ 2 - 2 * ρ * s * Real.cos (A - ψ) := by
  rw [dist_sq_vertex c y p ρ A hp0 hp1, hy0, hy1, Real.cos_sub]
  have h1 := Real.cos_sq_add_sin_sq ψ
  linear_combination (s ^ 2) * h1

/-- Squared length of a chord. -/
theorem dist_sq_chord (c u v : EuclideanSpace ℝ (Fin 2)) (ρ A B : ℝ)
    (hu0 : u 0 = c 0 + ρ * Real.cos A) (hu1 : u 1 = c 1 + ρ * Real.sin A)
    (hv0 : v 0 = c 0 + ρ * Real.cos B) (hv1 : v 1 = c 1 + ρ * Real.sin B) :
    dist u v ^ 2 = 2 * ρ ^ 2 * (1 - Real.cos (A - B)) := by
  rw [E51.ec_dist_sq, hu0, hu1, hv0, hv1, Real.cos_sub]
  have h1 := Real.cos_sq_add_sin_sq A
  have h2 := Real.cos_sq_add_sin_sq B
  linear_combination (ρ ^ 2) * h1 + (ρ ^ 2) * h2

/-- A point of the circle is at distance `ρ` from the centre. -/
theorem dist_centre (c p : EuclideanSpace ℝ (Fin 2)) (ρ A : ℝ) (hρ : 0 < ρ)
    (hp0 : p 0 = c 0 + ρ * Real.cos A) (hp1 : p 1 = c 1 + ρ * Real.sin A) : dist p c = ρ := by
  have h : dist p c ^ 2 = ρ ^ 2 := by
    rw [E51.ec_dist_sq, hp0, hp1]
    have h2 := Real.cos_sq_add_sin_sq A
    linear_combination (ρ ^ 2) * h2
  exact eq_of_sq_eq dist_nonneg hρ.le h

theorem frac_le_pi (N : ℕ) (hN : 0 < N) (q : ℕ) (hq : q ≤ N) : Real.pi * q / N ≤ Real.pi := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hq' : (q : ℝ) ≤ N := by exact_mod_cast hq
  have hpi := Real.pi_pos
  have h1 : Real.pi * q / N ≤ Real.pi * N / N := by gcongr
  have e : Real.pi * (N : ℝ) / N = Real.pi := by field_simp
  linarith

theorem frac_lt_pi (N : ℕ) (hN : 0 < N) (q : ℕ) (hq : q < N) : Real.pi * q / N < Real.pi := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hq' : (q : ℝ) < N := by exact_mod_cast hq
  have hpi := Real.pi_pos
  have h1 : Real.pi * q / N < Real.pi * N / N := by gcongr
  have e : Real.pi * (N : ℝ) / N = Real.pi := by field_simp
  linarith

/-- The cosine decreases strictly along `π i / N`, `0 ≤ i ≤ N`. -/
theorem cos_frac_lt (N : ℕ) (i j : ℕ) (hij : i < j) (hj : j ≤ N) :
    Real.cos (Real.pi * j / N) < Real.cos (Real.pi * i / N) := by
  have hN : 0 < N := by omega
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hpi := Real.pi_pos
  have h1 : (0 : ℝ) ≤ Real.pi * i / N := by positivity
  have h2 := frac_le_pi N hN j hj
  have hij' : (i : ℝ) < j := by exact_mod_cast hij
  have h3 : Real.pi * (i : ℝ) / N < Real.pi * j / N := by gcongr
  exact Real.cos_lt_cos_of_nonneg_of_le_pi h1 h2 h3

/-- The squared chord lengths `2 ρ² (1 - cos (2 π k / N))` increase strictly for `2 k ≤ N`. -/
theorem chord_strict (N : ℕ) (ρ : ℝ) (hρ : 0 < ρ) (i j : ℕ) (hij : i < j) (hj : 2 * j ≤ N) :
    2 * ρ ^ 2 * (1 - Real.cos (2 * Real.pi * i / N))
      < 2 * ρ ^ 2 * (1 - Real.cos (2 * Real.pi * j / N)) := by
  have h := cos_frac_lt N (2 * i) (2 * j) (by omega) hj
  have e1 : Real.pi * ((2 * i : ℕ) : ℝ) / N = 2 * Real.pi * i / N := by push_cast; ring
  have e2 : Real.pi * ((2 * j : ℕ) : ℝ) / N = 2 * Real.pi * j / N := by push_cast; ring
  rw [e1, e2] at h
  have hρ2 : 0 < ρ ^ 2 := by positivity
  nlinarith

/-- The squared distances `s² + ρ² - 2 ρ s cos (π q / N)` increase strictly for `q ≤ N`. -/
theorem e_strict (N : ℕ) (s ρ : ℝ) (hs : 0 < s) (hρ : 0 < ρ) (i j : ℕ) (hij : i < j)
    (hj : j ≤ N) :
    s ^ 2 + ρ ^ 2 - 2 * ρ * s * Real.cos (Real.pi * i / N)
      < s ^ 2 + ρ ^ 2 - 2 * ρ * s * Real.cos (Real.pi * j / N) := by
  have h := cos_frac_lt N i j hij hj
  have hρs : 0 < ρ * s := mul_pos hρ hs
  nlinarith

/-- Order lemma: `D` increasing values taken from an increasing list `d 1 < ... < d D` are that
list. -/
theorem squeeze (D : ℕ) (d x : ℕ → ℝ)
    (hd : ∀ i j, 1 ≤ i → i < j → j ≤ D → d i < d j)
    (hx : ∀ i j, i < j → j < D → x i < x j)
    (hmem : ∀ k, k < D → ∃ j, 1 ≤ j ∧ j ≤ D ∧ x k = d j) :
    ∀ k, k < D → x k = d (k + 1) := by
  have hdle : ∀ i j, 1 ≤ i → i ≤ j → j ≤ D → d i ≤ d j := by
    intro i j hi hij hj
    rcases Nat.lt_or_eq_of_le hij with h | h
    · exact (hd i j hi h hj).le
    · rw [h]
  have up : ∀ k, k < D → d (k + 1) ≤ x k := by
    intro k
    induction k with
    | zero =>
      intro h
      obtain ⟨j, hj1, hjD, hxj⟩ := hmem 0 h
      rw [hxj]
      exact hdle 1 j le_rfl hj1 hjD
    | succ k ih =>
      intro h
      have ih' := ih (by omega)
      have hlt := hx k (k + 1) (by omega) h
      obtain ⟨j, hj1, hjD, hxj⟩ := hmem (k + 1) h
      rw [hxj]
      by_contra hcon0
      have hcon := not_le.mp hcon0
      have hj : j ≤ k + 1 := by
        by_contra hj0
        have hj' := not_le.mp hj0
        have h5 := hdle (k + 1 + 1) j (by omega) (by omega) hjD
        linarith
      have h6 := hdle j (k + 1) hj1 hj (by omega)
      linarith
  have down : ∀ m, m < D → x (D - 1 - m) ≤ d (D - m) := by
    intro m
    induction m with
    | zero =>
      intro h
      obtain ⟨j, hj1, hjD, hxj⟩ := hmem (D - 1) (by omega)
      show x (D - 1) ≤ d D
      rw [hxj]
      exact hdle j D hj1 hjD le_rfl
    | succ m ih =>
      intro h
      have ih' := ih (by omega)
      have hlt := hx (D - 1 - (m + 1)) (D - 1 - m) (by omega) (by omega)
      obtain ⟨j, hj1, hjD, hxj⟩ := hmem (D - 1 - (m + 1)) (by omega)
      rw [hxj]
      by_contra hcon0
      have hcon := not_le.mp hcon0
      have hj : D - m ≤ j := by
        by_contra hj0
        have hj' := not_le.mp hj0
        have h5 := hdle j (D - (m + 1)) hj1 (by omega) (by omega)
        linarith
      have h6 := hdle (D - m) j (by omega) hj hjD
      rw [hxj] at hlt
      linarith
  intro k hk
  apply le_antisymm
  · have h7 := down (D - 1 - k) (by omega)
    have e1 : D - 1 - (D - 1 - k) = k := by omega
    have e2 : D - (D - 1 - k) = k + 1 := by omega
    rw [e1, e2] at h7
    exact h7
  · exact up k hk

/-- Three consecutive vertices at three consecutive chord lengths force `s = ρ`. -/
theorem three_consec (s ρ x u α : ℝ) (hs : 0 < s) (hρ : 0 < ρ) (hu : Real.cos u ≠ 1)
    (h1 : s ^ 2 + ρ ^ 2 - 2 * ρ * s * Real.cos x = 2 * ρ ^ 2 * (1 - Real.cos α))
    (h2 : s ^ 2 + ρ ^ 2 - 2 * ρ * s * Real.cos (x + u) = 2 * ρ ^ 2 * (1 - Real.cos (α + u)))
    (h3 : s ^ 2 + ρ ^ 2 - 2 * ρ * s * Real.cos (x + u + u)
      = 2 * ρ ^ 2 * (1 - Real.cos (α + u + u))) :
    s = ρ := by
  have e1 : Real.cos x = Real.cos (x + u) * Real.cos u + Real.sin (x + u) * Real.sin u := by
    have h4 := Real.cos_sub (x + u) u
    rw [add_sub_cancel_right] at h4
    exact h4
  have e3 : Real.cos (x + u + u)
      = Real.cos (x + u) * Real.cos u - Real.sin (x + u) * Real.sin u := Real.cos_add (x + u) u
  have f1 : Real.cos α = Real.cos (α + u) * Real.cos u + Real.sin (α + u) * Real.sin u := by
    have h4 := Real.cos_sub (α + u) u
    rw [add_sub_cancel_right] at h4
    exact h4
  have f3 : Real.cos (α + u + u)
      = Real.cos (α + u) * Real.cos u - Real.sin (α + u) * Real.sin u := Real.cos_add (α + u) u
  rw [e1, f1] at h1
  rw [e3, f3] at h3
  have key : (s ^ 2 - ρ ^ 2) * (1 - Real.cos u) = 0 := by
    linear_combination (1 / 2) * h1 + (1 / 2) * h3 - Real.cos u * h2
  have h1u : 1 - Real.cos u ≠ 0 := fun h => hu (by linarith)
  have hsq : s ^ 2 - ρ ^ 2 = 0 := by
    rcases mul_eq_zero.mp key with h | h
    · exact h
    · exact absurd h h1u
  have h5 : (s - ρ) * (s + ρ) = 0 := by linear_combination hsq
  rcases mul_eq_zero.mp h5 with h | h
  · linarith
  · linarith

/-- Two points of a circle symmetric about the direction `ψ` are different when `sin β ≠ 0`. -/
theorem pm_ne (ψ β : ℝ) (hβ : Real.sin β ≠ 0) :
    ¬ (Real.cos (ψ + β) = Real.cos (ψ - β) ∧ Real.sin (ψ + β) = Real.sin (ψ - β)) := by
  rintro ⟨h1, h2⟩
  rw [Real.cos_add, Real.cos_sub] at h1
  rw [Real.sin_add, Real.sin_sub] at h2
  have hcs := Real.cos_sq_add_sin_sq ψ
  have e1 : Real.sin ψ * Real.sin β = 0 := by linarith
  have e2 : Real.cos ψ * Real.sin β = 0 := by linarith
  apply hβ
  linear_combination Real.cos ψ * e2 + Real.sin ψ * e1 - Real.sin β * hcs

/-- If two different vertices are equally far from a point other than the centre, the point is
on a symmetry axis: `y - c = s (cos ψ, sin ψ)` with `s > 0` and `ψ = θ + π h / N`. -/
theorem axis_form (N : ℕ) (hN : 0 < N) (θ a b : ℝ) (i j : ℕ) (hab : a ≠ 0 ∨ b ≠ 0)
    (hne : ¬ (Real.cos (θ + 2 * Real.pi * i / N) = Real.cos (θ + 2 * Real.pi * j / N) ∧
              Real.sin (θ + 2 * Real.pi * i / N) = Real.sin (θ + 2 * Real.pi * j / N)))
    (heq : a * Real.cos (θ + 2 * Real.pi * i / N) + b * Real.sin (θ + 2 * Real.pi * i / N)
         = a * Real.cos (θ + 2 * Real.pi * j / N) + b * Real.sin (θ + 2 * Real.pi * j / N)) :
    ∃ (h : ℤ) (s : ℝ), 0 < s ∧ a = s * Real.cos (θ + Real.pi * h / N) ∧
      b = s * Real.sin (θ + Real.pi * h / N) := by
  have hNr : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  obtain ⟨ψ, hψ⟩ : ∃ ψ : ℝ, ψ = θ + Real.pi * ((i : ℝ) + j) / N := ⟨_, rfl⟩
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = Real.pi * ((i : ℝ) - j) / N := ⟨_, rfl⟩
  have hi : θ + 2 * Real.pi * i / N = ψ + η := by rw [hψ, hη]; ring
  have hj : θ + 2 * Real.pi * j / N = ψ - η := by rw [hψ, hη]; ring
  rw [hi, hj] at hne heq
  rw [Real.cos_add, Real.sin_add, Real.cos_sub, Real.sin_sub] at hne heq
  have hsη : Real.sin η ≠ 0 := by
    intro h0
    apply hne
    rw [h0]
    constructor <;> ring
  have hpar : b * Real.cos ψ = a * Real.sin ψ := by
    have h1 : Real.sin η * (b * Real.cos ψ - a * Real.sin ψ) = 0 := by
      linear_combination (1 / 2) * heq
    rcases mul_eq_zero.mp h1 with h | h
    · exact absurd h hsη
    · linarith
  have hcs := Real.cos_sq_add_sin_sq ψ
  obtain ⟨s0, hs0⟩ : ∃ s0 : ℝ, s0 = a * Real.cos ψ + b * Real.sin ψ := ⟨_, rfl⟩
  have ha : a = s0 * Real.cos ψ := by
    rw [hs0]; linear_combination (-a) * hcs - Real.sin ψ * hpar
  have hb : b = s0 * Real.sin ψ := by
    rw [hs0]; linear_combination (-b) * hcs + Real.cos ψ * hpar
  have hs0ne : s0 ≠ 0 := by
    intro h0
    rw [h0] at ha hb
    rcases hab with h | h
    · exact h (by linarith)
    · exact h (by linarith)
  rcases lt_or_gt_of_ne hs0ne with hneg | hpos
  · have e : θ + Real.pi * (((i : ℤ) + j + N : ℤ) : ℝ) / N = ψ + Real.pi := by
      rw [hψ]; push_cast; field_simp; ring
    refine ⟨(i : ℤ) + j + N, -s0, by linarith, ?_, ?_⟩
    · rw [e, Real.cos_add_pi]; linarith
    · rw [e, Real.sin_add_pi]; linarith
  · have e : θ + Real.pi * (((i : ℤ) + j : ℤ) : ℝ) / N = ψ := by
      rw [hψ]; push_cast; ring
    refine ⟨(i : ℤ) + j, s0, hpos, ?_, ?_⟩
    · rw [e]; exact ha
    · rw [e]; exact hb

/-- A chord between two different vertices `i, j < N` has the length of the chord number `k`
for some `1 ≤ k ≤ N / 2`. -/
theorem chord_fold (N m : ℕ) (hm1 : 1 ≤ m) (hmN : m < N) :
    ∃ k : ℕ, 1 ≤ k ∧ 2 * k ≤ N ∧
      Real.cos (2 * Real.pi * m / N) = Real.cos (2 * Real.pi * k / N) := by
  by_cases h : 2 * m ≤ N
  · exact ⟨m, hm1, h, rfl⟩
  · refine ⟨N - m, by omega, by omega, ?_⟩
    have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have e : 2 * Real.pi * ((N - m : ℕ) : ℝ) / N = 2 * Real.pi - 2 * Real.pi * m / N := by
      rw [Nat.cast_sub (by omega)]; field_simp
    rw [e, Real.cos_two_pi_sub]

theorem chord_index (N : ℕ) (i j : ℕ) (hi : i < N) (hj : j < N) (hij : i ≠ j) :
    ∃ k : ℕ, 1 ≤ k ∧ 2 * k ≤ N ∧
      Real.cos (2 * Real.pi * i / N - 2 * Real.pi * j / N) = Real.cos (2 * Real.pi * k / N) := by
  rcases Nat.lt_or_gt_of_ne hij with h | h
  · obtain ⟨k, hk1, hk2, hk⟩ := chord_fold N (j - i) (by omega) (by omega)
    refine ⟨k, hk1, hk2, ?_⟩
    rw [← hk]
    have e : 2 * Real.pi * (i : ℝ) / N - 2 * Real.pi * j / N
        = -(2 * Real.pi * ((j - i : ℕ) : ℝ) / N) := by
      rw [Nat.cast_sub h.le]; ring
    rw [e, Real.cos_neg]
  · obtain ⟨k, hk1, hk2, hk⟩ := chord_fold N (i - j) (by omega) (by omega)
    refine ⟨k, hk1, hk2, ?_⟩
    rw [← hk]
    have e : 2 * Real.pi * (i : ℝ) / N - 2 * Real.pi * j / N
        = 2 * Real.pi * ((i - j : ℕ) : ℝ) / N := by
      rw [Nat.cast_sub h.le]; ring
    rw [e]

/-- For odd `N` the radius is not a chord length: `cos (2 π k / N) ≠ 1 / 2`. -/
theorem half_not_chord (N : ℕ) (hodd : Odd N) (k : ℕ) :
    Real.cos (2 * Real.pi * k / N) ≠ 1 / 2 := by
  intro h
  rw [← Real.cos_pi_div_three] at h
  have hN0 : 0 < N := hodd.pos
  have hNr : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN0.ne'
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  obtain ⟨m, hm⟩ := hodd
  obtain ⟨l, hl | hl⟩ := Real.cos_eq_cos_iff.mp h
  · have e : Real.pi * (N : ℝ) = Real.pi * (6 * l * N + 6 * k) := by
      have e0 : Real.pi / 3 * (3 * N) = (2 * l * Real.pi + 2 * Real.pi * k / N) * (3 * N) := by
        rw [hl]
      have e1 : Real.pi / 3 * (3 * (N : ℝ)) = Real.pi * N := by ring
      have e2 : (2 * l * Real.pi + 2 * Real.pi * k / N) * (3 * (N : ℝ))
          = Real.pi * (6 * l * N + 6 * k) := by field_simp; ring
      rw [e1, e2] at e0
      exact e0
    have e' : (N : ℝ) = 6 * l * N + 6 * k := mul_left_cancel₀ hpi e
    have e'' : (N : ℤ) = 6 * l * N + 6 * k := by exact_mod_cast e'
    obtain ⟨z, hz⟩ : ∃ z : ℤ, (N : ℤ) = 2 * z := ⟨3 * (l * N + k), by linarith⟩
    omega
  · have e : Real.pi * (N : ℝ) = Real.pi * (6 * l * N - 6 * k) := by
      have e0 : Real.pi / 3 * (3 * N) = (2 * l * Real.pi - 2 * Real.pi * k / N) * (3 * N) := by
        rw [hl]
      have e1 : Real.pi / 3 * (3 * (N : ℝ)) = Real.pi * N := by ring
      have e2 : (2 * l * Real.pi - 2 * Real.pi * k / N) * (3 * (N : ℝ))
          = Real.pi * (6 * l * N - 6 * k) := by field_simp; ring
      rw [e1, e2] at e0
      exact e0
    have e' : (N : ℝ) = 6 * l * N - 6 * k := mul_left_cancel₀ hpi e
    have e'' : (N : ℤ) = 6 * l * N - 6 * k := by exact_mod_cast e'
    obtain ⟨z, hz⟩ : ∃ z : ℤ, (N : ℤ) = 2 * z := ⟨3 * (l * N - k), by linarith⟩
    omega

/-- Every integer index gives a vertex: the point at angle `θ + π n / N`, `n` even, is in `T`. -/
theorem vertex_exists (N : ℕ) (hN : 0 < N) (c : EuclideanSpace ℝ (Fin 2)) (ρ θ : ℝ)
    (T : Finset (EuclideanSpace ℝ (Fin 2)))
    (hT : ∀ p : EuclideanSpace ℝ (Fin 2), p ∈ T ↔ ∃ j : ℕ, j < N ∧
        p 0 = c 0 + ρ * Real.cos (θ + 2 * Real.pi * j / N) ∧
        p 1 = c 1 + ρ * Real.sin (θ + 2 * Real.pi * j / N))
    (n : ℤ) (hn : Even n) :
    ∃ p ∈ T, p 0 = c 0 + ρ * Real.cos (θ + Real.pi * n / N) ∧
      p 1 = c 1 + ρ * Real.sin (θ + Real.pi * n / N) := by
  obtain ⟨m, hm⟩ := hn
  have hNz : (0 : ℤ) < N := by exact_mod_cast hN
  have h0 : 0 ≤ m % (N : ℤ) := Int.emod_nonneg m hNz.ne'
  have h1 : m % (N : ℤ) < N := Int.emod_lt_of_pos m hNz
  obtain ⟨j, hj⟩ : ∃ j : ℕ, (j : ℤ) = m % (N : ℤ) :=
    ⟨(m % (N : ℤ)).toNat, Int.toNat_of_nonneg h0⟩
  have hjN : j < N := by
    have h2 : (j : ℤ) < N := by rw [hj]; exact h1
    exact_mod_cast h2
  obtain ⟨q, hq⟩ : ∃ q : ℤ, m = (j : ℤ) + N * q :=
    ⟨m / N, by rw [hj]; exact (Int.emod_add_mul_ediv m N).symm⟩
  have hNr : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hn' : (n : ℝ) = 2 * ((j : ℝ) + N * (q : ℝ)) := by
    have h3 : n = 2 * ((j : ℤ) + N * q) := by rw [hm]; linarith
    exact_mod_cast h3
  have hang : θ + Real.pi * (n : ℝ) / N = θ + 2 * Real.pi * j / N + (q : ℝ) * (2 * Real.pi) := by
    rw [hn']
    field_simp
    ring
  obtain ⟨p, hp0, hp1⟩ := exists_pt (c 0 + ρ * Real.cos (θ + 2 * Real.pi * j / N))
    (c 1 + ρ * Real.sin (θ + 2 * Real.pi * j / N))
  refine ⟨p, (hT p).mpr ⟨j, hjN, hp0, hp1⟩, ?_, ?_⟩
  · rw [hp0, hang, Real.cos_add_int_mul_two_pi]
  · rw [hp1, hang, Real.sin_add_int_mul_two_pi]

/-- Two different vertices are not both at new distances from `y`, when at most one vertex is.
The point `y` is on the axis of direction `θ + π h / N`, at distance `s` from the centre. -/
theorem not_both_new (N : ℕ) (hN : 0 < N) (c : EuclideanSpace ℝ (Fin 2)) (ρ θ : ℝ) (hρ : 0 < ρ)
    (T : Finset (EuclideanSpace ℝ (Fin 2)))
    (hT : ∀ p : EuclideanSpace ℝ (Fin 2), p ∈ T ↔ ∃ j : ℕ, j < N ∧
        p 0 = c 0 + ρ * Real.cos (θ + 2 * Real.pi * j / N) ∧
        p 1 = c 1 + ρ * Real.sin (θ + 2 * Real.pi * j / N))
    (S : Finset ℝ)
    (hS1 : ∀ δ ∈ S, ∃ k : ℕ, 1 ≤ k ∧ 2 * k ≤ N ∧
        δ ^ 2 = 2 * ρ ^ 2 * (1 - Real.cos (2 * Real.pi * k / N)))
    (y : EuclideanSpace ℝ (Fin 2))
    (hle1 : ∀ a ∈ T.filter (fun v => dist y v ∉ S), ∀ b ∈ T.filter (fun v => dist y v ∉ S), a = b)
    (s : ℝ) (h : ℤ)
    (hy0 : y 0 - c 0 = s * Real.cos (θ + Real.pi * h / N))
    (hy1 : y 1 - c 1 = s * Real.sin (θ + Real.pi * h / N))
    (q1 q2 : ℤ) (he1 : Even (h + q1)) (he2 : Even (h + q2))
    (hne : ¬ (Real.cos (θ + Real.pi * (h + q1 : ℤ) / N) = Real.cos (θ + Real.pi * (h + q2 : ℤ) / N) ∧
              Real.sin (θ + Real.pi * (h + q1 : ℤ) / N) = Real.sin (θ + Real.pi * (h + q2 : ℤ) / N))) :
    (∃ k : ℕ, 1 ≤ k ∧ 2 * k ≤ N ∧ s ^ 2 + ρ ^ 2 - 2 * ρ * s * Real.cos (Real.pi * q1 / N)
        = 2 * ρ ^ 2 * (1 - Real.cos (2 * Real.pi * k / N))) ∨
    (∃ k : ℕ, 1 ≤ k ∧ 2 * k ≤ N ∧ s ^ 2 + ρ ^ 2 - 2 * ρ * s * Real.cos (Real.pi * q2 / N)
        = 2 * ρ ^ 2 * (1 - Real.cos (2 * Real.pi * k / N))) := by
  obtain ⟨p1, hp1T, hp10, hp11⟩ := vertex_exists N hN c ρ θ T hT (h + q1) he1
  obtain ⟨p2, hp2T, hp20, hp21⟩ := vertex_exists N hN c ρ θ T hT (h + q2) he2
  have d1 : dist y p1 ^ 2 = s ^ 2 + ρ ^ 2 - 2 * ρ * s * Real.cos (Real.pi * q1 / N) := by
    rw [dist_sq_axis c y p1 ρ s _ _ hy0 hy1 hp10 hp11]
    have e : θ + Real.pi * ((h + q1 : ℤ) : ℝ) / N - (θ + Real.pi * (h : ℝ) / N)
        = Real.pi * (q1 : ℝ) / N := by push_cast; ring
    rw [e]
  have d2 : dist y p2 ^ 2 = s ^ 2 + ρ ^ 2 - 2 * ρ * s * Real.cos (Real.pi * q2 / N) := by
    rw [dist_sq_axis c y p2 ρ s _ _ hy0 hy1 hp20 hp21]
    have e : θ + Real.pi * ((h + q2 : ℤ) : ℝ) / N - (θ + Real.pi * (h : ℝ) / N)
        = Real.pi * (q2 : ℝ) / N := by push_cast; ring
    rw [e]
  have hp12 : p1 ≠ p2 := by
    intro e
    apply hne
    rw [e] at hp10 hp11
    constructor
    · have e1 : ρ * Real.cos (θ + Real.pi * ((h + q1 : ℤ) : ℝ) / N)
          = ρ * Real.cos (θ + Real.pi * ((h + q2 : ℤ) : ℝ) / N) := by linarith
      exact mul_left_cancel₀ hρ.ne' e1
    · have e1 : ρ * Real.sin (θ + Real.pi * ((h + q1 : ℤ) : ℝ) / N)
          = ρ * Real.sin (θ + Real.pi * ((h + q2 : ℤ) : ℝ) / N) := by linarith
      exact mul_left_cancel₀ hρ.ne' e1
  by_cases hS : dist y p1 ∈ S
  · left
    obtain ⟨k, hk1, hk2, hk⟩ := hS1 _ hS
    exact ⟨k, hk1, hk2, by rw [← d1]; exact hk⟩
  · right
    have hS' : dist y p2 ∈ S := by
      by_contra hS2
      exact hp12 (hle1 p1 (Finset.mem_filter.mpr ⟨hp1T, hS⟩) p2 (Finset.mem_filter.mpr ⟨hp2T, hS2⟩))
    obtain ⟨k, hk1, hk2, hk⟩ := hS1 _ hS'
    exact ⟨k, hk1, hk2, by rw [← d2]; exact hk⟩

/-- A point on a symmetry axis, not the centre and not a vertex, cannot have at most one vertex
at a new distance. -/
theorem axis_contra (N : ℕ) (hN : 8 ≤ N) (c : EuclideanSpace ℝ (Fin 2)) (ρ θ : ℝ) (hρ : 0 < ρ)
    (T : Finset (EuclideanSpace ℝ (Fin 2)))
    (hT : ∀ p : EuclideanSpace ℝ (Fin 2), p ∈ T ↔ ∃ j : ℕ, j < N ∧
        p 0 = c 0 + ρ * Real.cos (θ + 2 * Real.pi * j / N) ∧
        p 1 = c 1 + ρ * Real.sin (θ + 2 * Real.pi * j / N))
    (S : Finset ℝ)
    (hS1 : ∀ δ ∈ S, ∃ k : ℕ, 1 ≤ k ∧ 2 * k ≤ N ∧
        δ ^ 2 = 2 * ρ ^ 2 * (1 - Real.cos (2 * Real.pi * k / N)))
    (y : EuclideanSpace ℝ (Fin 2)) (hyT : y ∉ T)
    (hle1 : ∀ a ∈ T.filter (fun v => dist y v ∉ S), ∀ b ∈ T.filter (fun v => dist y v ∉ S), a = b)
    (s : ℝ) (hs : 0 < s) (h : ℤ)
    (hy0 : y 0 - c 0 = s * Real.cos (θ + Real.pi * h / N))
    (hy1 : y 1 - c 1 = s * Real.sin (θ + Real.pi * h / N)) : False := by
  have hN0 : 0 < N := by omega
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN0
  have hNne : (N : ℝ) ≠ 0 := hNr.ne'
  have hpi := Real.pi_pos
  -- a vertex and its mirror image: the common distance is old
  have pair_old : ∀ q : ℕ, 0 < q → q < N → Even (h + (q : ℤ)) →
      ∃ k : ℕ, 1 ≤ k ∧ 2 * k ≤ N ∧ s ^ 2 + ρ ^ 2 - 2 * ρ * s * Real.cos (Real.pi * q / N)
        = 2 * ρ ^ 2 * (1 - Real.cos (2 * Real.pi * k / N)) := by
    intro q hq0 hqN hev
    have hev' : Even (h + (-(q : ℤ))) := by
      have h2 := Int.even_iff.mp hev
      exact Int.even_iff.mpr (by omega)
    have hne : ¬ (Real.cos (θ + Real.pi * ((h + (q : ℤ) : ℤ) : ℝ) / N)
          = Real.cos (θ + Real.pi * ((h + (-(q : ℤ)) : ℤ) : ℝ) / N) ∧
        Real.sin (θ + Real.pi * ((h + (q : ℤ) : ℤ) : ℝ) / N)
          = Real.sin (θ + Real.pi * ((h + (-(q : ℤ)) : ℤ) : ℝ) / N)) := by
      have e1 : θ + Real.pi * ((h + (q : ℤ) : ℤ) : ℝ) / N
          = (θ + Real.pi * h / N) + Real.pi * q / N := by push_cast; ring
      have e2 : θ + Real.pi * ((h + (-(q : ℤ)) : ℤ) : ℝ) / N
          = (θ + Real.pi * h / N) - Real.pi * q / N := by push_cast; ring
      rw [e1, e2]
      apply pm_ne
      have h3 : 0 < Real.sin (Real.pi * q / N) :=
        Real.sin_pos_of_pos_of_lt_pi (by positivity) (frac_lt_pi N hN0 q hqN)
      exact h3.ne'
    rcases not_both_new N hN0 c ρ θ hρ T hT S hS1 y hle1 s h hy0 hy1 (q : ℤ) (-(q : ℤ))
      hev hev' hne with hh | hh
    · obtain ⟨k, hk1, hk2, hk⟩ := hh
      refine ⟨k, hk1, hk2, ?_⟩
      rw [← hk, Int.cast_natCast]
    · obtain ⟨k, hk1, hk2, hk⟩ := hh
      refine ⟨k, hk1, hk2, ?_⟩
      rw [← hk]
      have e : Real.pi * ((-(q : ℤ) : ℤ) : ℝ) / N = -(Real.pi * (q : ℝ) / N) := by
        push_cast; ring
      rw [e, Real.cos_neg]
  -- the two vertices on the axis (when both exist) are not both new
  have ends : Even h → Even N →
      (∃ k : ℕ, 1 ≤ k ∧ 2 * k ≤ N ∧
        s ^ 2 + ρ ^ 2 - 2 * ρ * s * Real.cos (Real.pi * ((0 : ℕ) : ℝ) / N)
          = 2 * ρ ^ 2 * (1 - Real.cos (2 * Real.pi * k / N))) ∨
      (∃ k : ℕ, 1 ≤ k ∧ 2 * k ≤ N ∧
        s ^ 2 + ρ ^ 2 - 2 * ρ * s * Real.cos (Real.pi * ((N : ℕ) : ℝ) / N)
          = 2 * ρ ^ 2 * (1 - Real.cos (2 * Real.pi * k / N))) := by
    intro hev hNev
    have h2 := Int.even_iff.mp hev
    have h3 := Nat.even_iff.mp hNev
    have he1 : Even (h + (0 : ℤ)) := Int.even_iff.mpr (by omega)
    have he2 : Even (h + (N : ℤ)) := Int.even_iff.mpr (by omega)
    have hne : ¬ (Real.cos (θ + Real.pi * ((h + (0 : ℤ) : ℤ) : ℝ) / N)
          = Real.cos (θ + Real.pi * ((h + (N : ℤ) : ℤ) : ℝ) / N) ∧
        Real.sin (θ + Real.pi * ((h + (0 : ℤ) : ℤ) : ℝ) / N)
          = Real.sin (θ + Real.pi * ((h + (N : ℤ) : ℤ) : ℝ) / N)) := by
      have e1 : θ + Real.pi * ((h + (0 : ℤ) : ℤ) : ℝ) / N = θ + Real.pi * h / N := by
        push_cast; ring
      have e2 : θ + Real.pi * ((h + (N : ℤ) : ℤ) : ℝ) / N = θ + Real.pi * h / N + Real.pi := by
        push_cast; field_simp; ring
      rw [e1, e2, Real.cos_add_pi, Real.sin_add_pi]
      rintro ⟨a1, a2⟩
      have hcs := Real.cos_sq_add_sin_sq (θ + Real.pi * h / N)
      have hc0 : Real.cos (θ + Real.pi * h / N) = 0 := by linarith
      have hs0 : Real.sin (θ + Real.pi * h / N) = 0 := by linarith
      rw [hc0, hs0] at hcs
      norm_num at hcs
    rcases not_both_new N hN0 c ρ θ hρ T hT S hS1 y hle1 s h hy0 hy1 (0 : ℤ) (N : ℤ)
      he1 he2 hne with hh | hh
    · left
      obtain ⟨k, hk1, hk2, hk⟩ := hh
      refine ⟨k, hk1, hk2, ?_⟩
      rw [← hk]
      norm_num
    · right
      obtain ⟨k, hk1, hk2, hk⟩ := hh
      refine ⟨k, hk1, hk2, ?_⟩
      rw [← hk, Int.cast_natCast]
  -- a run of N / 2 consecutive old values
  have hq0 : ∃ q0 : ℕ, q0 ≤ 2 ∧ Even (h + (q0 : ℤ)) ∧ ∀ k, k < N / 2 →
      ∃ j : ℕ, 1 ≤ j ∧ 2 * j ≤ N ∧
        s ^ 2 + ρ ^ 2 - 2 * ρ * s * Real.cos (Real.pi * ((q0 + 2 * k : ℕ) : ℝ) / N)
          = 2 * ρ ^ 2 * (1 - Real.cos (2 * Real.pi * j / N)) := by
    rcases Int.even_or_odd h with hev | hodd
    · have h2 := Int.even_iff.mp hev
      rcases Nat.even_or_odd N with hNev | hNodd
      · have h3 := Nat.even_iff.mp hNev
        rcases ends hev hNev with hh | hh
        · refine ⟨0, by omega, Int.even_iff.mpr (by omega), ?_⟩
          intro k hk
          rcases Nat.eq_zero_or_pos k with hk0 | hkpos
          · rw [hk0]
            exact hh
          · exact pair_old (0 + 2 * k) (by omega) (by omega) (Int.even_iff.mpr (by omega))
        · refine ⟨2, le_rfl, Int.even_iff.mpr (by omega), ?_⟩
          intro k hk
          by_cases hk' : 2 + 2 * k = N
          · rw [hk']
            exact hh
          · exact pair_old (2 + 2 * k) (by omega) (by omega) (Int.even_iff.mpr (by omega))
      · have h3 := Nat.odd_iff.mp hNodd
        refine ⟨2, le_rfl, Int.even_iff.mpr (by omega), ?_⟩
        intro k hk
        exact pair_old (2 + 2 * k) (by omega) (by omega) (Int.even_iff.mpr (by omega))
    · have h2 := Int.odd_iff.mp hodd
      refine ⟨1, by omega, Int.even_iff.mpr (by omega), ?_⟩
      intro k hk
      exact pair_old (1 + 2 * k) (by omega) (by omega) (Int.even_iff.mpr (by omega))
  obtain ⟨q0, hq02, hq0par, hold⟩ := hq0
  have hsq := squeeze (N / 2)
    (fun j : ℕ => 2 * ρ ^ 2 * (1 - Real.cos (2 * Real.pi * (j : ℝ) / N)))
    (fun k : ℕ => s ^ 2 + ρ ^ 2 - 2 * ρ * s * Real.cos (Real.pi * ((q0 + 2 * k : ℕ) : ℝ) / N))
    (by
      intro i j hi hij hj
      exact chord_strict N ρ hρ i j hij (by omega))
    (by
      intro i j hij hj
      exact e_strict N s ρ hs hρ (q0 + 2 * i) (q0 + 2 * j) (by omega) (by omega))
    (by
      intro k hk
      obtain ⟨j, hj1, hj2, hj⟩ := hold k hk
      exact ⟨j, hj1, by omega, hj⟩)
  have h1 : s ^ 2 + ρ ^ 2 - 2 * ρ * s * Real.cos (Real.pi * ((q0 + 2 * 0 : ℕ) : ℝ) / N)
      = 2 * ρ ^ 2 * (1 - Real.cos (2 * Real.pi * ((0 + 1 : ℕ) : ℝ) / N)) := hsq 0 (by omega)
  have h2 : s ^ 2 + ρ ^ 2 - 2 * ρ * s * Real.cos (Real.pi * ((q0 + 2 * 1 : ℕ) : ℝ) / N)
      = 2 * ρ ^ 2 * (1 - Real.cos (2 * Real.pi * ((1 + 1 : ℕ) : ℝ) / N)) := hsq 1 (by omega)
  have h3 : s ^ 2 + ρ ^ 2 - 2 * ρ * s * Real.cos (Real.pi * ((q0 + 2 * 2 : ℕ) : ℝ) / N)
      = 2 * ρ ^ 2 * (1 - Real.cos (2 * Real.pi * ((2 + 1 : ℕ) : ℝ) / N)) := hsq 2 (by omega)
  have a0 : Real.pi * ((q0 + 2 * 0 : ℕ) : ℝ) / N = Real.pi * (q0 : ℝ) / N := by
    push_cast; ring
  have a1 : Real.pi * ((q0 + 2 * 1 : ℕ) : ℝ) / N
      = Real.pi * (q0 : ℝ) / N + 2 * Real.pi / N := by push_cast; ring
  have a2 : Real.pi * ((q0 + 2 * 2 : ℕ) : ℝ) / N
      = Real.pi * (q0 : ℝ) / N + 2 * Real.pi / N + 2 * Real.pi / N := by push_cast; ring
  have b1 : 2 * Real.pi * ((0 + 1 : ℕ) : ℝ) / N = 2 * Real.pi / N := by push_cast; ring
  have b2 : 2 * Real.pi * ((1 + 1 : ℕ) : ℝ) / N = 2 * Real.pi / N + 2 * Real.pi / N := by
    push_cast; ring
  have b3 : 2 * Real.pi * ((2 + 1 : ℕ) : ℝ) / N
      = 2 * Real.pi / N + 2 * Real.pi / N + 2 * Real.pi / N := by push_cast; ring
  rw [a0, b1] at h1
  rw [a1, b2] at h2
  rw [a2, b3] at h3
  have hc12 := cos_frac_lt N 1 2 (by omega) (by omega)
  have hc01 := cos_frac_lt N 0 1 (by omega) (by omega)
  have g2 : Real.pi * ((2 : ℕ) : ℝ) / N = 2 * Real.pi / N := by push_cast; ring
  have g1 : Real.pi * ((1 : ℕ) : ℝ) / N = Real.pi / N := by push_cast; ring
  have g0 : Real.cos (Real.pi * ((0 : ℕ) : ℝ) / N) = 1 := by simp
  rw [g2, g1] at hc12
  rw [g1, g0] at hc01
  have hu : Real.cos (2 * Real.pi / N) ≠ 1 := by
    intro hu1
    linarith
  have hsρ : s = ρ :=
    three_consec s ρ (Real.pi * q0 / N) (2 * Real.pi / N) (2 * Real.pi / N) hs hρ hu h1 h2 h3
  rw [hsρ] at h1 hy0 hy1
  have hcos : Real.cos (Real.pi * q0 / N) = Real.cos (2 * Real.pi / N) := by
    have hρ2 : (2 * ρ ^ 2) ≠ 0 := by positivity
    have h4 : 2 * ρ ^ 2 * (Real.cos (Real.pi * q0 / N) - Real.cos (2 * Real.pi / N)) = 0 := by
      linear_combination (-1 : ℝ) * h1
    rcases mul_eq_zero.mp h4 with h' | h'
    · exact absurd h' hρ2
    · linarith
  clear hold hsq h1 h2 h3 a0 a1 a2
  interval_cases q0
  · rw [g0] at hcos
    exact hu hcos.symm
  · rw [g1] at hcos
    linarith
  · have hev : Even h := by
      have h5 := Int.even_iff.mp hq0par
      exact Int.even_iff.mpr (by omega)
    obtain ⟨p, hpT, hp0, hp1⟩ := vertex_exists N hN0 c ρ θ T hT h hev
    apply hyT
    have hyp : y = p := E51.pt_ext (by rw [hp0]; linarith) (by rw [hp1]; linarith)
    rw [hyp]
    exact hpT

/-- **Core lemma.** Let `T` be the vertex set of a regular `N`-gon, `N ≥ 8`, with centre `c`,
and let `S` be a set of at most `N / 2` numbers all of which are chord lengths of the polygon.
Then every point `y` other than the centre and the vertices has at least two vertices at
distances outside `S`. -/
theorem core_two_new (N : ℕ) (hN : 8 ≤ N) (c : EuclideanSpace ℝ (Fin 2)) (ρ θ : ℝ) (hρ : 0 < ρ)
    (T : Finset (EuclideanSpace ℝ (Fin 2)))
    (hT : ∀ p : EuclideanSpace ℝ (Fin 2), p ∈ T ↔ ∃ j : ℕ, j < N ∧
        p 0 = c 0 + ρ * Real.cos (θ + 2 * Real.pi * j / N) ∧
        p 1 = c 1 + ρ * Real.sin (θ + 2 * Real.pi * j / N))
    (hTc : N / 2 + 2 ≤ T.card)
    (S : Finset ℝ)
    (hS1 : ∀ δ ∈ S, ∃ k : ℕ, 1 ≤ k ∧ 2 * k ≤ N ∧
        δ ^ 2 = 2 * ρ ^ 2 * (1 - Real.cos (2 * Real.pi * k / N)))
    (hS2 : S.card ≤ N / 2)
    (y : EuclideanSpace ℝ (Fin 2)) (hyT : y ∉ T) (hyc : y ≠ c) :
    2 ≤ (T.filter (fun v => dist y v ∉ S)).card := by
  by_contra hcon
  have hle1' : (T.filter (fun v => dist y v ∉ S)).card ≤ 1 := by omega
  have hle1 := Finset.card_le_one.mp hle1'
  have hN0 : 0 < N := by omega
  have hninj : ∃ u ∈ T, ∃ v ∈ T, u ≠ v ∧ dist y u = dist y v := by
    by_contra hinj
    have hold : (T.filter (fun v => dist y v ∈ S)).card ≤ S.card := by
      apply Finset.card_le_card_of_injOn (fun v => dist y v)
      · intro v hv
        exact (Finset.mem_filter.mp (Finset.mem_coe.mp hv)).2
      · intro u hu v hv huv
        by_contra hne
        exact hinj ⟨u, (Finset.mem_filter.mp (Finset.mem_coe.mp hu)).1, v,
          (Finset.mem_filter.mp (Finset.mem_coe.mp hv)).1, hne, huv⟩
    have hsum : (T.filter (fun v => dist y v ∈ S)).card
        + (T.filter (fun v => dist y v ∉ S)).card = T.card :=
      Finset.card_filter_add_card_filter_not (fun v => dist y v ∈ S)
    omega
  obtain ⟨u, hu, v, hv, huv, hd⟩ := hninj
  obtain ⟨i, hi, hu0, hu1⟩ := (hT u).mp hu
  obtain ⟨j, hj, hv0, hv1⟩ := (hT v).mp hv
  have hab : y 0 - c 0 ≠ 0 ∨ y 1 - c 1 ≠ 0 := by
    by_contra hh
    have h0 : y 0 - c 0 = 0 := by
      by_contra h0'
      exact hh (Or.inl h0')
    have h1 : y 1 - c 1 = 0 := by
      by_contra h1'
      exact hh (Or.inr h1')
    exact hyc (E51.pt_ext (by linarith) (by linarith))
  have hne : ¬ (Real.cos (θ + 2 * Real.pi * i / N) = Real.cos (θ + 2 * Real.pi * j / N) ∧
      Real.sin (θ + 2 * Real.pi * i / N) = Real.sin (θ + 2 * Real.pi * j / N)) := by
    rintro ⟨e1, e2⟩
    exact huv (E51.pt_ext (by rw [hu0, hv0, e1]) (by rw [hu1, hv1, e2]))
  have heq : (y 0 - c 0) * Real.cos (θ + 2 * Real.pi * i / N)
        + (y 1 - c 1) * Real.sin (θ + 2 * Real.pi * i / N)
      = (y 0 - c 0) * Real.cos (θ + 2 * Real.pi * j / N)
        + (y 1 - c 1) * Real.sin (θ + 2 * Real.pi * j / N) := by
    have e1 := dist_sq_vertex c y u ρ _ hu0 hu1
    have e2 := dist_sq_vertex c y v ρ _ hv0 hv1
    rw [hd] at e1
    have hρ2 : (2 * ρ) ≠ 0 := by positivity
    have h4 : 2 * ρ * (((y 0 - c 0) * Real.cos (θ + 2 * Real.pi * i / N)
        + (y 1 - c 1) * Real.sin (θ + 2 * Real.pi * i / N))
      - ((y 0 - c 0) * Real.cos (θ + 2 * Real.pi * j / N)
        + (y 1 - c 1) * Real.sin (θ + 2 * Real.pi * j / N))) = 0 := by
      linear_combination e1 - e2
    rcases mul_eq_zero.mp h4 with h' | h'
    · exact absurd h' hρ2
    · linarith
  obtain ⟨h, s, hs, ha, hb⟩ := axis_form N hN0 θ (y 0 - c 0) (y 1 - c 1) i j hab hne heq
  exact axis_contra N hN c ρ θ hρ T hT S hS1 y hyT hle1 s hs h ha hb

/-- A distance attained by a pair of distinct points occurs at least once. -/
theorem one_le_pairMultiplicity (A : Finset (EuclideanSpace ℝ (Fin 2)))
    (p q : EuclideanSpace ℝ (Fin 2)) (hp : p ∈ A) (hq : q ∈ A) (hpq : p ≠ q) :
    1 ≤ OMA.S_erdos_132.pairMultiplicity A (dist p q) := by
  have h1 : (p, q) ∈ A.offDiag.filter (fun e => dist e.1 e.2 = dist p q) :=
    Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr ⟨hp, hq, hpq⟩, rfl⟩
  have h2 : (q, p) ∈ A.offDiag.filter (fun e => dist e.1 e.2 = dist p q) :=
    Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr ⟨hq, hp, hpq.symm⟩, dist_comm q p⟩
  have hne : (p, q) ≠ (q, p) := fun h => hpq (Prod.ext_iff.mp h).1
  have h3 : 1 < (A.offDiag.filter (fun e => dist e.1 e.2 = dist p q)).card :=
    Finset.one_lt_card.mpr ⟨(p, q), h1, (q, p), h2, hne⟩
  have h4 : 1 ≤ (A.offDiag.filter (fun e => dist e.1 e.2 = dist p q)).card / 2 := by omega
  unfold OMA.S_erdos_132.pairMultiplicity
  convert h4

/-- A distance attained by a pair of distinct points and occurring at most `A.card` times is
a rare distance. -/
theorem mem_rareDistances_of (A : Finset (EuclideanSpace ℝ (Fin 2)))
    (p q : EuclideanSpace ℝ (Fin 2)) (hp : p ∈ A) (hq : q ∈ A) (hpq : p ≠ q)
    (hcard : OMA.S_erdos_132.pairMultiplicity A (dist p q) ≤ A.card) :
    dist p q ∈ OMA.S_erdos_132.rareDistances A := by
  unfold OMA.S_erdos_132.rareDistances
  exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr
    ⟨(p, q), Finset.mem_offDiag.mpr ⟨hp, hq, hpq⟩, rfl⟩,
    one_le_pairMultiplicity A p q hp hq hpq, hcard⟩

/-- Two circles with different centres have at most two common points. -/
theorem two_circle_card (c p : EuclideanSpace ℝ (Fin 2)) (hne : c ≠ p) (ρ d : ℝ)
    (B : Finset (EuclideanSpace ℝ (Fin 2)))
    (hB : ∀ q ∈ B, dist q c = ρ ∧ dist q p = d) : B.card ≤ 2 := by
  by_contra hcon
  have h3 : 2 < B.card := by omega
  obtain ⟨q1, h1, q2, h2, q3, h3', h12, h13, h23⟩ := Finset.two_lt_card.mp h3
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := by simp
  have h4 := EuclideanGeometry.eq_of_dist_eq_of_dist_eq_of_finrank_eq_two hfin hne h12
    (hB q1 h1).1 (hB q2 h2).1 (hB q3 h3').1 (hB q1 h1).2 (hB q2 h2).2 (hB q3 h3').2
  rcases h4 with h | h
  · exact h13 h.symm
  · exact h23 h.symm

/-- If every point has at most two partners at distance `d`, then `d` occurs at most `A.card`
times. -/
theorem mult_le_of_two (A : Finset (EuclideanSpace ℝ (Fin 2))) (d : ℝ)
    (h : ∀ p ∈ A, (A.filter (fun q => dist p q = d)).card ≤ 2) :
    OMA.S_erdos_132.pairMultiplicity A d ≤ A.card := by
  have hcard : (A.offDiag.filter (fun e => dist e.1 e.2 = d)).card ≤ 2 * A.card := by
    refine Finset.card_le_mul_card_image_of_maps_to (f := Prod.fst) ?_ 2 ?_
    · intro e he
      exact (Finset.mem_offDiag.mp (Finset.mem_filter.mp he).1).1
    · intro p hp
      refine le_trans ?_ (h p hp)
      apply Finset.card_le_card_of_injOn Prod.snd
      · intro e he
        have he' := Finset.mem_filter.mp (Finset.mem_coe.mp he)
        have he'' := Finset.mem_filter.mp he'.1
        have hmem := Finset.mem_offDiag.mp he''.1
        refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hmem.2.1, ?_⟩)
        rw [← he'.2]
        exact he''.2
      · intro e1 he1 e2 he2 h12
        have h1 := (Finset.mem_filter.mp (Finset.mem_coe.mp he1)).2
        have h2 := (Finset.mem_filter.mp (Finset.mem_coe.mp he2)).2
        exact Prod.ext (by rw [h1, h2]) h12
  have h4 : (A.offDiag.filter (fun e => dist e.1 e.2 = d)).card / 2 ≤ A.card := by omega
  unfold OMA.S_erdos_132.pairMultiplicity
  convert h4

/-- Points of a circle, possibly together with its centre: each point has at most two partners
at a distance `d > 0`, provided `d` is not the radius or the centre is absent. -/
theorem circle_two (A : Finset (EuclideanSpace ℝ (Fin 2))) (c : EuclideanSpace ℝ (Fin 2))
    (ρ d : ℝ) (hρ : 0 < ρ) (hd0 : 0 < d)
    (hA : ∀ p ∈ A, p = c ∨ dist p c = ρ) (hd : d ≠ ρ ∨ c ∉ A) :
    ∀ p ∈ A, (A.filter (fun q => dist p q = d)).card ≤ 2 := by
  intro p hp
  rcases hA p hp with hpc | hpc
  · have hdρ : d ≠ ρ := by
      rcases hd with h | h
      · exact h
      · exact absurd (hpc ▸ hp) h
    have hempty : A.filter (fun q => dist p q = d) = ∅ := by
      apply Finset.filter_false_of_mem
      intro q hq hdist
      rcases hA q hq with hqc | hqc
      · rw [hpc, hqc, dist_self] at hdist
        linarith
      · rw [hpc, dist_comm] at hdist
        exact hdρ (hdist.symm.trans hqc)
    rw [hempty]
    simp
  · have hne : c ≠ p := by
      intro e
      rw [e, dist_self] at hpc
      linarith
    apply two_circle_card c p hne ρ d
    intro q hq
    have hq' := Finset.mem_filter.mp hq
    refine ⟨?_, by rw [dist_comm]; exact hq'.2⟩
    rcases hA q hq'.1 with hqc | hqc
    · exfalso
      have hdρ : d = ρ := by rw [← hq'.2, hqc, hpc]
      rcases hd with h | h
      · exact h hdρ
      · exact h (hqc ▸ hq'.1)
    · exact hqc

/-- In such a set every distance other than the radius is rare. -/
theorem rare_of_circle (A : Finset (EuclideanSpace ℝ (Fin 2))) (c : EuclideanSpace ℝ (Fin 2))
    (ρ : ℝ) (hρ : 0 < ρ) (hA : ∀ p ∈ A, p = c ∨ dist p c = ρ)
    (u v : EuclideanSpace ℝ (Fin 2)) (hu : u ∈ A) (hv : v ∈ A) (huv : u ≠ v)
    (hd : dist u v ≠ ρ ∨ c ∉ A) : dist u v ∈ OMA.S_erdos_132.rareDistances A := by
  have hd0 : 0 < dist u v := dist_pos.mpr huv
  have hm := mult_le_of_two A (dist u v) (circle_two A c ρ (dist u v) hρ hd0 hA hd)
  exact mem_rareDistances_of A u v hu hv huv hm

theorem dset_chord (N K : ℕ) (hK : K ≤ N) (c : EuclideanSpace ℝ (Fin 2)) (ρ θ : ℝ)
    (C : Finset (EuclideanSpace ℝ (Fin 2)))
    (hC : ∀ p : EuclideanSpace ℝ (Fin 2), p ∈ C → ∃ j : ℕ, j < K ∧
        p 0 = c 0 + ρ * Real.cos (θ + 2 * Real.pi * j / N) ∧
        p 1 = c 1 + ρ * Real.sin (θ + 2 * Real.pi * j / N)) :
    ∀ δ ∈ C.offDiag.image (fun p => dist p.1 p.2), ∃ k : ℕ, 1 ≤ k ∧ 2 * k ≤ N ∧
        δ ^ 2 = 2 * ρ ^ 2 * (1 - Real.cos (2 * Real.pi * k / N)) := by
  intro δ hδ
  obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hδ
  obtain ⟨hu, hv, huv⟩ := Finset.mem_offDiag.mp he
  obtain ⟨i, hi, hu0, hu1⟩ := hC e.1 hu
  obtain ⟨j, hj, hv0, hv1⟩ := hC e.2 hv
  have hij : i ≠ j := by
    intro hij
    rw [hij] at hu0 hu1
    exact huv (E51.pt_ext (by rw [hu0, hv0]) (by rw [hu1, hv1]))
  obtain ⟨k, hk1, hk2, hk⟩ := chord_index N i j (by omega) (by omega) hij
  refine ⟨k, hk1, hk2, ?_⟩
  show dist e.1 e.2 ^ 2 = 2 * ρ ^ 2 * (1 - Real.cos (2 * Real.pi * k / N))
  rw [dist_sq_chord c e.1 e.2 ρ _ _ hu0 hu1 hv0 hv1]
  have e' : θ + 2 * Real.pi * i / N - (θ + 2 * Real.pi * j / N)
      = 2 * Real.pi * i / N - 2 * Real.pi * j / N := by ring
  rw [e', hk]

/-- For odd `N` the radius is not a chord length. -/
theorem radius_not_chord (N : ℕ) (hodd : Odd N) (ρ : ℝ) (hρ : 0 < ρ) (k : ℕ) :
    ρ ^ 2 ≠ 2 * ρ ^ 2 * (1 - Real.cos (2 * Real.pi * k / N)) := by
  intro hk
  have hρ2 : ρ ^ 2 ≠ 0 := by positivity
  have h1 : ρ ^ 2 * (Real.cos (2 * Real.pi * k / N) - 1 / 2) = 0 := by
    linear_combination (1 / 2 : ℝ) * hk
  rcases mul_eq_zero.mp h1 with h | h
  · exact hρ2 h
  · exact half_not_chord N hodd k (by linarith)

/-- The conclusion of clause (b) for a set `C` that one more point `w` completes to the vertex
set of a regular polygon with `C.card + 1` vertices: all distances of `C` are rare in
`insert w C`, and every further point has at least two points of `insert w C` at distances that
do not occur in `C`. -/
theorem clauseB_insert (C : Finset (EuclideanSpace ℝ (Fin 2))) (heven : Even C.card)
    (h8 : 8 ≤ C.card)
    (hdist : (C.offDiag.image (fun p => dist p.1 p.2)).card = C.card / 2)
    (w c : EuclideanSpace ℝ (Fin 2)) (ρ θ : ℝ) (hρ : 0 < ρ)
    (hT : ∀ p : EuclideanSpace ℝ (Fin 2), p ∈ insert w C ↔ ∃ j : ℕ, j < C.card + 1 ∧
        p 0 = c 0 + ρ * Real.cos (θ + 2 * Real.pi * j / (C.card + 1 : ℕ)) ∧
        p 1 = c 1 + ρ * Real.sin (θ + 2 * Real.pi * j / (C.card + 1 : ℕ))) :
    2 ≤ (rareDistances (insert w C)).card ∧
      ∀ y ∉ insert w C,
        2 ≤ ((insert w C).filter
          (fun z => dist y z ∉ C.offDiag.image (fun p => dist p.1 p.2))).card := by
  have hNodd : Odd (C.card + 1) := Even.add_one heven
  have hS1 := dset_chord (C.card + 1) (C.card + 1) le_rfl c ρ θ C
    (fun p hp => (hT p).mp (Finset.mem_insert_of_mem hp))
  have hTcard : (C.card + 1) / 2 + 2 ≤ (insert w C).card := by
    have h5 := Finset.card_le_card (Finset.subset_insert w C)
    omega
  have hS2 : (C.offDiag.image (fun p => dist p.1 p.2)).card ≤ (C.card + 1) / 2 := by omega
  have hcirc : ∀ p ∈ insert w C, dist p c = ρ := by
    intro p hp
    obtain ⟨j, hj, hp0, hp1⟩ := (hT p).mp hp
    exact dist_centre c p ρ _ hρ hp0 hp1
  have hcT : c ∉ insert w C := by
    intro h
    have h5 := hcirc c h
    rw [dist_self] at h5
    linarith
  have hρS : ρ ∉ C.offDiag.image (fun p => dist p.1 p.2) := by
    intro hmem
    obtain ⟨k, hk1, hk2, hk⟩ := hS1 _ hmem
    exact radius_not_chord (C.card + 1) hNodd ρ hρ k hk
  constructor
  · have hsub : C.offDiag.image (fun p => dist p.1 p.2) ⊆ rareDistances (insert w C) := by
      intro d hd
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hd
      obtain ⟨hu, hv, huv⟩ := Finset.mem_offDiag.mp he
      exact rare_of_circle (insert w C) c ρ hρ (fun p hp => Or.inr (hcirc p hp)) e.1 e.2
        (Finset.mem_insert_of_mem hu) (Finset.mem_insert_of_mem hv) huv (Or.inr hcT)
    have h5 := Finset.card_le_card hsub
    omega
  · intro y hy
    by_cases hyc : y = c
    · have hallnew : ∀ v ∈ insert w C,
          dist y v ∉ C.offDiag.image (fun p => dist p.1 p.2) := by
        intro v hv hmem
        rw [hyc, dist_comm, hcirc v hv] at hmem
        exact hρS hmem
      rw [Finset.filter_true_of_mem hallnew]
      omega
    · exact core_two_new (C.card + 1) (by omega) c ρ θ hρ (insert w C) hT hTcard _ hS1 hS2
        y hy hyc

/-- The first clause of the step, from the odd case (`E51.R_odd_regular` of PART 1). -/
theorem clauseA :
    ∀ C : Finset (EuclideanSpace ℝ (Fin 2)),
      (∀ c ∈ C, c ∉ convexHull ℝ (↑(C.erase c) : Set (EuclideanSpace ℝ (Fin 2)))) →
      Odd C.card → 9 ≤ C.card →
      (C.offDiag.image (fun p => dist p.1 p.2)).card ≤ C.card / 2 →
      ∀ x ∉ C, 2 ≤ (C.filter (fun c => dist x c ∉ C.offDiag.image (fun p => dist p.1 p.2))).card := by
  intro C hconv hodd h9 hdist x hx
  obtain ⟨c, ρ, θ, hρ, hC⟩ := E51.R_odd_regular C hconv hodd (by omega) hdist
  have hS1 := dset_chord C.card C.card le_rfl c ρ θ C (fun p hp => (hC p).mp hp)
  by_cases hxc : x = c
  · have hall : ∀ v ∈ C, dist x v ∉ C.offDiag.image (fun p => dist p.1 p.2) := by
      intro v hv hmem
      obtain ⟨j, hj, hv0, hv1⟩ := (hC v).mp hv
      have hdv : dist x v = ρ := by
        rw [hxc, dist_comm]
        exact dist_centre c v ρ _ hρ hv0 hv1
      obtain ⟨k, hk1, hk2, hk⟩ := hS1 _ hmem
      rw [hdv] at hk
      exact radius_not_chord C.card hodd ρ hρ k hk
    rw [Finset.filter_true_of_mem hall]
    omega
  · exact core_two_new C.card (by omega) c ρ θ hρ C hC (by omega) _ hS1 hdist x hx hxc

/-- The second clause of the step, from the even case (`E133.rEven` of PART 9). -/
theorem clauseB :
    ∀ C : Finset (EuclideanSpace ℝ (Fin 2)),
      (∀ c ∈ C, c ∉ convexHull ℝ (↑(C.erase c) : Set (EuclideanSpace ℝ (Fin 2)))) →
      Even C.card → 8 ≤ C.card →
      (C.offDiag.image (fun p => dist p.1 p.2)).card = C.card / 2 →
      ∀ x ∉ C, (∀ c ∈ C, dist x c ∈ C.offDiag.image (fun p => dist p.1 p.2)) →
        2 ≤ (rareDistances (insert x C)).card ∧
        ∀ y ∉ insert x C,
          2 ≤ ((insert x C).filter
            (fun z => dist y z ∉ C.offDiag.image (fun p => dist p.1 p.2))).card := by
  intro C hconv heven h8 hdist x hx hall
  rcases E133.rEven C hconv heven h8 hdist with ⟨c, ρ, θ, hρ, hC⟩ | ⟨c, ρ, θ, hρ, hC⟩
  · -- C is a regular polygon with an even number of vertices: x is its centre
    have hS1 := dset_chord C.card C.card le_rfl c ρ θ C (fun p hp => (hC p).mp hp)
    have hxc : x = c := by
      by_contra hxc
      have h2new := core_two_new C.card (by omega) c ρ θ hρ C hC (by omega) _ hS1
        (le_of_eq hdist) x hx hxc
      rw [Finset.filter_false_of_mem (fun v hv => not_not.mpr (hall v hv))] at h2new
      simp at h2new
    have hcirc : ∀ p ∈ C, dist p c = ρ := by
      intro p hp
      obtain ⟨j, hj, hp0, hp1⟩ := (hC p).mp hp
      exact dist_centre c p ρ _ hρ hp0 hp1
    constructor
    · have hsub : (C.offDiag.image (fun p => dist p.1 p.2)).erase ρ
          ⊆ rareDistances (insert x C) := by
        intro d hd
        obtain ⟨hdρ, hdmem⟩ := Finset.mem_erase.mp hd
        obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hdmem
        obtain ⟨hu, hv, huv⟩ := Finset.mem_offDiag.mp he
        apply rare_of_circle (insert x C) c ρ hρ _ e.1 e.2 (Finset.mem_insert_of_mem hu)
          (Finset.mem_insert_of_mem hv) huv (Or.inl hdρ)
        intro p hp
        rcases Finset.mem_insert.mp hp with h | h
        · left
          rw [h, hxc]
        · right
          exact hcirc p h
      have hc1 := Finset.card_le_card hsub
      have hc2 := Finset.pred_card_le_card_erase
        (s := C.offDiag.image (fun p => dist p.1 p.2)) (a := ρ)
      omega
    · intro y hy
      have hyC : y ∉ C := fun h => hy (Finset.mem_insert_of_mem h)
      have hyc : y ≠ c := fun h => hy (by rw [h, hxc]; exact Finset.mem_insert_self _ _)
      have h2new := core_two_new C.card (by omega) c ρ θ hρ C hC (by omega) _ hS1
        (le_of_eq hdist) y hyC hyc
      refine le_trans h2new (Finset.card_le_card ?_)
      exact Finset.filter_subset_filter _ (Finset.subset_insert x C)
  · -- C is a regular polygon with C.card + 1 vertices without its last vertex w: x = w
    obtain ⟨w, hw0, hw1⟩ := exists_pt
      (c 0 + ρ * Real.cos (θ + 2 * Real.pi * (C.card : ℕ) / (C.card + 1 : ℕ)))
      (c 1 + ρ * Real.sin (θ + 2 * Real.pi * (C.card : ℕ) / (C.card + 1 : ℕ)))
    have hT : ∀ p : EuclideanSpace ℝ (Fin 2), p ∈ insert w C ↔ ∃ j : ℕ, j < C.card + 1 ∧
        p 0 = c 0 + ρ * Real.cos (θ + 2 * Real.pi * j / (C.card + 1 : ℕ)) ∧
        p 1 = c 1 + ρ * Real.sin (θ + 2 * Real.pi * j / (C.card + 1 : ℕ)) := by
      intro p
      constructor
      · intro hp
        rcases Finset.mem_insert.mp hp with h | h
        · exact ⟨C.card, by omega, by rw [h, hw0], by rw [h, hw1]⟩
        · obtain ⟨j, hj, hp0, hp1⟩ := (hC p).mp h
          exact ⟨j, by omega, hp0, hp1⟩
      · rintro ⟨j, hj, hp0, hp1⟩
        by_cases hjK : j = C.card
        · rw [hjK] at hp0 hp1
          exact Finset.mem_insert.mpr (Or.inl (E51.pt_ext (by rw [hp0, hw0]) (by rw [hp1, hw1])))
        · exact Finset.mem_insert_of_mem ((hC p).mpr ⟨j, by omega, hp0, hp1⟩)
    obtain ⟨hrare, hnew⟩ := clauseB_insert C heven h8 hdist w c ρ θ hρ hT
    have hxT : x ∈ insert w C := by
      by_contra hxT
      have h2new := hnew x hxT
      have hsub : (insert w C).filter
          (fun v => dist x v ∉ C.offDiag.image (fun p => dist p.1 p.2)) ⊆ {w} := by
        intro v hv
        obtain ⟨hvT, hvnew⟩ := Finset.mem_filter.mp hv
        rcases Finset.mem_insert.mp hvT with h | h
        · exact Finset.mem_singleton.mpr h
        · exact absurd (hall v h) hvnew
      have h6 := Finset.card_le_card hsub
      rw [Finset.card_singleton] at h6
      omega
    have hxw : x = w := by
      rcases Finset.mem_insert.mp hxT with h | h
      · exact h
      · exact absurd h hx
    rw [hxw]
    exact ⟨hrare, hnew⟩

end E59

theorem aux : OMA.R_erdos_132_R1_H1_R1.H3 := ⟨E59.clauseA, E59.clauseB⟩

end OMAP_dc46e94548

theorem OMA.solution : OMA.R_erdos_132_R1_H1_R1_H3_R1.H2 := by
  have h := OMAP_dc46e94548.aux
  exact h.2
