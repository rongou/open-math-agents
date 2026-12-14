-- Credit: @longvvy
import OMAReductions.R_mo_479618_R1

/-!
# Proof of `mo-479618.R1.H1` (Exponential growth on `[29/125, 1 - 1 / √2]`)

We prove that for every `p ∈ [29/125, 1 - 1 / √2]`, the expected row sum `E_S(p, n)` grows at
least as `(2000 / 3156) * (1001 / 1000) ^ n` using a 4-term convex width-3 local potential:

  `φ(a, b, c) = 557 * b + 117 * |a - c| + 138 * |a + c - 2 * b| + 219 * max a (max b c)`

together with the telescoping terms `T₀(a,b,c,d) = a - b - c + d` and
`T₁(a,b,c,d) = |a - b| - 2 * |b - c| + |c - d|`.

The one-step local inequality is cubic in `p`; expanding in the Bernstein basis on `[29/125, 3/10]`
(noting `1 - 1 / √2 < 3/10`) reduces it to 4 `p`-independent piecewise-linear inequalities on `ℝ₊⁴`.
Each is certified by exact integer subgradients and Farkas multipliers on the 21 canonical chambers
of `ℝ₊⁴` (up to reversal symmetry `(a, b, c, d) ↔ (d, c, b, a)`), verified by kernel reduction.
-/

namespace MO479618H1

open OMA.S_mo_479618 OMA.R_mo_479618_R1
open scoped BigOperators

-- ============================================================================
-- Section 1: Local potential, telescoping terms, and linear lower bounds
-- ============================================================================

private noncomputable def phi (a b c : ℝ) : ℝ :=
  557 * b + 117 * |a - c| + 138 * |a + c - 2 * b| + 219 * max a (max b c)

private noncomputable def T0 (a b c d : ℝ) : ℝ := a - b - c + d

private noncomputable def T1 (a b c d : ℝ) : ℝ := |a - b| - 2 * |b - c| + |c - d|

private noncomputable def combR (b : Bool) (x y : ℝ) : ℝ := if b then x + y else |x - y|

private lemma combR_comm (b : Bool) (x y : ℝ) : combR b y x = combR b x y := by
  cases b <;> simp [combR, add_comm, abs_sub_comm]

private lemma phi_symm (a b c : ℝ) : phi c b a = phi a b c := by
  unfold phi
  have hmax : max c (max b a) = max a (max b c) := by
    rw [max_comm b a, ← max_assoc, max_comm c a, max_assoc, max_comm c b]
  rw [abs_sub_comm c a, add_comm c a, hmax]

private lemma phi_zero : phi 0 0 0 = 0 := by
  simp [phi]

private lemma phi_le_sum {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    phi a b c ≤ 1052 * (a + b + c) := by
  unfold phi
  have h1 : |a - c| ≤ a + c := by rw [abs_le]; constructor <;> linarith
  have h2 : |a + c - 2 * b| ≤ a + c + 2 * b := by rw [abs_le]; constructor <;> linarith
  have h3 : max a (max b c) ≤ a + b + c := max_le (by linarith) (max_le (by linarith) (by linarith))
  linarith

private lemma T0_symm (a b c d : ℝ) : T0 d c b a = T0 a b c d := by
  unfold T0; ring

private lemma T1_symm (a b c d : ℝ) : T1 d c b a = T1 a b c d := by
  unfold T1
  rw [abs_sub_comm d c, abs_sub_comm c b, abs_sub_comm b a]
  ring

private lemma phi_ge_lin (y0 y1 y2 : ℝ) (s1 s2 a0 a1 a2 : ℤ)
    (hs1l : -500 ≤ s1) (hs1u : s1 ≤ 500)
    (hs2l : -500 ≤ s2) (hs2u : s2 ≤ 500)
    (ha0 : 0 ≤ a0) (ha1 : 0 ≤ a1) (ha2 : 0 ≤ a2) (hasum : a0 + a1 + a2 = 500) :
    (500 * 557 : ℝ) * y1 + (117 * (s1 : ℝ)) * (y0 - y2) +
      (138 * (s2 : ℝ)) * (y0 + y2 - 2 * y1) +
      219 * ((a0 : ℝ) * y0 + (a1 : ℝ) * y1 + (a2 : ℝ) * y2) ≤
    500 * phi y0 y1 y2 := by
  have hs1r : -(500 : ℝ) ≤ (s1 : ℝ) ∧ (s1 : ℝ) ≤ 500 := ⟨by exact_mod_cast hs1l, by exact_mod_cast hs1u⟩
  have hs2r : -(500 : ℝ) ≤ (s2 : ℝ) ∧ (s2 : ℝ) ≤ 500 := ⟨by exact_mod_cast hs2l, by exact_mod_cast hs2u⟩
  have ha0r : (0 : ℝ) ≤ (a0 : ℝ) := by exact_mod_cast ha0
  have ha1r : (0 : ℝ) ≤ (a1 : ℝ) := by exact_mod_cast ha1
  have ha2r : (0 : ℝ) ≤ (a2 : ℝ) := by exact_mod_cast ha2
  have hasumr : (a0 : ℝ) + (a1 : ℝ) + (a2 : ℝ) = 500 := by exact_mod_cast hasum
  have h1 : (s1 : ℝ) * (y0 - y2) ≤ 500 * |y0 - y2| := by
    rcases le_total 0 (y0 - y2) with h | h
    · rw [abs_of_nonneg h]; nlinarith
    · rw [abs_of_nonpos h]; nlinarith
  have h2 : (s2 : ℝ) * (y0 + y2 - 2 * y1) ≤ 500 * |y0 + y2 - 2 * y1| := by
    rcases le_total 0 (y0 + y2 - 2 * y1) with h | h
    · rw [abs_of_nonneg h]; nlinarith
    · rw [abs_of_nonpos h]; nlinarith
  have hm0 : y0 ≤ max y0 (max y1 y2) := le_max_left _ _
  have hm1 : y1 ≤ max y0 (max y1 y2) := le_trans (le_max_left _ _) (le_max_right _ _)
  have hm2 : y2 ≤ max y0 (max y1 y2) := le_trans (le_max_right _ _) (le_max_right _ _)
  have h3 : (a0 : ℝ) * y0 + (a1 : ℝ) * y1 + (a2 : ℝ) * y2 ≤ 500 * max y0 (max y1 y2) := by
    have p0 := mul_le_mul_of_nonneg_left hm0 ha0r
    have p1 := mul_le_mul_of_nonneg_left hm1 ha1r
    have p2 := mul_le_mul_of_nonneg_left hm2 ha2r
    calc (a0 : ℝ) * y0 + (a1 : ℝ) * y1 + (a2 : ℝ) * y2
        ≤ (a0 : ℝ) * max y0 (max y1 y2) + (a1 : ℝ) * max y0 (max y1 y2) +
          (a2 : ℝ) * max y0 (max y1 y2) := by linarith
      _ = ((a0 : ℝ) + (a1 : ℝ) + (a2 : ℝ)) * max y0 (max y1 y2) := by ring
      _ = 500 * max y0 (max y1 y2) := by rw [hasumr]
  unfold phi
  linarith

-- ============================================================================
-- Section 2: Exact integer Farkas certificate infrastructure
-- ============================================================================

private abbrev Vec4 := ℤ × ℤ × ℤ × ℤ

private def vadd (u v : Vec4) : Vec4 :=
  (u.1 + v.1, u.2.1 + v.2.1, u.2.2.1 + v.2.2.1, u.2.2.2 + v.2.2.2)

private def vsub (u v : Vec4) : Vec4 :=
  (u.1 - v.1, u.2.1 - v.2.1, u.2.2.1 - v.2.2.1, u.2.2.2 - v.2.2.2)

private def vsmul (k : ℤ) (u : Vec4) : Vec4 :=
  (k * u.1, k * u.2.1, k * u.2.2.1, k * u.2.2.2)

private noncomputable def dot4 (v : Vec4) (x : Fin 4 → ℝ) : ℝ :=
  (v.1 : ℝ) * x 0 + (v.2.1 : ℝ) * x 1 + (v.2.2.1 : ℝ) * x 2 + (v.2.2.2 : ℝ) * x 3

private lemma dot4_add (u v : Vec4) (x : Fin 4 → ℝ) :
    dot4 (vadd u v) x = dot4 u x + dot4 v x := by
  simp only [dot4, vadd, Int.cast_add]; ring

private lemma dot4_sub (u v : Vec4) (x : Fin 4 → ℝ) :
    dot4 (vsub u v) x = dot4 u x - dot4 v x := by
  simp only [dot4, vsub, Int.cast_sub]; ring

private lemma dot4_smul (k : ℤ) (u : Vec4) (x : Fin 4 → ℝ) :
    dot4 (vsmul k u) x = (k : ℝ) * dot4 u x := by
  simp only [dot4, vsmul, Int.cast_mul]; ring

private lemma dot4_nonneg (v : Vec4) (x : Fin 4 → ℝ) (hx : ∀ i, 0 ≤ x i)
    (h1 : 0 ≤ v.1) (h2 : 0 ≤ v.2.1) (h3 : 0 ≤ v.2.2.1) (h4 : 0 ≤ v.2.2.2) :
    0 ≤ dot4 v x := by
  unfold dot4
  have hv1 : (0 : ℝ) ≤ (v.1 : ℝ) := by exact_mod_cast h1
  have hv2 : (0 : ℝ) ≤ (v.2.1 : ℝ) := by exact_mod_cast h2
  have hv3 : (0 : ℝ) ≤ (v.2.2.1 : ℝ) := by exact_mod_cast h3
  have hv4 : (0 : ℝ) ≤ (v.2.2.2 : ℝ) := by exact_mod_cast h4
  have := mul_nonneg hv1 (hx 0)
  have := mul_nonneg hv2 (hx 1)
  have := mul_nonneg hv3 (hx 2)
  have := mul_nonneg hv4 (hx 3)
  linarith

private def bwDen : Fin 4 → ℤ
  | ⟨0, _⟩ => 1953125
  | ⟨1, _⟩ => 468750
  | ⟨2, _⟩ => 37500
  | ⟨3, _⟩ => 1000

private def bwNum : Fin 4 → Fin 4 → ℤ
  | ⟨0, _⟩, ⟨0, _⟩ => 884736
  | ⟨0, _⟩, ⟨1, _⟩ => 193536
  | ⟨0, _⟩, ⟨2, _⟩ => 14112
  | ⟨0, _⟩, ⟨3, _⟩ => 343
  | ⟨1, _⟩, ⟨0, _⟩ => 267264
  | ⟨1, _⟩, ⟨1, _⟩ => 66624
  | ⟨1, _⟩, ⟨2, _⟩ => 5453
  | ⟨1, _⟩, ⟨3, _⟩ => 147
  | ⟨2, _⟩, ⟨0, _⟩ => 80736
  | ⟨2, _⟩, ⟨1, _⟩ => 22591
  | ⟨2, _⟩, ⟨2, _⟩ => 2082
  | ⟨2, _⟩, ⟨3, _⟩ => 63
  | ⟨3, _⟩, ⟨0, _⟩ => 24389
  | ⟨3, _⟩, ⟨1, _⟩ => 7569
  | ⟨3, _⟩, ⟨2, _⟩ => 783
  | ⟨3, _⟩, ⟨3, _⟩ => 27

private def boolCount3 (b0 b1 b2 : Bool) : Fin 4 :=
  ⟨b0.toNat + b1.toNat + b2.toNat, by cases b0 <;> cases b1 <;> cases b2 <;> decide⟩

private noncomputable def bernSum (j : Fin 4) (a b c d : ℝ) : ℝ :=
  ∑ b0 : Bool, ∑ b1 : Bool, ∑ b2 : Bool,
    ((bwNum (boolCount3 b0 b1 b2) j : ℝ) / (bwDen j : ℝ)) *
      phi (combR b0 a b) (combR b1 b c) (combR b2 c d)

private def bernGoal (j : Fin 4) (a b c d : ℝ) : Prop :=
  (1001 / 1000 : ℝ) * ((phi a b c + phi b c d) / 2) -
    ((-51 : ℝ) * T0 a b c d + (583 / 5 : ℝ) * T1 a b c d) ≤ bernSum j a b c d

private lemma bernSum_rev (j : Fin 4) (a b c d : ℝ) :
    bernSum j d c b a = bernSum j a b c d := by
  unfold bernSum
  simp only [Fintype.sum_bool]
  simp only [combR_comm, phi_symm, boolCount3, Bool.toNat_true, Bool.toNat_false]
  ring

private lemma bernGoal_rev (j : Fin 4) (a b c d : ℝ) :
    bernGoal j a b c d ↔ bernGoal j d c b a := by
  unfold bernGoal
  rw [bernSum_rev, T0_symm, T1_symm, ← phi_symm a b c, ← phi_symm b c d, add_comm (phi c b a) (phi d c b)]

private structure ChamberSpec where
  ineqs : List Vec4
  e01 : ℤ
  e12 : ℤ
  e23 : ℤ
  e02 : ℤ
  e13 : ℤ
  eL1 : ℤ
  eL2 : ℤ
  m1 : Fin 3
  m2 : Fin 3

private structure OutcomeSG where
  s1 : ℤ
  s2 : ℤ
  a0 : ℤ
  a1 : ℤ
  a2 : ℤ

private structure JCert where
  sg : Fin 8 → OutcomeSG
  mus : List ℤ

private def unitVec : Fin 4 → Vec4
  | ⟨0, _⟩ => (1, 0, 0, 0)
  | ⟨1, _⟩ => (0, 1, 0, 0)
  | ⟨2, _⟩ => (0, 0, 1, 0)
  | ⟨3, _⟩ => (0, 0, 0, 1)

private def y0Vec (spec : ChamberSpec) (b : Bool) : Vec4 :=
  if b then (1, 1, 0, 0) else vsmul spec.e01 (1, -1, 0, 0)

private def y1Vec (spec : ChamberSpec) (b : Bool) : Vec4 :=
  if b then (0, 1, 1, 0) else vsmul spec.e12 (0, 1, -1, 0)

private def y2Vec (spec : ChamberSpec) (b : Bool) : Vec4 :=
  if b then (0, 0, 1, 1) else vsmul spec.e23 (0, 0, 1, -1)

private def phiLinScaled (y0 y1 y2 : Vec4) (sg : OutcomeSG) : Vec4 :=
  vadd (vadd (vsmul (500 * 557) y1) (vsmul (117 * sg.s1) (vsub y0 y2)))
    (vadd (vsmul (138 * sg.s2) (vsub (vadd y0 y2) (vsmul 2 y1)))
      (vsmul 219 (vadd (vadd (vsmul sg.a0 y0) (vsmul sg.a1 y1)) (vsmul sg.a2 y2))))

private def bSumVec (spec : ChamberSpec) : Vec4 :=
  let b1 := vadd (vadd (vsmul 557 (0, 1, 0, 0)) (vsmul (117 * spec.e02) (1, 0, -1, 0)))
    (vadd (vsmul (138 * spec.eL1) (1, -2, 1, 0)) (vsmul 219 (unitVec ⟨spec.m1.1, by omega⟩)))
  let b2 := vadd (vadd (vsmul 557 (0, 0, 1, 0)) (vsmul (117 * spec.e13) (0, 1, 0, -1)))
    (vadd (vsmul (138 * spec.eL2) (0, 1, -2, 1)) (vsmul 219 (unitVec ⟨spec.m2.1 + 1, by omega⟩)))
  vadd b1 b2

private def t1Vec (spec : ChamberSpec) : Vec4 :=
  vadd (vsub (vsmul spec.e01 (1, -1, 0, 0)) (vsmul (2 * spec.e12) (0, 1, -1, 0)))
    (vsmul spec.e23 (0, 0, 1, -1))

private def outIdx (b0 b1 b2 : Bool) : Fin 8 :=
  ⟨b0.toNat * 4 + b1.toNat * 2 + b2.toNat, by cases b0 <;> cases b1 <;> cases b2 <;> decide⟩

private def lhsSumVec (spec : ChamberSpec) (j : Fin 4) (cert : JCert) : Vec4 :=
  let term (b0 b1 b2 : Bool) : Vec4 :=
    vsmul (4 * bwNum (boolCount3 b0 b1 b2) j)
      (phiLinScaled (y0Vec spec b0) (y1Vec spec b1) (y2Vec spec b2) (cert.sg (outIdx b0 b1 b2)))
  vadd (vadd (vadd (term false false false) (term false false true))
             (vadd (term false true false) (term false true true)))
       (vadd (vadd (term true false false) (term true false true))
             (vadd (term true true false) (term true true true)))

private def farkasSumVec : List ℤ → List Vec4 → Vec4
  | m :: ms, v :: vs => vadd (vsmul m v) (farkasSumVec ms vs)
  | _, _ => (0, 0, 0, 0)

private def residualVec (spec : ChamberSpec) (j : Fin 4) (cert : JCert) : Vec4 :=
  let D := bwDen j
  let base := vadd (lhsSumVec spec j cert)
    (vadd (vsmul (-102000 * D) (1, -1, -1, 1)) (vsmul (233200 * D) (t1Vec spec)))
  vsub (vsub base (vsmul (1001 * D) (bSumVec spec)))
    (vsmul (4 * D) (farkasSumVec cert.mus spec.ineqs))

private def checkSG (sg : OutcomeSG) : Bool :=
  decide (-500 ≤ sg.s1) && decide (sg.s1 ≤ 500) &&
  decide (-500 ≤ sg.s2) && decide (sg.s2 ≤ 500) &&
  decide (0 ≤ sg.a0) && decide (0 ≤ sg.a1) && decide (0 ≤ sg.a2) &&
  decide (sg.a0 + sg.a1 + sg.a2 = 500)

private def checkJCert (spec : ChamberSpec) (j : Fin 4) (cert : JCert) : Bool :=
  let r := residualVec spec j cert
  (List.finRange 8).all (fun b => checkSG (cert.sg b)) &&
  decide (cert.mus.length = spec.ineqs.length) &&
  cert.mus.all (fun m => decide (0 ≤ m)) &&
  decide (0 ≤ r.1) && decide (0 ≤ r.2.1) && decide (0 ≤ r.2.2.1) && decide (0 ≤ r.2.2.2)

private def checkAllJ (spec : ChamberSpec) (certs : Fin 4 → JCert) : Bool :=
  checkJCert spec 0 (certs 0) && checkJCert spec 1 (certs 1) &&
  checkJCert spec 2 (certs 2) && checkJCert spec 3 (certs 3)

private lemma checkAllJ_at {spec : ChamberSpec} {certs : Fin 4 → JCert}
    (h : checkAllJ spec certs = true) (j : Fin 4) :
    checkJCert spec j (certs j) = true := by
  unfold checkAllJ at h
  simp only [Bool.and_eq_true] at h
  fin_cases j
  · exact h.1.1.1
  · exact h.1.1.2
  · exact h.1.2
  · exact h.2

private lemma farkasSumVec_nonneg (ms : List ℤ) (vs : List Vec4) (x : Fin 4 → ℝ)
    (hlen : ms.length = vs.length)
    (hms : ∀ m ∈ ms, 0 ≤ m) (hvs : ∀ v ∈ vs, 0 ≤ dot4 v x) :
    0 ≤ dot4 (farkasSumVec ms vs) x := by
  induction ms generalizing vs with
  | nil =>
    cases vs with
    | nil => simp [farkasSumVec, dot4]
    | cons _ _ => simp at hlen
  | cons m ms ih =>
    cases vs with
    | nil => simp at hlen
    | cons v vs =>
      simp only [farkasSumVec, dot4_add, dot4_smul]
      have hm : (0 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hms m (by simp)
      have hv : 0 ≤ dot4 v x := hvs v (by simp)
      have hrest := ih vs (by simpa using hlen) (fun a ha => hms a (by simp [ha]))
        (fun w hw => hvs w (by simp [hw]))
      exact add_nonneg (mul_nonneg hm hv) hrest

private lemma bwNum_nonneg (k j : Fin 4) : (0 : ℝ) ≤ (bwNum k j : ℝ) := by
  fin_cases k <;> fin_cases j <;> norm_num [bwNum]

private lemma bwDen_pos (j : Fin 4) : (0 : ℝ) < (bwDen j : ℝ) := by
  fin_cases j <;> norm_num [bwDen]

private lemma dot4_unitVec (i : Fin 4) (x : Fin 4 → ℝ) : dot4 (unitVec i) x = x i := by
  fin_cases i <;> simp [unitVec, dot4]

private theorem chamber_sound (spec : ChamberSpec) (j : Fin 4) (cert : JCert)
    (hchk : checkJCert spec j cert = true) (x : Fin 4 → ℝ)
    (hx : ∀ i, 0 ≤ x i)
    (hineq : ∀ v ∈ spec.ineqs, 0 ≤ dot4 v x)
    (h01 : |x 0 - x 1| = (spec.e01 : ℝ) * (x 0 - x 1))
    (h12 : |x 1 - x 2| = (spec.e12 : ℝ) * (x 1 - x 2))
    (h23 : |x 2 - x 3| = (spec.e23 : ℝ) * (x 2 - x 3))
    (h02 : |x 0 - x 2| = (spec.e02 : ℝ) * (x 0 - x 2))
    (h13 : |x 1 - x 3| = (spec.e13 : ℝ) * (x 1 - x 3))
    (hL1 : |x 0 + x 2 - 2 * x 1| = (spec.eL1 : ℝ) * (x 0 + x 2 - 2 * x 1))
    (hL2 : |x 1 + x 3 - 2 * x 2| = (spec.eL2 : ℝ) * (x 1 + x 3 - 2 * x 2))
    (hm1 : max (x 0) (max (x 1) (x 2)) = x ⟨spec.m1.1, by omega⟩)
    (hm2 : max (x 1) (max (x 2) (x 3)) = x ⟨spec.m2.1 + 1, by omega⟩) :
    bernGoal j (x 0) (x 1) (x 2) (x 3) := by
  unfold checkJCert at hchk
  dsimp only at hchk
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨⟨⟨⟨⟨⟨hsg, hlen⟩, hmus⟩, hr1⟩, hr2⟩, hr3⟩, hr4⟩ := hchk
  have hDpos : (0 : ℝ) < (bwDen j : ℝ) := bwDen_pos j
  have hMpos : (0 : ℝ) < 2000 * (bwDen j : ℝ) := by positivity
  have hy0 (b : Bool) : dot4 (y0Vec spec b) x = combR b (x 0) (x 1) := by
    cases b
    · simp only [y0Vec, combR, Bool.false_eq_true, ↓reduceIte, dot4_smul]
      simp only [dot4, h01]; push_cast; ring
    · simp only [y0Vec, combR, ↓reduceIte, dot4]; push_cast; ring
  have hy1 (b : Bool) : dot4 (y1Vec spec b) x = combR b (x 1) (x 2) := by
    cases b
    · simp only [y1Vec, combR, Bool.false_eq_true, ↓reduceIte, dot4_smul]
      simp only [dot4, h12]; push_cast; ring
    · simp only [y1Vec, combR, ↓reduceIte, dot4]; push_cast; ring
  have hy2 (b : Bool) : dot4 (y2Vec spec b) x = combR b (x 2) (x 3) := by
    cases b
    · simp only [y2Vec, combR, Bool.false_eq_true, ↓reduceIte, dot4_smul]
      simp only [dot4, h23]; push_cast; ring
    · simp only [y2Vec, combR, ↓reduceIte, dot4]; push_cast; ring
  have hphi_le (b0 b1 b2 : Bool) :
      dot4 (phiLinScaled (y0Vec spec b0) (y1Vec spec b1) (y2Vec spec b2)
        (cert.sg (outIdx b0 b1 b2))) x ≤
      500 * phi (combR b0 (x 0) (x 1)) (combR b1 (x 1) (x 2)) (combR b2 (x 2) (x 3)) := by
    have hcheck := hsg (outIdx b0 b1 b2) (List.mem_finRange _)
    unfold checkSG at hcheck
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcheck
    obtain ⟨⟨⟨⟨⟨⟨⟨hs1l, hs1u⟩, hs2l⟩, hs2u⟩, ha0⟩, ha1⟩, ha2⟩, hasum⟩ := hcheck
    have hlin := phi_ge_lin (combR b0 (x 0) (x 1)) (combR b1 (x 1) (x 2)) (combR b2 (x 2) (x 3))
      _ _ _ _ _ hs1l hs1u hs2l hs2u ha0 ha1 ha2 hasum
    have hdot : dot4 (phiLinScaled (y0Vec spec b0) (y1Vec spec b1) (y2Vec spec b2)
        (cert.sg (outIdx b0 b1 b2))) x =
        (500 * 557 : ℝ) * combR b1 (x 1) (x 2) +
        (117 * ((cert.sg (outIdx b0 b1 b2)).s1 : ℝ)) * (combR b0 (x 0) (x 1) - combR b2 (x 2) (x 3)) +
        (138 * ((cert.sg (outIdx b0 b1 b2)).s2 : ℝ)) *
          (combR b0 (x 0) (x 1) + combR b2 (x 2) (x 3) - 2 * combR b1 (x 1) (x 2)) +
        219 * (((cert.sg (outIdx b0 b1 b2)).a0 : ℝ) * combR b0 (x 0) (x 1) +
          ((cert.sg (outIdx b0 b1 b2)).a1 : ℝ) * combR b1 (x 1) (x 2) +
          ((cert.sg (outIdx b0 b1 b2)).a2 : ℝ) * combR b2 (x 2) (x 3)) := by
      simp only [phiLinScaled, dot4_add, dot4_sub, dot4_smul, hy0, hy1, hy2]
      push_cast; ring
    rw [hdot]; exact hlin
  have hlhs : dot4 (lhsSumVec spec j cert) x ≤ 2000 * (bwDen j : ℝ) * bernSum j (x 0) (x 1) (x 2) (x 3) := by
    have hterm (b0 b1 b2 : Bool) :
        dot4 (vsmul (4 * bwNum (boolCount3 b0 b1 b2) j)
          (phiLinScaled (y0Vec spec b0) (y1Vec spec b1) (y2Vec spec b2)
            (cert.sg (outIdx b0 b1 b2)))) x ≤
        2000 * (bwDen j : ℝ) * (((bwNum (boolCount3 b0 b1 b2) j : ℝ) / (bwDen j : ℝ)) *
          phi (combR b0 (x 0) (x 1)) (combR b1 (x 1) (x 2)) (combR b2 (x 2) (x 3))) := by
      rw [dot4_smul, Int.cast_mul, Int.cast_ofNat]
      have hnn : (0 : ℝ) ≤ 4 * (bwNum (boolCount3 b0 b1 b2) j : ℝ) :=
        mul_nonneg (by norm_num) (bwNum_nonneg _ _)
      have hmul := mul_le_mul_of_nonneg_left (hphi_le b0 b1 b2) hnn
      have hcancel : 2000 * (bwDen j : ℝ) * (((bwNum (boolCount3 b0 b1 b2) j : ℝ) / (bwDen j : ℝ)) *
          phi (combR b0 (x 0) (x 1)) (combR b1 (x 1) (x 2)) (combR b2 (x 2) (x 3))) =
          4 * (bwNum (boolCount3 b0 b1 b2) j : ℝ) *
            (500 * phi (combR b0 (x 0) (x 1)) (combR b1 (x 1) (x 2)) (combR b2 (x 2) (x 3))) := by
        field_simp [hDpos.ne']
        ring
      rw [hcancel]; exact hmul
    unfold lhsSumVec bernSum
    simp only [dot4_add, Fintype.sum_bool, mul_add]
    linarith [hterm false false false, hterm false false true,
      hterm false true false, hterm false true true,
      hterm true false false, hterm true false true,
      hterm true true false, hterm true true true]
  have hbSum : dot4 (bSumVec spec) x = phi (x 0) (x 1) (x 2) + phi (x 1) (x 2) (x 3) := by
    unfold bSumVec phi
    simp only [dot4_add, dot4_smul, dot4_unitVec, hm1, hm2, h02, h13, hL1, hL2]
    simp only [dot4]
    push_cast; ring
  have hT0 : dot4 (1, -1, -1, 1) x = T0 (x 0) (x 1) (x 2) (x 3) := by
    unfold dot4 T0; push_cast; ring
  have hT1 : dot4 (t1Vec spec) x = T1 (x 0) (x 1) (x 2) (x 3) := by
    unfold t1Vec T1
    simp only [dot4_add, dot4_sub, dot4_smul]
    simp only [dot4, h01, h12, h23]
    push_cast; ring
  have hres : 0 ≤ dot4 (residualVec spec j cert) x := dot4_nonneg _ x hx hr1 hr2 hr3 hr4
  have hfark : 0 ≤ dot4 (farkasSumVec cert.mus spec.ineqs) x :=
    farkasSumVec_nonneg _ _ x hlen hmus hineq
  unfold residualVec at hres
  simp only [dot4_sub, dot4_add, dot4_smul, hbSum, hT0, hT1] at hres
  push_cast at hres
  have h4D : (0 : ℝ) ≤ 4 * (bwDen j : ℝ) * dot4 (farkasSumVec cert.mus spec.ineqs) x :=
    mul_nonneg (by positivity) hfark
  unfold bernGoal
  have hscaled : 2000 * (bwDen j : ℝ) *
      ((1001 / 1000 : ℝ) * ((phi (x 0) (x 1) (x 2) + phi (x 1) (x 2) (x 3)) / 2) -
        ((-51 : ℝ) * T0 (x 0) (x 1) (x 2) (x 3) + (583 / 5 : ℝ) * T1 (x 0) (x 1) (x 2) (x 3))) ≤
      2000 * (bwDen j : ℝ) * bernSum j (x 0) (x 1) (x 2) (x 3) := by
    linarith
  exact le_of_mul_le_mul_left hscaled hMpos

-- ============================================================================
-- Section 3: The 21 canonical chamber certificates (verified by `decide`)
-- ============================================================================

private def spec_0 : ChamberSpec :=
  { ineqs := [(1, 0, 0, 0), (-1, 1, 0, 0), (0, -1, 1, 0), (0, 0, -1, 1), (1, -2, 1, 0), (0, 1, -2, 1)]
    e01 := -1, e12 := -1, e23 := -1, e02 := -1, e13 := -1
    eL1 := 1, eL2 := 1, m1 := 2, m2 := 2 }

private def certs_0 : Fin 4 → JCert
  | ⟨0, _⟩ =>
    { sg := fun
      | ⟨0, _⟩ => ⟨-500, -141, 0, 255, 245⟩
      | ⟨1, _⟩ => ⟨-500, 500, 0, 0, 500⟩
      | ⟨2, _⟩ => ⟨-500, -500, 0, 500, 0⟩
      | ⟨3, _⟩ => ⟨-500, -500, 0, 0, 500⟩
      | ⟨4, _⟩ => ⟨500, 500, 500, 0, 0⟩
      | ⟨5, _⟩ => ⟨-500, 500, 0, 0, 500⟩
      | ⟨6, _⟩ => ⟨500, -500, 10, 490, 0⟩
      | ⟨7, _⟩ => ⟨-500, 500, 0, 0, 500⟩
      mus := [0, 0, 0, 0, 0, 0] }
  | ⟨1, _⟩ =>
    { sg := fun
      | ⟨0, _⟩ => ⟨-500, -310, 0, 111, 389⟩
      | ⟨1, _⟩ => ⟨-500, 500, 0, 0, 500⟩
      | ⟨2, _⟩ => ⟨-500, -500, 0, 500, 0⟩
      | ⟨3, _⟩ => ⟨-500, -500, 0, 0, 500⟩
      | ⟨4, _⟩ => ⟨500, 500, 500, 0, 0⟩
      | ⟨5, _⟩ => ⟨-500, 500, 0, 0, 500⟩
      | ⟨6, _⟩ => ⟨-34, -500, 0, 500, 0⟩
      | ⟨7, _⟩ => ⟨-500, 500, 0, 0, 500⟩
      mus := [0, 0, 0, 0, 0, 0] }
  | ⟨2, _⟩ =>
    { sg := fun
      | ⟨0, _⟩ => ⟨-500, -447, 0, 0, 500⟩
      | ⟨1, _⟩ => ⟨-500, 500, 0, 0, 500⟩
      | ⟨2, _⟩ => ⟨-500, -500, 0, 500, 0⟩
      | ⟨3, _⟩ => ⟨-500, -500, 0, 0, 500⟩
      | ⟨4, _⟩ => ⟨490, 500, 500, 0, 0⟩
      | ⟨5, _⟩ => ⟨-500, 500, 0, 0, 500⟩
      | ⟨6, _⟩ => ⟨-500, -500, 0, 500, 0⟩
      | ⟨7, _⟩ => ⟨-500, 500, 0, 0, 500⟩
      mus := [0, 3520, 0, 0, 0, 0] }
  | ⟨3, _⟩ =>
    { sg := fun
      | ⟨0, _⟩ => ⟨-500, -474, 0, 0, 500⟩
      | ⟨1, _⟩ => ⟨-500, 500, 0, 0, 500⟩
      | ⟨2, _⟩ => ⟨-500, -500, 0, 500, 0⟩
      | ⟨3, _⟩ => ⟨-500, -500, 0, 0, 500⟩
      | ⟨4, _⟩ => ⟨224, 500, 500, 0, 0⟩
      | ⟨5, _⟩ => ⟨-500, 500, 0, 0, 500⟩
      | ⟨6, _⟩ => ⟨-500, -500, 0, 500, 0⟩
      | ⟨7, _⟩ => ⟨-500, 500, 0, 0, 500⟩
      mus := [0, 14168, 0, 0, 0, 0] }

private theorem ok_0 : checkAllJ spec_0 certs_0 = true := by decide

private def spec_1 : ChamberSpec :=
  { ineqs := [(1, 0, 0, 0), (-1, 1, 0, 0), (0, -1, 1, 0), (0, 0, -1, 1), (1, -2, 1, 0), (0, -1, 2, -1)]
    e01 := -1, e12 := -1, e23 := -1, e02 := -1, e13 := -1
    eL1 := 1, eL2 := -1, m1 := 2, m2 := 2 }

private def certs_1 : Fin 4 → JCert
  | ⟨0, _⟩ =>
    { sg := fun
      | ⟨0, _⟩ => ⟨-412, -499, 0, 500, 0⟩
      | ⟨1, _⟩ => ⟨-500, 500, 0, 0, 500⟩
      | ⟨2, _⟩ => ⟨500, -500, 0, 500, 0⟩
      | ⟨3, _⟩ => ⟨-500, -500, 0, 0, 500⟩
      | ⟨4, _⟩ => ⟨500, 500, 500, 0, 0⟩
      | ⟨5, _⟩ => ⟨-500, 500, 0, 0, 500⟩
      | ⟨6, _⟩ => ⟨500, -500, 10, 490, 0⟩
      | ⟨7, _⟩ => ⟨-500, -500, 0, 0, 500⟩
      mus := [0, 0, 0, 0, 0, 0] }
  | ⟨1, _⟩ =>
    { sg := fun
      | ⟨0, _⟩ => ⟨-500, -500, 0, 500, 0⟩
      | ⟨1, _⟩ => ⟨-500, 500, 0, 0, 500⟩
      | ⟨2, _⟩ => ⟨329, -500, 0, 500, 0⟩
      | ⟨3, _⟩ => ⟨-500, -500, 0, 0, 500⟩
      | ⟨4, _⟩ => ⟨500, 240, 500, 0, 0⟩
      | ⟨5, _⟩ => ⟨-500, 500, 0, 0, 500⟩
      | ⟨6, _⟩ => ⟨500, -500, 0, 500, 0⟩
      | ⟨7, _⟩ => ⟨-500, -500, 0, 0, 500⟩
      mus := [0, 6260, 0, 0, 0, 0] }
  | ⟨2, _⟩ =>
    { sg := fun
      | ⟨0, _⟩ => ⟨-500, -500, 0, 500, 0⟩
      | ⟨1, _⟩ => ⟨-500, 500, 0, 0, 500⟩
      | ⟨2, _⟩ => ⟨-64, -500, 0, 500, 0⟩
      | ⟨3, _⟩ => ⟨-500, -500, 0, 0, 500⟩
      | ⟨4, _⟩ => ⟨500, 18, 500, 0, 0⟩
      | ⟨5, _⟩ => ⟨-500, 500, 0, 0, 500⟩
      | ⟨6, _⟩ => ⟨500, -500, 0, 500, 0⟩
      | ⟨7, _⟩ => ⟨-500, -500, 0, 0, 500⟩
      mus := [0, 12587, 0, 0, 0, 0] }
  | ⟨3, _⟩ =>
    { sg := fun
      | ⟨0, _⟩ => ⟨-500, -500, 0, 500, 0⟩
      | ⟨1, _⟩ => ⟨-500, 500, 0, 0, 500⟩
      | ⟨2, _⟩ => ⟨-412, -500, 0, 500, 0⟩
      | ⟨3, _⟩ => ⟨-500, -500, 0, 0, 500⟩
      | ⟨4, _⟩ => ⟨500, -177, 500, 0, 0⟩
      | ⟨5, _⟩ => ⟨-500, 500, 0, 0, 500⟩
      | ⟨6, _⟩ => ⟨500, -500, 0, 500, 0⟩
      | ⟨7, _⟩ => ⟨-500, -500, 0, 0, 500⟩
      mus := [0, 18991, 0, 0, 0, 0] }

private theorem ok_1 : checkAllJ spec_1 certs_1 = true := by decide

private def spec_2 : ChamberSpec :=
  { ineqs := [(1, 0, 0, 0), (-1, 1, 0, 0), (0, -1, 1, 0), (0, 0, -1, 1), (-1, 2, -1, 0), (0, 1, -2, 1)]
    e01 := -1, e12 := -1, e23 := -1, e02 := -1, e13 := -1
    eL1 := -1, eL2 := 1, m1 := 2, m2 := 2 }

private def certs_2 : Fin 4 → JCert
  | ⟨0, _⟩ =>
    { sg := fun
      | ⟨0, _⟩ => ⟨-287, 500, 0, 367, 133⟩
      | ⟨1, _⟩ => ⟨-500, 500, 0, 0, 500⟩
      | ⟨2, _⟩ => ⟨500, -500, 0, 500, 0⟩
      | ⟨3, _⟩ => ⟨-500, -500, 0, 0, 500⟩
      | ⟨4, _⟩ => ⟨500, 500, 500, 0, 0⟩
      | ⟨5, _⟩ => ⟨-500, 500, 0, 0, 500⟩
      | ⟨6, _⟩ => ⟨500, -500, 10, 490, 0⟩
      | ⟨7, _⟩ => ⟨-500, -500, 0, 0, 500⟩
      mus := [0, 0, 0, 0, 0, 0] }
  | ⟨1, _⟩ =>
    { sg := fun
      | ⟨0, _⟩ => ⟨-416, 500, 0, 368, 132⟩
      | ⟨1, _⟩ => ⟨-500, 500, 0, 0, 500⟩
      | ⟨2, _⟩ => ⟨500, -500, 0, 500, 0⟩
      | ⟨3, _⟩ => ⟨-500, -500, 0, 0, 500⟩
      | ⟨4, _⟩ => ⟨500, 500, 500, 0, 0⟩
      | ⟨5, _⟩ => ⟨-500, 500, 0, 0, 500⟩
      | ⟨6, _⟩ => ⟨-34, -500, 0, 500, 0⟩
      | ⟨7, _⟩ => ⟨-500, -500, 0, 0, 500⟩
      mus := [0, 0, 0, 0, 0, 0] }
  | ⟨2, _⟩ =>
    { sg := fun
      | ⟨0, _⟩ => ⟨-500, 500, 0, 370, 130⟩
      | ⟨1, _⟩ => ⟨-500, 500, 0, 0, 500⟩
      | ⟨2, _⟩ => ⟨326, -500, 0, 500, 0⟩
      | ⟨3, _⟩ => ⟨-500, -500, 0, 0, 500⟩
      | ⟨4, _⟩ => ⟨500, 500, 500, 0, 0⟩
      | ⟨5, _⟩ => ⟨-500, 500, 0, 0, 500⟩
      | ⟨6, _⟩ => ⟨-344, -500, 0, 500, 0⟩
      | ⟨7, _⟩ => ⟨-500, -500, 0, 0, 500⟩
      mus := [0, 0, 0, 0, 0, 0] }
  | ⟨3, _⟩ =>
    { sg := fun
      | ⟨0, _⟩ => ⟨-500, 500, 0, 371, 129⟩
      | ⟨1, _⟩ => ⟨-500, 500, 0, 0, 500⟩
      | ⟨2, _⟩ => ⟨-68, -500, 0, 500, 0⟩
      | ⟨3, _⟩ => ⟨-500, -500, 0, 0, 500⟩
      | ⟨4, _⟩ => ⟨499, 500, 500, 0, 0⟩
      | ⟨5, _⟩ => ⟨-500, 500, 0, 0, 500⟩
      | ⟨6, _⟩ => ⟨-500, -500, 0, 500, 0⟩
      | ⟨7, _⟩ => ⟨-500, -500, 0, 0, 500⟩
      mus := [0, 0, 0, 0, 0, 0] }

private theorem ok_2 : checkAllJ spec_2 certs_2 = true := by decide

private def spec_3 : ChamberSpec :=
  { ineqs := [(1, 0, 0, 0), (-1, 1, 0, 0), (0, -1, 1, 0), (0, 0, -1, 1), (-1, 2, -1, 0), (0, -1, 2, -1)]
    e01 := -1, e12 := -1, e23 := -1, e02 := -1, e13 := -1
    eL1 := -1, eL2 := -1, m1 := 2, m2 := 2 }

private def certs_3 : Fin 4 → JCert
  | ⟨0, _⟩ =>
    { sg := fun
      | ⟨0, _⟩ => ⟨240, 53, 0, 500, 0⟩
      | ⟨1, _⟩ => ⟨-500, 500, 0, 0, 500⟩
      | ⟨2, _⟩ => ⟨500, -500, 0, 500, 0⟩
      | ⟨3, _⟩ => ⟨-500, -500, 0, 0, 500⟩
      | ⟨4, _⟩ => ⟨500, 500, 500, 0, 0⟩
      | ⟨5, _⟩ => ⟨-500, 500, 0, 0, 500⟩
      | ⟨6, _⟩ => ⟨500, -500, 10, 490, 0⟩
      | ⟨7, _⟩ => ⟨-500, -500, 0, 0, 500⟩
      mus := [0, 0, 0, 0, 0, 0] }
  | ⟨1, _⟩ =>
    { sg := fun
      | ⟨0, _⟩ => ⟨144, 25, 0, 500, 0⟩
      | ⟨1, _⟩ => ⟨-500, 500, 0, 0, 500⟩
      | ⟨2, _⟩ => ⟨500, -500, 0, 500, 0⟩
      | ⟨3, _⟩ => ⟨-500, -500, 0, 0, 500⟩
      | ⟨4, _⟩ => ⟨500, 500, 403, 97, 0⟩
      | ⟨5, _⟩ => ⟨-500, 500, 0, 0, 500⟩
      | ⟨6, _⟩ => ⟨500, -500, 0, 500, 0⟩
      | ⟨7, _⟩ => ⟨-500, -500, 0, 0, 500⟩
      mus := [0, 0, 0, 0, 0, 0] }
  | ⟨2, _⟩ =>
    { sg := fun
      | ⟨0, _⟩ => ⟨33, -9, 0, 500, 0⟩
      | ⟨1, _⟩ => ⟨-500, 500, 0, 0, 500⟩
      | ⟨2, _⟩ => ⟨500, -500, 0, 500, 0⟩
      | ⟨3, _⟩ => ⟨-500, -500, 0, 0, 500⟩
      | ⟨4, _⟩ => ⟨500, 500, 328, 172, 0⟩
      | ⟨5, _⟩ => ⟨-500, 500, 0, 0, 500⟩
      | ⟨6, _⟩ => ⟨500, -500, 0, 500, 0⟩
      | ⟨7, _⟩ => ⟨-500, -500, 0, 0, 500⟩
      mus := [0, 0, 0, 0, 0, 0] }
  | ⟨3, _⟩ =>
    { sg := fun
      | ⟨0, _⟩ => ⟨-4, -127, 0, 500, 0⟩
      | ⟨1, _⟩ => ⟨-500, 500, 0, 0, 500⟩
      | ⟨2, _⟩ => ⟨500, -500, 0, 500, 0⟩
      | ⟨3, _⟩ => ⟨-500, -500, 0, 0, 500⟩
      | ⟨4, _⟩ => ⟨499, 500, 500, 0, 0⟩
      | ⟨5, _⟩ => ⟨-500, 500, 0, 0, 500⟩
      | ⟨6, _⟩ => ⟨-500, -500, 0, 500, 0⟩
      | ⟨7, _⟩ => ⟨-500, -500, 0, 0, 500⟩
      mus := [0, 0, 0, 0, 0, 0] }

private theorem ok_3 : checkAllJ spec_3 certs_3 = true := by decide

private def spec_4 : ChamberSpec :=
  { ineqs := [(1, 0, 0, 0), (-1, 1, 0, 0), (0, -1, 0, 1), (0, 0, 1, -1), (1, -2, 1, 0)]
    e01 := -1, e12 := -1, e23 := 1, e02 := -1, e13 := -1
    eL1 := 1, eL2 := -1, m1 := 2, m2 := 1 }

private def certs_4 : Fin 4 → JCert
  | ⟨0, _⟩ =>
    { sg := fun
      | ⟨0, _⟩ => ⟨-406, -500, 0, 500, 0⟩
      | ⟨1, _⟩ => ⟨-500, 500, 0, 0, 500⟩
      | ⟨2, _⟩ => ⟨500, -500, 0, 500, 0⟩
      | ⟨3, _⟩ => ⟨-500, -500, 0, 0, 500⟩
      | ⟨4, _⟩ => ⟨500, 500, 500, 0, 0⟩
      | ⟨5, _⟩ => ⟨-500, 500, 0, 0, 500⟩
      | ⟨6, _⟩ => ⟨500, -500, 0, 500, 0⟩
      | ⟨7, _⟩ => ⟨-500, -298, 0, 79, 421⟩
      mus := [0, 0, 0, 0, 0] }
  | ⟨1, _⟩ =>
    { sg := fun
      | ⟨0, _⟩ => ⟨-500, -500, 0, 500, 0⟩
      | ⟨1, _⟩ => ⟨-500, 500, 0, 0, 500⟩
      | ⟨2, _⟩ => ⟨379, -500, 0, 500, 0⟩
      | ⟨3, _⟩ => ⟨-500, -500, 0, 0, 500⟩
      | ⟨4, _⟩ => ⟨500, 240, 500, 0, 0⟩
      | ⟨5, _⟩ => ⟨-500, 500, 0, 0, 500⟩
      | ⟨6, _⟩ => ⟨500, -500, 0, 500, 0⟩
      | ⟨7, _⟩ => ⟨-500, 500, 0, 0, 500⟩
      mus := [0, 4863, 0, 0, 0] }
  | ⟨2, _⟩ =>
    { sg := fun
      | ⟨0, _⟩ => ⟨-500, -500, 0, 500, 0⟩
      | ⟨1, _⟩ => ⟨-500, 500, 0, 0, 500⟩
      | ⟨2, _⟩ => ⟨92, -500, 0, 500, 0⟩
      | ⟨3, _⟩ => ⟨-500, -500, 0, 0, 500⟩
      | ⟨4, _⟩ => ⟨500, 18, 500, 0, 0⟩
      | ⟨5, _⟩ => ⟨-500, 500, 0, 0, 500⟩
      | ⟨6, _⟩ => ⟨500, -500, 0, 500, 0⟩
      | ⟨7, _⟩ => ⟨-500, 500, 0, 0, 500⟩
      mus := [0, 12371, 0, 0, 0] }
  | ⟨3, _⟩ =>
    { sg := fun
      | ⟨0, _⟩ => ⟨-500, -500, 0, 500, 0⟩
      | ⟨1, _⟩ => ⟨-500, 500, 0, 0, 500⟩
      | ⟨2, _⟩ => ⟨-161, -500, 0, 500, 0⟩
      | ⟨3, _⟩ => ⟨-500, -500, 0, 0, 500⟩
      | ⟨4, _⟩ => ⟨500, -177, 500, 0, 0⟩
      | ⟨5, _⟩ => ⟨-500, 500, 0, 0, 500⟩
      | ⟨6, _⟩ => ⟨500, -500, 0, 500, 0⟩
      | ⟨7, _⟩ => ⟨-500, 500, 0, 0, 500⟩
      mus := [0, 19577, 0, 0, 0] }

private theorem ok_4 : checkAllJ spec_4 certs_4 = true := by decide

private def spec_5 : ChamberSpec :=
  { ineqs := [(1, 0, 0, 0), (-1, 1, 0, 0), (0, -1, 0, 1), (0, 0, 1, -1), (-1, 2, -1, 0)]
    e01 := -1, e12 := -1, e23 := 1, e02 := -1, e13 := -1
    eL1 := -1, eL2 := -1, m1 := 2, m2 := 1 }

private def certs_5 : Fin 4 → JCert
  | ⟨0, _⟩ =>
    { sg := fun
      | ⟨0, _⟩ => ⟨260, 40, 0, 500, 0⟩
      | ⟨1, _⟩ => ⟨-500, 500, 0, 0, 500⟩
      | ⟨2, _⟩ => ⟨500, -500, 0, 500, 0⟩
      | ⟨3, _⟩ => ⟨-500, -500, 0, 0, 500⟩
      | ⟨4, _⟩ => ⟨500, 500, 500, 0, 0⟩
      | ⟨5, _⟩ => ⟨-500, 500, 0, 0, 500⟩
      | ⟨6, _⟩ => ⟨500, -500, 38, 462, 0⟩
      | ⟨7, _⟩ => ⟨-500, -500, 0, 500, 0⟩
      mus := [0, 0, 0, 0, 0] }
  | ⟨1, _⟩ =>
    { sg := fun
      | ⟨0, _⟩ => ⟨242, -36, 0, 500, 0⟩
      | ⟨1, _⟩ => ⟨-500, 500, 0, 0, 500⟩
      | ⟨2, _⟩ => ⟨500, -500, 0, 500, 0⟩
      | ⟨3, _⟩ => ⟨-500, -500, 0, 0, 500⟩
      | ⟨4, _⟩ => ⟨500, 500, 486, 14, 0⟩
      | ⟨5, _⟩ => ⟨-500, 500, 0, 0, 500⟩
      | ⟨6, _⟩ => ⟨500, -500, 0, 500, 0⟩
      | ⟨7, _⟩ => ⟨-500, -500, 0, 500, 0⟩
      mus := [0, 0, 0, 0, 0] }
  | ⟨2, _⟩ =>
    { sg := fun
      | ⟨0, _⟩ => ⟨225, -125, 0, 500, 0⟩
      | ⟨1, _⟩ => ⟨-500, 500, 0, 0, 500⟩
      | ⟨2, _⟩ => ⟨500, -500, 0, 500, 0⟩
      | ⟨3, _⟩ => ⟨-500, -500, 0, 0, 500⟩
      | ⟨4, _⟩ => ⟨500, 500, 481, 19, 0⟩
      | ⟨5, _⟩ => ⟨-500, 500, 0, 0, 500⟩
      | ⟨6, _⟩ => ⟨500, -500, 0, 500, 0⟩
      | ⟨7, _⟩ => ⟨-500, -500, 0, 500, 0⟩
      mus := [0, 0, 0, 0, 0] }
  | ⟨3, _⟩ =>
    { sg := fun
      | ⟨0, _⟩ => ⟨210, -232, 0, 500, 0⟩
      | ⟨1, _⟩ => ⟨-500, 500, 0, 0, 500⟩
      | ⟨2, _⟩ => ⟨500, -500, 0, 500, 0⟩
      | ⟨3, _⟩ => ⟨-500, -500, 0, 0, 500⟩
      | ⟨4, _⟩ => ⟨500, 500, 493, 7, 0⟩
      | ⟨5, _⟩ => ⟨-500, 500, 0, 0, 500⟩
      | ⟨6, _⟩ => ⟨500, -500, 0, 500, 0⟩
      | ⟨7, _⟩ => ⟨-500, -500, 0, 500, 0⟩
      mus := [0, 0, 0, 0, 0] }

private theorem ok_5 : checkAllJ spec_5 certs_5 = true := by decide

private def spec_6 : ChamberSpec :=
  { ineqs := [(1, 0, 0, 0), (-1, 0, 1, 0), (0, 1, -1, 0), (0, -1, 0, 1)]
    e01 := -1, e12 := 1, e23 := -1, e02 := -1, e13 := -1
    eL1 := -1, eL2 := 1, m1 := 1, m2 := 2 }

private def certs_6 : Fin 4 → JCert
  | ⟨0, _⟩ =>
    { sg := fun
      | ⟨0, _⟩ => ⟨-500, 317, 453, 0, 47⟩
      | ⟨1, _⟩ => ⟨-500, 500, 0, 0, 500⟩
      | ⟨2, _⟩ => ⟨-500, -500, 0, 500, 0⟩
      | ⟨3, _⟩ => ⟨-500, -500, 0, 500, 0⟩
      | ⟨4, _⟩ => ⟨500, 500, 500, 0, 0⟩
      | ⟨5, _⟩ => ⟨-500, 500, 500, 0, 0⟩
      | ⟨6, _⟩ => ⟨500, -500, 0, 500, 0⟩
      | ⟨7, _⟩ => ⟨-500, 500, 0, 0, 500⟩
      mus := [0, 0, 524, 0] }
  | ⟨1, _⟩ =>
    { sg := fun
      | ⟨0, _⟩ => ⟨-500, 183, 500, 0, 0⟩
      | ⟨1, _⟩ => ⟨-500, 500, 0, 0, 500⟩
      | ⟨2, _⟩ => ⟨-500, -500, 0, 500, 0⟩
      | ⟨3, _⟩ => ⟨-500, -500, 0, 500, 0⟩
      | ⟨4, _⟩ => ⟨500, 500, 20, 0, 480⟩
      | ⟨5, _⟩ => ⟨-500, 500, 500, 0, 0⟩
      | ⟨6, _⟩ => ⟨500, -500, 500, 0, 0⟩
      | ⟨7, _⟩ => ⟨-500, 361, 0, 0, 500⟩
      mus := [0, 0, 0, 0] }
  | ⟨2, _⟩ =>
    { sg := fun
      | ⟨0, _⟩ => ⟨-500, 345, 500, 0, 0⟩
      | ⟨1, _⟩ => ⟨-500, 500, 0, 345, 155⟩
      | ⟨2, _⟩ => ⟨-500, -500, 0, 500, 0⟩
      | ⟨3, _⟩ => ⟨-500, -500, 0, 500, 0⟩
      | ⟨4, _⟩ => ⟨500, 500, 0, 0, 500⟩
      | ⟨5, _⟩ => ⟨-500, 500, 500, 0, 0⟩
      | ⟨6, _⟩ => ⟨500, -169, 500, 0, 0⟩
      | ⟨7, _⟩ => ⟨-500, 500, 0, 0, 500⟩
      mus := [0, 0, 0, 0] }
  | ⟨3, _⟩ =>
    { sg := fun
      | ⟨0, _⟩ => ⟨-500, 461, 500, 0, 0⟩
      | ⟨1, _⟩ => ⟨-500, 500, 0, 500, 0⟩
      | ⟨2, _⟩ => ⟨-370, -449, 0, 500, 0⟩
      | ⟨3, _⟩ => ⟨-500, -500, 0, 500, 0⟩
      | ⟨4, _⟩ => ⟨500, 500, 0, 0, 500⟩
      | ⟨5, _⟩ => ⟨-500, 500, 500, 0, 0⟩
      | ⟨6, _⟩ => ⟨500, 500, 500, 0, 0⟩
      | ⟨7, _⟩ => ⟨-500, -500, 0, 0, 500⟩
      mus := [0, 0, 0, 0] }

private theorem ok_6 : checkAllJ spec_6 certs_6 = true := by decide

private def spec_7 : ChamberSpec :=
  { ineqs := [(1, 0, 0, 0), (-1, 0, 1, 0), (0, 0, -1, 1), (0, 1, 0, -1)]
    e01 := -1, e12 := 1, e23 := -1, e02 := -1, e13 := 1
    eL1 := -1, eL2 := 1, m1 := 1, m2 := 0 }

private def certs_7 : Fin 4 → JCert
  | ⟨0, _⟩ =>
    { sg := fun
      | ⟨0, _⟩ => ⟨141, -500, 500, 0, 0⟩
      | ⟨1, _⟩ => ⟨-500, 500, 0, 0, 500⟩
      | ⟨2, _⟩ => ⟨500, -500, 0, 500, 0⟩
      | ⟨3, _⟩ => ⟨-500, -500, 0, 500, 0⟩
      | ⟨4, _⟩ => ⟨500, 500, 500, 0, 0⟩
      | ⟨5, _⟩ => ⟨500, 500, 500, 0, 0⟩
      | ⟨6, _⟩ => ⟨500, -500, 0, 500, 0⟩
      | ⟨7, _⟩ => ⟨-154, -500, 0, 0, 500⟩
      mus := [0, 0, 524, 0] }
  | ⟨1, _⟩ =>
    { sg := fun
      | ⟨0, _⟩ => ⟨141, -500, 500, 0, 0⟩
      | ⟨1, _⟩ => ⟨-500, 467, 0, 0, 500⟩
      | ⟨2, _⟩ => ⟨500, -500, 0, 500, 0⟩
      | ⟨3, _⟩ => ⟨-500, -500, 0, 500, 0⟩
      | ⟨4, _⟩ => ⟨500, 500, 40, 460, 0⟩
      | ⟨5, _⟩ => ⟨500, 500, 500, 0, 0⟩
      | ⟨6, _⟩ => ⟨500, -500, 500, 0, 0⟩
      | ⟨7, _⟩ => ⟨500, -500, 500, 0, 0⟩
      mus := [0, 0, 0, 0] }
  | ⟨2, _⟩ =>
    { sg := fun
      | ⟨0, _⟩ => ⟨256, -500, 500, 0, 0⟩
      | ⟨1, _⟩ => ⟨-500, 357, 0, 334, 166⟩
      | ⟨2, _⟩ => ⟨500, -500, 0, 500, 0⟩
      | ⟨3, _⟩ => ⟨-500, -500, 0, 500, 0⟩
      | ⟨4, _⟩ => ⟨500, 500, 0, 0, 500⟩
      | ⟨5, _⟩ => ⟨500, 500, 500, 0, 0⟩
      | ⟨6, _⟩ => ⟨500, -500, 500, 0, 0⟩
      | ⟨7, _⟩ => ⟨500, -500, 0, 500, 0⟩
      mus := [0, 0, 0, 0] }
  | ⟨3, _⟩ =>
    { sg := fun
      | ⟨0, _⟩ => ⟨500, -500, 500, 0, 0⟩
      | ⟨1, _⟩ => ⟨-500, 500, 0, 500, 0⟩
      | ⟨2, _⟩ => ⟨500, -488, 0, 500, 0⟩
      | ⟨3, _⟩ => ⟨-500, -500, 0, 500, 0⟩
      | ⟨4, _⟩ => ⟨500, 422, 0, 0, 500⟩
      | ⟨5, _⟩ => ⟨500, 500, 500, 0, 0⟩
      | ⟨6, _⟩ => ⟨500, 500, 500, 0, 0⟩
      | ⟨7, _⟩ => ⟨454, -500, 0, 0, 500⟩
      mus := [0, 0, 0, 0] }

private theorem ok_7 : checkAllJ spec_7 certs_7 = true := by decide

private def spec_8 : ChamberSpec :=
  { ineqs := [(1, 0, 0, 0), (-1, 0, 0, 1), (0, 1, 0, -1), (0, -1, 1, 0), (1, -2, 1, 0)]
    e01 := -1, e12 := -1, e23 := 1, e02 := -1, e13 := 1
    eL1 := 1, eL2 := -1, m1 := 2, m2 := 1 }

private def certs_8 : Fin 4 → JCert
  | ⟨0, _⟩ =>
    { sg := fun
      | ⟨0, _⟩ => ⟨-500, -164, 0, 348, 152⟩
      | ⟨1, _⟩ => ⟨-500, 500, 0, 0, 500⟩
      | ⟨2, _⟩ => ⟨-500, -500, 0, 500, 0⟩
      | ⟨3, _⟩ => ⟨-500, -500, 0, 0, 500⟩
      | ⟨4, _⟩ => ⟨500, 500, 500, 0, 0⟩
      | ⟨5, _⟩ => ⟨-500, 500, 0, 0, 500⟩
      | ⟨6, _⟩ => ⟨500, -500, 38, 462, 0⟩
      | ⟨7, _⟩ => ⟨-500, -500, 0, 500, 0⟩
      mus := [0, 0, 0, 0, 0] }
  | ⟨1, _⟩ =>
    { sg := fun
      | ⟨0, _⟩ => ⟨-500, -327, 0, 254, 246⟩
      | ⟨1, _⟩ => ⟨-500, 500, 0, 0, 500⟩
      | ⟨2, _⟩ => ⟨-500, -500, 0, 500, 0⟩
      | ⟨3, _⟩ => ⟨-500, -500, 0, 0, 500⟩
      | ⟨4, _⟩ => ⟨474, 500, 500, 0, 0⟩
      | ⟨5, _⟩ => ⟨-500, 500, 0, 0, 500⟩
      | ⟨6, _⟩ => ⟨500, -500, 0, 500, 0⟩
      | ⟨7, _⟩ => ⟨-500, -500, 0, 500, 0⟩
      mus := [0, 0, 0, 0, 0] }
  | ⟨2, _⟩ =>
    { sg := fun
      | ⟨0, _⟩ => ⟨-500, -500, 0, 157, 343⟩
      | ⟨1, _⟩ => ⟨-500, 479, 0, 0, 500⟩
      | ⟨2, _⟩ => ⟨-500, -500, 0, 500, 0⟩
      | ⟨3, _⟩ => ⟨-500, -500, 0, 0, 500⟩
      | ⟨4, _⟩ => ⟨464, 500, 500, 0, 0⟩
      | ⟨5, _⟩ => ⟨-500, 500, 0, 0, 500⟩
      | ⟨6, _⟩ => ⟨500, -500, 0, 500, 0⟩
      | ⟨7, _⟩ => ⟨-500, -500, 0, 500, 0⟩
      mus := [0, 0, 0, 0, 0] }
  | ⟨3, _⟩ =>
    { sg := fun
      | ⟨0, _⟩ => ⟨-500, -500, 0, 207, 293⟩
      | ⟨1, _⟩ => ⟨-500, 148, 0, 0, 500⟩
      | ⟨2, _⟩ => ⟨-500, -500, 0, 500, 0⟩
      | ⟨3, _⟩ => ⟨-500, -500, 0, 0, 500⟩
      | ⟨4, _⟩ => ⟨500, 500, 493, 7, 0⟩
      | ⟨5, _⟩ => ⟨-500, 500, 0, 0, 500⟩
      | ⟨6, _⟩ => ⟨500, -500, 0, 500, 0⟩
      | ⟨7, _⟩ => ⟨-500, -500, 0, 500, 0⟩
      mus := [0, 0, 0, 0, 0] }

private theorem ok_8 : checkAllJ spec_8 certs_8 = true := by decide

private def spec_9 : ChamberSpec :=
  { ineqs := [(1, 0, 0, 0), (-1, 0, 0, 1), (0, 1, 0, -1), (0, -1, 1, 0), (-1, 2, -1, 0)]
    e01 := -1, e12 := -1, e23 := 1, e02 := -1, e13 := 1
    eL1 := -1, eL2 := -1, m1 := 2, m2 := 1 }

private def certs_9 : Fin 4 → JCert
  | ⟨0, _⟩ =>
    { sg := fun
      | ⟨0, _⟩ => ⟨-303, 500, 11, 489, 0⟩
      | ⟨1, _⟩ => ⟨-500, 500, 0, 0, 500⟩
      | ⟨2, _⟩ => ⟨500, -500, 0, 500, 0⟩
      | ⟨3, _⟩ => ⟨-500, -500, 0, 0, 500⟩
      | ⟨4, _⟩ => ⟨500, 500, 500, 0, 0⟩
      | ⟨5, _⟩ => ⟨-500, 500, 0, 0, 500⟩
      | ⟨6, _⟩ => ⟨500, -500, 38, 462, 0⟩
      | ⟨7, _⟩ => ⟨-500, -500, 0, 500, 0⟩
      mus := [0, 0, 0, 0, 0] }
  | ⟨1, _⟩ =>
    { sg := fun
      | ⟨0, _⟩ => ⟨-364, 478, 0, 500, 0⟩
      | ⟨1, _⟩ => ⟨-500, 500, 0, 0, 500⟩
      | ⟨2, _⟩ => ⟨500, -500, 0, 500, 0⟩
      | ⟨3, _⟩ => ⟨-500, -500, 0, 0, 500⟩
      | ⟨4, _⟩ => ⟨500, 500, 486, 14, 0⟩
      | ⟨5, _⟩ => ⟨-500, 500, 0, 0, 500⟩
      | ⟨6, _⟩ => ⟨500, -500, 0, 500, 0⟩
      | ⟨7, _⟩ => ⟨-500, -500, 0, 500, 0⟩
      mus := [0, 0, 0, 0, 0] }
  | ⟨2, _⟩ =>
    { sg := fun
      | ⟨0, _⟩ => ⟨-440, 439, 0, 500, 0⟩
      | ⟨1, _⟩ => ⟨-500, 500, 0, 0, 500⟩
      | ⟨2, _⟩ => ⟨500, -500, 0, 500, 0⟩
      | ⟨3, _⟩ => ⟨-500, -500, 0, 0, 500⟩
      | ⟨4, _⟩ => ⟨500, 500, 481, 19, 0⟩
      | ⟨5, _⟩ => ⟨-500, 500, 0, 0, 500⟩
      | ⟨6, _⟩ => ⟨500, -500, 0, 500, 0⟩
      | ⟨7, _⟩ => ⟨-500, -500, 0, 500, 0⟩
      mus := [0, 0, 0, 0, 0] }
  | ⟨3, _⟩ =>
    { sg := fun
      | ⟨0, _⟩ => ⟨-500, 386, 0, 500, 0⟩
      | ⟨1, _⟩ => ⟨-500, 500, 0, 0, 500⟩
      | ⟨2, _⟩ => ⟨453, -500, 0, 500, 0⟩
      | ⟨3, _⟩ => ⟨-500, -500, 0, 0, 500⟩
      | ⟨4, _⟩ => ⟨500, 500, 493, 7, 0⟩
      | ⟨5, _⟩ => ⟨-500, 500, 0, 0, 500⟩
      | ⟨6, _⟩ => ⟨500, -500, 0, 500, 0⟩
      | ⟨7, _⟩ => ⟨-500, -500, 0, 500, 0⟩
      mus := [0, 0, 0, 0, 0] }

private theorem ok_9 : checkAllJ spec_9 certs_9 = true := by decide

private def spec_10 : ChamberSpec :=
  { ineqs := [(1, 0, 0, 0), (-1, 0, 0, 1), (0, 0, 1, -1), (0, 1, -1, 0), (0, 1, -2, 1)]
    e01 := -1, e12 := 1, e23 := 1, e02 := -1, e13 := 1
    eL1 := -1, eL2 := 1, m1 := 1, m2 := 0 }

private def certs_10 : Fin 4 → JCert
  | ⟨0, _⟩ =>
    { sg := fun
      | ⟨0, _⟩ => ⟨500, -164, 152, 348, 0⟩
      | ⟨1, _⟩ => ⟨-500, 500, 0, 0, 500⟩
      | ⟨2, _⟩ => ⟨500, -500, 0, 500, 0⟩
      | ⟨3, _⟩ => ⟨-500, -500, 0, 462, 38⟩
      | ⟨4, _⟩ => ⟨500, 500, 500, 0, 0⟩
      | ⟨5, _⟩ => ⟨500, 500, 500, 0, 0⟩
      | ⟨6, _⟩ => ⟨500, -500, 500, 0, 0⟩
      | ⟨7, _⟩ => ⟨500, -500, 0, 500, 0⟩
      mus := [0, 0, 0, 0, 0] }
  | ⟨1, _⟩ =>
    { sg := fun
      | ⟨0, _⟩ => ⟨500, -339, 265, 235, 0⟩
      | ⟨1, _⟩ => ⟨-500, 500, 0, 0, 500⟩
      | ⟨2, _⟩ => ⟨500, -500, 0, 500, 0⟩
      | ⟨3, _⟩ => ⟨-500, -500, 0, 500, 0⟩
      | ⟨4, _⟩ => ⟨500, 500, 500, 0, 0⟩
      | ⟨5, _⟩ => ⟨500, 500, 500, 0, 0⟩
      | ⟨6, _⟩ => ⟨500, -500, 500, 0, 0⟩
      | ⟨7, _⟩ => ⟨500, -500, 0, 500, 0⟩
      mus := [0, 879, 0, 0, 0] }
  | ⟨2, _⟩ =>
    { sg := fun
      | ⟨0, _⟩ => ⟨500, -500, 343, 157, 0⟩
      | ⟨1, _⟩ => ⟨-500, 500, 0, 0, 500⟩
      | ⟨2, _⟩ => ⟨500, -500, 0, 500, 0⟩
      | ⟨3, _⟩ => ⟨-405, -500, 0, 500, 0⟩
      | ⟨4, _⟩ => ⟨500, 479, 500, 0, 0⟩
      | ⟨5, _⟩ => ⟨500, 500, 500, 0, 0⟩
      | ⟨6, _⟩ => ⟨500, -500, 500, 0, 0⟩
      | ⟨7, _⟩ => ⟨500, -500, 0, 500, 0⟩
      mus := [0, 0, 0, 0, 0] }
  | ⟨3, _⟩ =>
    { sg := fun
      | ⟨0, _⟩ => ⟨500, -500, 293, 207, 0⟩
      | ⟨1, _⟩ => ⟨-500, 500, 0, 7, 493⟩
      | ⟨2, _⟩ => ⟨500, -500, 0, 500, 0⟩
      | ⟨3, _⟩ => ⟨-500, -500, 0, 500, 0⟩
      | ⟨4, _⟩ => ⟨500, 148, 500, 0, 0⟩
      | ⟨5, _⟩ => ⟨500, 500, 500, 0, 0⟩
      | ⟨6, _⟩ => ⟨500, -500, 500, 0, 0⟩
      | ⟨7, _⟩ => ⟨500, -500, 0, 500, 0⟩
      mus := [0, 0, 0, 0, 0] }

private theorem ok_10 : checkAllJ spec_10 certs_10 = true := by decide

private def spec_11 : ChamberSpec :=
  { ineqs := [(1, 0, 0, 0), (-1, 0, 0, 1), (0, 0, 1, -1), (0, 1, -1, 0), (0, -1, 2, -1)]
    e01 := -1, e12 := 1, e23 := 1, e02 := -1, e13 := 1
    eL1 := -1, eL2 := -1, m1 := 1, m2 := 0 }

private def certs_11 : Fin 4 → JCert
  | ⟨0, _⟩ =>
    { sg := fun
      | ⟨0, _⟩ => ⟨-20, 500, 11, 489, 0⟩
      | ⟨1, _⟩ => ⟨-500, 500, 0, 0, 500⟩
      | ⟨2, _⟩ => ⟨500, -500, 0, 500, 0⟩
      | ⟨3, _⟩ => ⟨-500, -500, 0, 462, 38⟩
      | ⟨4, _⟩ => ⟨500, 500, 500, 0, 0⟩
      | ⟨5, _⟩ => ⟨500, 500, 500, 0, 0⟩
      | ⟨6, _⟩ => ⟨500, -500, 500, 0, 0⟩
      | ⟨7, _⟩ => ⟨500, -500, 0, 500, 0⟩
      mus := [0, 0, 0, 0, 0] }
  | ⟨1, _⟩ =>
    { sg := fun
      | ⟨0, _⟩ => ⟨33, 478, 0, 500, 0⟩
      | ⟨1, _⟩ => ⟨-500, 500, 0, 0, 500⟩
      | ⟨2, _⟩ => ⟨500, -500, 0, 500, 0⟩
      | ⟨3, _⟩ => ⟨-500, -500, 0, 500, 0⟩
      | ⟨4, _⟩ => ⟨500, 500, 500, 0, 0⟩
      | ⟨5, _⟩ => ⟨500, 500, 500, 0, 0⟩
      | ⟨6, _⟩ => ⟨500, -500, 500, 0, 0⟩
      | ⟨7, _⟩ => ⟨500, -500, 0, 500, 0⟩
      mus := [0, 879, 0, 0, 0] }
  | ⟨2, _⟩ =>
    { sg := fun
      | ⟨0, _⟩ => ⟨74, 439, 0, 500, 0⟩
      | ⟨1, _⟩ => ⟨-500, 500, 0, 0, 500⟩
      | ⟨2, _⟩ => ⟨500, -500, 0, 500, 0⟩
      | ⟨3, _⟩ => ⟨-500, -500, 0, 500, 0⟩
      | ⟨4, _⟩ => ⟨500, 500, 500, 0, 0⟩
      | ⟨5, _⟩ => ⟨500, 500, 500, 0, 0⟩
      | ⟨6, _⟩ => ⟨500, -500, 500, 0, 0⟩
      | ⟨7, _⟩ => ⟨500, -500, 0, 500, 0⟩
      mus := [0, 1228, 0, 0, 0] }
  | ⟨3, _⟩ =>
    { sg := fun
      | ⟨0, _⟩ => ⟨99, 386, 0, 500, 0⟩
      | ⟨1, _⟩ => ⟨-500, 500, 0, 0, 500⟩
      | ⟨2, _⟩ => ⟨500, -500, 0, 500, 0⟩
      | ⟨3, _⟩ => ⟨-500, -500, 0, 500, 0⟩
      | ⟨4, _⟩ => ⟨500, 500, 500, 0, 0⟩
      | ⟨5, _⟩ => ⟨500, 500, 500, 0, 0⟩
      | ⟨6, _⟩ => ⟨500, -500, 500, 0, 0⟩
      | ⟨7, _⟩ => ⟨500, -500, 0, 500, 0⟩
      mus := [0, 419, 0, 0, 0] }

private theorem ok_11 : checkAllJ spec_11 certs_11 = true := by decide

private def spec_12 : ChamberSpec :=
  { ineqs := [(0, 1, 0, 0), (1, -1, 0, 0), (-1, 0, 1, 0), (0, 0, -1, 1), (0, 1, -2, 1)]
    e01 := 1, e12 := -1, e23 := -1, e02 := -1, e13 := -1
    eL1 := 1, eL2 := 1, m1 := 2, m2 := 2 }

private def certs_12 : Fin 4 → JCert
  | ⟨0, _⟩ =>
    { sg := fun
      | ⟨0, _⟩ => ⟨-500, -167, 0, 221, 279⟩
      | ⟨1, _⟩ => ⟨-500, 500, 0, 0, 500⟩
      | ⟨2, _⟩ => ⟨-500, -500, 0, 500, 0⟩
      | ⟨3, _⟩ => ⟨-500, -500, 0, 0, 500⟩
      | ⟨4, _⟩ => ⟨500, 500, 500, 0, 0⟩
      | ⟨5, _⟩ => ⟨-500, 500, 0, 0, 500⟩
      | ⟨6, _⟩ => ⟨500, -500, 0, 500, 0⟩
      | ⟨7, _⟩ => ⟨-500, -500, 0, 1, 499⟩
      mus := [0, 0, 0, 0, 0] }
  | ⟨1, _⟩ =>
    { sg := fun
      | ⟨0, _⟩ => ⟨-500, -384, 92, 0, 408⟩
      | ⟨1, _⟩ => ⟨-500, 500, 0, 0, 500⟩
      | ⟨2, _⟩ => ⟨-500, -500, 0, 500, 0⟩
      | ⟨3, _⟩ => ⟨-500, 201, 0, 0, 500⟩
      | ⟨4, _⟩ => ⟨500, 500, 500, 0, 0⟩
      | ⟨5, _⟩ => ⟨-500, 500, 0, 0, 500⟩
      | ⟨6, _⟩ => ⟨500, -500, 0, 500, 0⟩
      | ⟨7, _⟩ => ⟨-500, 500, 0, 0, 500⟩
      mus := [0, 0, 0, 0, 0] }
  | ⟨2, _⟩ =>
    { sg := fun
      | ⟨0, _⟩ => ⟨-500, -398, 125, 0, 375⟩
      | ⟨1, _⟩ => ⟨-500, 500, 0, 0, 500⟩
      | ⟨2, _⟩ => ⟨-500, -500, 0, 500, 0⟩
      | ⟨3, _⟩ => ⟨-500, 500, 0, 0, 500⟩
      | ⟨4, _⟩ => ⟨500, 500, 370, 0, 130⟩
      | ⟨5, _⟩ => ⟨-500, 500, 0, 0, 500⟩
      | ⟨6, _⟩ => ⟨500, -500, 0, 500, 0⟩
      | ⟨7, _⟩ => ⟨-500, 500, 0, 0, 500⟩
      mus := [0, 0, 0, 0, 0] }
  | ⟨3, _⟩ =>
    { sg := fun
      | ⟨0, _⟩ => ⟨-500, -391, 208, 0, 292⟩
      | ⟨1, _⟩ => ⟨-500, 500, 0, 0, 500⟩
      | ⟨2, _⟩ => ⟨-500, -500, 0, 500, 0⟩
      | ⟨3, _⟩ => ⟨-500, 500, 0, 0, 500⟩
      | ⟨4, _⟩ => ⟨500, 500, 151, 0, 349⟩
      | ⟨5, _⟩ => ⟨-500, 500, 0, 0, 500⟩
      | ⟨6, _⟩ => ⟨500, -500, 0, 500, 0⟩
      | ⟨7, _⟩ => ⟨-500, 500, 0, 0, 500⟩
      mus := [0, 0, 0, 0, 0] }

private theorem ok_12 : checkAllJ spec_12 certs_12 = true := by decide

private def spec_13 : ChamberSpec :=
  { ineqs := [(0, 1, 0, 0), (1, -1, 0, 0), (-1, 0, 1, 0), (0, 0, -1, 1), (0, -1, 2, -1)]
    e01 := 1, e12 := -1, e23 := -1, e02 := -1, e13 := -1
    eL1 := 1, eL2 := -1, m1 := 2, m2 := 2 }

private def certs_13 : Fin 4 → JCert
  | ⟨0, _⟩ =>
    { sg := fun
      | ⟨0, _⟩ => ⟨-413, -500, 0, 500, 0⟩
      | ⟨1, _⟩ => ⟨-500, 500, 0, 0, 500⟩
      | ⟨2, _⟩ => ⟨500, -500, 0, 500, 0⟩
      | ⟨3, _⟩ => ⟨-500, -500, 0, 0, 500⟩
      | ⟨4, _⟩ => ⟨500, 500, 500, 0, 0⟩
      | ⟨5, _⟩ => ⟨-500, 500, 0, 0, 500⟩
      | ⟨6, _⟩ => ⟨500, -500, 0, 500, 0⟩
      | ⟨7, _⟩ => ⟨-500, -376, 0, 79, 421⟩
      mus := [0, 0, 0, 0, 0] }
  | ⟨1, _⟩ =>
    { sg := fun
      | ⟨0, _⟩ => ⟨-425, -500, 0, 500, 0⟩
      | ⟨1, _⟩ => ⟨-500, 500, 0, 0, 500⟩
      | ⟨2, _⟩ => ⟨500, -500, 0, 500, 0⟩
      | ⟨3, _⟩ => ⟨-500, -118, 0, 0, 500⟩
      | ⟨4, _⟩ => ⟨500, 283, 500, 0, 0⟩
      | ⟨5, _⟩ => ⟨-500, 500, 0, 0, 500⟩
      | ⟨6, _⟩ => ⟨500, -500, 0, 500, 0⟩
      | ⟨7, _⟩ => ⟨-500, 500, 0, 0, 500⟩
      mus := [0, 0, 0, 0, 0] }
  | ⟨2, _⟩ =>
    { sg := fun
      | ⟨0, _⟩ => ⟨-431, -500, 0, 500, 0⟩
      | ⟨1, _⟩ => ⟨-500, 500, 0, 0, 500⟩
      | ⟨2, _⟩ => ⟨500, -500, 0, 500, 0⟩
      | ⟨3, _⟩ => ⟨-500, 265, 0, 0, 500⟩
      | ⟨4, _⟩ => ⟨500, 115, 500, 0, 0⟩
      | ⟨5, _⟩ => ⟨-500, 500, 0, 0, 500⟩
      | ⟨6, _⟩ => ⟨500, -500, 0, 500, 0⟩
      | ⟨7, _⟩ => ⟨-500, 500, 0, 0, 500⟩
      mus := [0, 0, 0, 0, 0] }
  | ⟨3, _⟩ =>
    { sg := fun
      | ⟨0, _⟩ => ⟨-410, -500, 0, 500, 0⟩
      | ⟨1, _⟩ => ⟨-500, 500, 0, 0, 500⟩
      | ⟨2, _⟩ => ⟨500, -500, 0, 500, 0⟩
      | ⟨3, _⟩ => ⟨-500, 500, 0, 0, 500⟩
      | ⟨4, _⟩ => ⟨500, 8, 461, 39, 0⟩
      | ⟨5, _⟩ => ⟨-500, 500, 0, 0, 500⟩
      | ⟨6, _⟩ => ⟨500, -500, 0, 500, 0⟩
      | ⟨7, _⟩ => ⟨-500, 500, 0, 0, 500⟩
      mus := [0, 0, 0, 0, 0] }

private theorem ok_13 : checkAllJ spec_13 certs_13 = true := by decide

private def spec_14 : ChamberSpec :=
  { ineqs := [(0, 1, 0, 0), (1, -1, 0, 0), (-1, 0, 0, 1), (0, 0, 1, -1)]
    e01 := 1, e12 := -1, e23 := 1, e02 := -1, e13 := -1
    eL1 := 1, eL2 := -1, m1 := 2, m2 := 1 }

private def certs_14 : Fin 4 → JCert
  | ⟨0, _⟩ =>
    { sg := fun
      | ⟨0, _⟩ => ⟨-436, -500, 2, 498, 0⟩
      | ⟨1, _⟩ => ⟨-500, 500, 0, 0, 500⟩
      | ⟨2, _⟩ => ⟨500, -500, 0, 500, 0⟩
      | ⟨3, _⟩ => ⟨-500, -500, 0, 0, 500⟩
      | ⟨4, _⟩ => ⟨500, 500, 500, 0, 0⟩
      | ⟨5, _⟩ => ⟨-500, 500, 0, 0, 500⟩
      | ⟨6, _⟩ => ⟨500, -500, 0, 500, 0⟩
      | ⟨7, _⟩ => ⟨-500, 500, 0, 0, 500⟩
      mus := [0, 524, 0, 0] }
  | ⟨1, _⟩ =>
    { sg := fun
      | ⟨0, _⟩ => ⟨-465, -500, 0, 500, 0⟩
      | ⟨1, _⟩ => ⟨-500, 500, 0, 0, 500⟩
      | ⟨2, _⟩ => ⟨500, -500, 0, 500, 0⟩
      | ⟨3, _⟩ => ⟨-500, -500, 0, 0, 500⟩
      | ⟨4, _⟩ => ⟨500, 114, 500, 0, 0⟩
      | ⟨5, _⟩ => ⟨-500, 500, 0, 0, 500⟩
      | ⟨6, _⟩ => ⟨500, -500, 0, 500, 0⟩
      | ⟨7, _⟩ => ⟨-500, 500, 0, 0, 500⟩
      mus := [0, 0, 7392, 0] }
  | ⟨2, _⟩ =>
    { sg := fun
      | ⟨0, _⟩ => ⟨-489, -500, 0, 500, 0⟩
      | ⟨1, _⟩ => ⟨-500, 500, 0, 0, 500⟩
      | ⟨2, _⟩ => ⟨500, -500, 0, 500, 0⟩
      | ⟨3, _⟩ => ⟨-500, -500, 0, 0, 500⟩
      | ⟨4, _⟩ => ⟨500, -229, 500, 0, 0⟩
      | ⟨5, _⟩ => ⟨-500, 500, 0, 0, 500⟩
      | ⟨6, _⟩ => ⟨500, -500, 0, 500, 0⟩
      | ⟨7, _⟩ => ⟨-500, 500, 0, 0, 500⟩
      mus := [0, 0, 14819, 0] }
  | ⟨3, _⟩ =>
    { sg := fun
      | ⟨0, _⟩ => ⟨-500, -500, 0, 500, 0⟩
      | ⟨1, _⟩ => ⟨-500, 500, 0, 0, 500⟩
      | ⟨2, _⟩ => ⟨498, -500, 0, 500, 0⟩
      | ⟨3, _⟩ => ⟨-500, -500, 0, 0, 500⟩
      | ⟨4, _⟩ => ⟨500, -500, 469, 31, 0⟩
      | ⟨5, _⟩ => ⟨-500, 500, 0, 0, 500⟩
      | ⟨6, _⟩ => ⟨500, -500, 0, 500, 0⟩
      | ⟨7, _⟩ => ⟨-500, 500, 0, 0, 500⟩
      mus := [0, 0, 21681, 0] }

private theorem ok_14 : checkAllJ spec_14 certs_14 = true := by decide

private def spec_15 : ChamberSpec :=
  { ineqs := [(0, 1, 0, 0), (0, -1, 1, 0), (1, 0, -1, 0), (-1, 0, 0, 1), (0, 1, -2, 1)]
    e01 := 1, e12 := -1, e23 := -1, e02 := 1, e13 := -1
    eL1 := 1, eL2 := 1, m1 := 0, m2 := 2 }

private def certs_15 : Fin 4 → JCert
  | ⟨0, _⟩ =>
    { sg := fun
      | ⟨0, _⟩ => ⟨-500, 500, 500, 0, 0⟩
      | ⟨1, _⟩ => ⟨-500, 500, 0, 0, 500⟩
      | ⟨2, _⟩ => ⟨377, -500, 0, 500, 0⟩
      | ⟨3, _⟩ => ⟨-500, -497, 0, 0, 500⟩
      | ⟨4, _⟩ => ⟨500, 500, 500, 0, 0⟩
      | ⟨5, _⟩ => ⟨-500, 500, 43, 0, 457⟩
      | ⟨6, _⟩ => ⟨500, -500, 500, 0, 0⟩
      | ⟨7, _⟩ => ⟨-500, 500, 500, 0, 0⟩
      mus := [0, 0, 0, 0, 0] }
  | ⟨1, _⟩ =>
    { sg := fun
      | ⟨0, _⟩ => ⟨-500, 500, 500, 0, 0⟩
      | ⟨1, _⟩ => ⟨-500, 500, 0, 0, 500⟩
      | ⟨2, _⟩ => ⟨264, -500, 0, 500, 0⟩
      | ⟨3, _⟩ => ⟨-500, 500, 0, 0, 500⟩
      | ⟨4, _⟩ => ⟨500, 500, 500, 0, 0⟩
      | ⟨5, _⟩ => ⟨-500, 500, 253, 0, 247⟩
      | ⟨6, _⟩ => ⟨500, -430, 500, 0, 0⟩
      | ⟨7, _⟩ => ⟨-500, 500, 500, 0, 0⟩
      mus := [0, 0, 0, 0, 0] }
  | ⟨2, _⟩ =>
    { sg := fun
      | ⟨0, _⟩ => ⟨-500, 500, 500, 0, 0⟩
      | ⟨1, _⟩ => ⟨-500, 500, 0, 0, 500⟩
      | ⟨2, _⟩ => ⟨478, -500, 0, 500, 0⟩
      | ⟨3, _⟩ => ⟨-500, 500, 0, 0, 500⟩
      | ⟨4, _⟩ => ⟨500, 500, 500, 0, 0⟩
      | ⟨5, _⟩ => ⟨-500, 500, 0, 0, 500⟩
      | ⟨6, _⟩ => ⟨500, 290, 500, 0, 0⟩
      | ⟨7, _⟩ => ⟨-500, 500, 421, 0, 79⟩
      mus := [0, 0, 0, 0, 0] }
  | ⟨3, _⟩ =>
    { sg := fun
      | ⟨0, _⟩ => ⟨-455, 500, 500, 0, 0⟩
      | ⟨1, _⟩ => ⟨-500, 500, 0, 0, 500⟩
      | ⟨2, _⟩ => ⟨500, -411, 0, 500, 0⟩
      | ⟨3, _⟩ => ⟨-500, 500, 0, 0, 500⟩
      | ⟨4, _⟩ => ⟨500, 500, 500, 0, 0⟩
      | ⟨5, _⟩ => ⟨-500, 500, 0, 0, 500⟩
      | ⟨6, _⟩ => ⟨500, 500, 500, 0, 0⟩
      | ⟨7, _⟩ => ⟨-500, 500, 181, 0, 319⟩
      mus := [0, 0, 0, 0, 0] }

private theorem ok_15 : checkAllJ spec_15 certs_15 = true := by decide

private def spec_16 : ChamberSpec :=
  { ineqs := [(0, 1, 0, 0), (0, -1, 1, 0), (1, 0, -1, 0), (-1, 0, 0, 1), (0, -1, 2, -1)]
    e01 := 1, e12 := -1, e23 := -1, e02 := 1, e13 := -1
    eL1 := 1, eL2 := -1, m1 := 0, m2 := 2 }

private def certs_16 : Fin 4 → JCert
  | ⟨0, _⟩ =>
    { sg := fun
      | ⟨0, _⟩ => ⟨500, 274, 89, 411, 0⟩
      | ⟨1, _⟩ => ⟨-500, 500, 0, 0, 500⟩
      | ⟨2, _⟩ => ⟨500, -500, 0, 500, 0⟩
      | ⟨3, _⟩ => ⟨-500, -500, 0, 0, 500⟩
      | ⟨4, _⟩ => ⟨500, 500, 500, 0, 0⟩
      | ⟨5, _⟩ => ⟨-500, 500, 39, 0, 461⟩
      | ⟨6, _⟩ => ⟨500, -500, 500, 0, 0⟩
      | ⟨7, _⟩ => ⟨-500, 500, 500, 0, 0⟩
      mus := [0, 0, 0, 0, 0] }
  | ⟨1, _⟩ =>
    { sg := fun
      | ⟨0, _⟩ => ⟨280, 5, 500, 0, 0⟩
      | ⟨1, _⟩ => ⟨-500, 500, 0, 0, 500⟩
      | ⟨2, _⟩ => ⟨500, -500, 0, 500, 0⟩
      | ⟨3, _⟩ => ⟨-500, 201, 0, 0, 500⟩
      | ⟨4, _⟩ => ⟨500, 500, 500, 0, 0⟩
      | ⟨5, _⟩ => ⟨-500, 500, 0, 0, 500⟩
      | ⟨6, _⟩ => ⟨500, -500, 0, 500, 0⟩
      | ⟨7, _⟩ => ⟨-500, 500, 0, 0, 500⟩
      mus := [0, 0, 0, 0, 0] }
  | ⟨2, _⟩ =>
    { sg := fun
      | ⟨0, _⟩ => ⟨483, 29, 500, 0, 0⟩
      | ⟨1, _⟩ => ⟨-500, 500, 0, 0, 500⟩
      | ⟨2, _⟩ => ⟨500, -500, 0, 500, 0⟩
      | ⟨3, _⟩ => ⟨-500, 500, 0, 0, 500⟩
      | ⟨4, _⟩ => ⟨500, 500, 370, 0, 130⟩
      | ⟨5, _⟩ => ⟨-500, 500, 0, 0, 500⟩
      | ⟨6, _⟩ => ⟨500, -500, 0, 500, 0⟩
      | ⟨7, _⟩ => ⟨-500, 500, 0, 0, 500⟩
      mus := [0, 0, 0, 0, 0] }
  | ⟨3, _⟩ =>
    { sg := fun
      | ⟨0, _⟩ => ⟨500, -8, 500, 0, 0⟩
      | ⟨1, _⟩ => ⟨-500, 500, 0, 0, 500⟩
      | ⟨2, _⟩ => ⟨500, -500, 248, 252, 0⟩
      | ⟨3, _⟩ => ⟨-500, 500, 0, 0, 500⟩
      | ⟨4, _⟩ => ⟨500, 500, 399, 0, 101⟩
      | ⟨5, _⟩ => ⟨-500, 500, 0, 0, 500⟩
      | ⟨6, _⟩ => ⟨500, -500, 0, 500, 0⟩
      | ⟨7, _⟩ => ⟨-500, 500, 0, 0, 500⟩
      mus := [0, 0, 0, 0, 0] }

private theorem ok_16 : checkAllJ spec_16 certs_16 = true := by decide

private def spec_17 : ChamberSpec :=
  { ineqs := [(0, 1, 0, 0), (0, -1, 1, 0), (0, 0, -1, 1), (1, 0, 0, -1), (0, 1, -2, 1)]
    e01 := 1, e12 := -1, e23 := -1, e02 := 1, e13 := -1
    eL1 := 1, eL2 := 1, m1 := 0, m2 := 2 }

private def certs_17 : Fin 4 → JCert
  | ⟨0, _⟩ =>
    { sg := fun
      | ⟨0, _⟩ => ⟨-500, 500, 500, 0, 0⟩
      | ⟨1, _⟩ => ⟨-500, 500, 0, 0, 500⟩
      | ⟨2, _⟩ => ⟨377, -500, 0, 500, 0⟩
      | ⟨3, _⟩ => ⟨-500, -497, 0, 0, 500⟩
      | ⟨4, _⟩ => ⟨500, 500, 500, 0, 0⟩
      | ⟨5, _⟩ => ⟨-500, 500, 43, 0, 457⟩
      | ⟨6, _⟩ => ⟨500, -500, 500, 0, 0⟩
      | ⟨7, _⟩ => ⟨-500, 500, 500, 0, 0⟩
      mus := [0, 0, 0, 0, 0] }
  | ⟨1, _⟩ =>
    { sg := fun
      | ⟨0, _⟩ => ⟨-500, 500, 500, 0, 0⟩
      | ⟨1, _⟩ => ⟨-500, 500, 0, 0, 500⟩
      | ⟨2, _⟩ => ⟨264, -500, 0, 500, 0⟩
      | ⟨3, _⟩ => ⟨-500, 500, 0, 0, 500⟩
      | ⟨4, _⟩ => ⟨500, 500, 500, 0, 0⟩
      | ⟨5, _⟩ => ⟨-500, 500, 253, 0, 247⟩
      | ⟨6, _⟩ => ⟨500, -430, 500, 0, 0⟩
      | ⟨7, _⟩ => ⟨-500, 500, 500, 0, 0⟩
      mus := [0, 0, 0, 0, 0] }
  | ⟨2, _⟩ =>
    { sg := fun
      | ⟨0, _⟩ => ⟨-500, 500, 500, 0, 0⟩
      | ⟨1, _⟩ => ⟨-500, 500, 0, 0, 500⟩
      | ⟨2, _⟩ => ⟨478, -500, 0, 500, 0⟩
      | ⟨3, _⟩ => ⟨-500, 500, 0, 0, 500⟩
      | ⟨4, _⟩ => ⟨500, 500, 500, 0, 0⟩
      | ⟨5, _⟩ => ⟨-500, 500, 0, 0, 500⟩
      | ⟨6, _⟩ => ⟨500, 290, 500, 0, 0⟩
      | ⟨7, _⟩ => ⟨-500, 500, 421, 0, 79⟩
      mus := [0, 0, 0, 0, 0] }
  | ⟨3, _⟩ =>
    { sg := fun
      | ⟨0, _⟩ => ⟨-455, 500, 500, 0, 0⟩
      | ⟨1, _⟩ => ⟨-500, 500, 0, 0, 500⟩
      | ⟨2, _⟩ => ⟨500, -411, 0, 500, 0⟩
      | ⟨3, _⟩ => ⟨-500, 500, 0, 0, 500⟩
      | ⟨4, _⟩ => ⟨500, 500, 500, 0, 0⟩
      | ⟨5, _⟩ => ⟨-500, 500, 0, 0, 500⟩
      | ⟨6, _⟩ => ⟨500, 500, 500, 0, 0⟩
      | ⟨7, _⟩ => ⟨-500, 500, 181, 0, 319⟩
      mus := [0, 0, 0, 0, 0] }

private theorem ok_17 : checkAllJ spec_17 certs_17 = true := by decide

private def spec_18 : ChamberSpec :=
  { ineqs := [(0, 1, 0, 0), (0, -1, 1, 0), (0, 0, -1, 1), (1, 0, 0, -1), (0, -1, 2, -1)]
    e01 := 1, e12 := -1, e23 := -1, e02 := 1, e13 := -1
    eL1 := 1, eL2 := -1, m1 := 0, m2 := 2 }

private def certs_18 : Fin 4 → JCert
  | ⟨0, _⟩ =>
    { sg := fun
      | ⟨0, _⟩ => ⟨500, 274, 89, 411, 0⟩
      | ⟨1, _⟩ => ⟨-500, 500, 0, 0, 500⟩
      | ⟨2, _⟩ => ⟨500, -500, 0, 500, 0⟩
      | ⟨3, _⟩ => ⟨-500, -500, 0, 0, 500⟩
      | ⟨4, _⟩ => ⟨500, 500, 500, 0, 0⟩
      | ⟨5, _⟩ => ⟨-500, 500, 39, 0, 461⟩
      | ⟨6, _⟩ => ⟨500, -500, 500, 0, 0⟩
      | ⟨7, _⟩ => ⟨-500, 500, 500, 0, 0⟩
      mus := [0, 0, 0, 0, 0] }
  | ⟨1, _⟩ =>
    { sg := fun
      | ⟨0, _⟩ => ⟨500, 46, 500, 0, 0⟩
      | ⟨1, _⟩ => ⟨-500, 500, 0, 0, 500⟩
      | ⟨2, _⟩ => ⟨500, -500, 0, 500, 0⟩
      | ⟨3, _⟩ => ⟨-500, -297, 0, 0, 500⟩
      | ⟨4, _⟩ => ⟨500, 500, 500, 0, 0⟩
      | ⟨5, _⟩ => ⟨-500, 500, 0, 0, 500⟩
      | ⟨6, _⟩ => ⟨500, -500, 500, 0, 0⟩
      | ⟨7, _⟩ => ⟨-500, 500, 0, 0, 500⟩
      mus := [0, 0, 0, 13252, 0] }
  | ⟨2, _⟩ =>
    { sg := fun
      | ⟨0, _⟩ => ⟨500, 7, 500, 0, 0⟩
      | ⟨1, _⟩ => ⟨-500, 500, 0, 0, 500⟩
      | ⟨2, _⟩ => ⟨500, -500, 4, 496, 0⟩
      | ⟨3, _⟩ => ⟨-500, 500, 0, 0, 500⟩
      | ⟨4, _⟩ => ⟨500, 500, 500, 0, 0⟩
      | ⟨5, _⟩ => ⟨-500, 500, 0, 0, 500⟩
      | ⟨6, _⟩ => ⟨500, -500, 500, 0, 0⟩
      | ⟨7, _⟩ => ⟨-500, 500, 0, 0, 500⟩
      mus := [0, 0, 0, 8002, 0] }
  | ⟨3, _⟩ =>
    { sg := fun
      | ⟨0, _⟩ => ⟨500, -45, 500, 0, 0⟩
      | ⟨1, _⟩ => ⟨-500, 500, 0, 0, 500⟩
      | ⟨2, _⟩ => ⟨500, -500, 246, 254, 0⟩
      | ⟨3, _⟩ => ⟨-500, 500, 0, 0, 500⟩
      | ⟨4, _⟩ => ⟨500, 500, 500, 0, 0⟩
      | ⟨5, _⟩ => ⟨-500, 500, 0, 0, 500⟩
      | ⟨6, _⟩ => ⟨500, -500, 500, 0, 0⟩
      | ⟨7, _⟩ => ⟨-500, 500, 0, 0, 500⟩
      mus := [0, 0, 0, 6673, 0] }

private theorem ok_18 : checkAllJ spec_18 certs_18 = true := by decide

private def spec_19 : ChamberSpec :=
  { ineqs := [(0, 1, 0, 0), (0, -1, 0, 1), (1, 0, 0, -1), (-1, 0, 1, 0)]
    e01 := 1, e12 := -1, e23 := 1, e02 := -1, e13 := -1
    eL1 := 1, eL2 := -1, m1 := 2, m2 := 1 }

private def certs_19 : Fin 4 → JCert
  | ⟨0, _⟩ =>
    { sg := fun
      | ⟨0, _⟩ => ⟨-446, -500, 7, 493, 0⟩
      | ⟨1, _⟩ => ⟨-500, 500, 0, 0, 500⟩
      | ⟨2, _⟩ => ⟨500, -500, 0, 500, 0⟩
      | ⟨3, _⟩ => ⟨-500, -500, 0, 0, 500⟩
      | ⟨4, _⟩ => ⟨500, 500, 500, 0, 0⟩
      | ⟨5, _⟩ => ⟨-500, 500, 0, 0, 500⟩
      | ⟨6, _⟩ => ⟨500, -500, 0, 500, 0⟩
      | ⟨7, _⟩ => ⟨-500, 500, 0, 0, 500⟩
      mus := [0, 0, 524, 0] }
  | ⟨1, _⟩ =>
    { sg := fun
      | ⟨0, _⟩ => ⟨-440, -500, 0, 500, 0⟩
      | ⟨1, _⟩ => ⟨-500, 500, 0, 317, 183⟩
      | ⟨2, _⟩ => ⟨500, -500, 0, 500, 0⟩
      | ⟨3, _⟩ => ⟨-500, -500, 0, 0, 500⟩
      | ⟨4, _⟩ => ⟨500, 240, 500, 0, 0⟩
      | ⟨5, _⟩ => ⟨-500, 500, 0, 0, 500⟩
      | ⟨6, _⟩ => ⟨500, -500, 0, 500, 0⟩
      | ⟨7, _⟩ => ⟨-500, 500, 0, 0, 500⟩
      mus := [0, 0, 0, 0] }
  | ⟨2, _⟩ =>
    { sg := fun
      | ⟨0, _⟩ => ⟨-355, -500, 34, 466, 0⟩
      | ⟨1, _⟩ => ⟨-500, 500, 0, 424, 76⟩
      | ⟨2, _⟩ => ⟨500, -500, 0, 500, 0⟩
      | ⟨3, _⟩ => ⟨-500, -500, 0, 0, 500⟩
      | ⟨4, _⟩ => ⟨500, 500, 0, 500, 0⟩
      | ⟨5, _⟩ => ⟨-500, 500, 0, 0, 500⟩
      | ⟨6, _⟩ => ⟨500, -500, 0, 500, 0⟩
      | ⟨7, _⟩ => ⟨-500, 500, 0, 0, 500⟩
      mus := [0, 0, 0, 0] }
  | ⟨3, _⟩ =>
    { sg := fun
      | ⟨0, _⟩ => ⟨-500, -500, 500, 0, 0⟩
      | ⟨1, _⟩ => ⟨-500, 500, 0, 353, 147⟩
      | ⟨2, _⟩ => ⟨-455, -500, 0, 500, 0⟩
      | ⟨3, _⟩ => ⟨-500, -500, 0, 0, 500⟩
      | ⟨4, _⟩ => ⟨500, -265, 0, 500, 0⟩
      | ⟨5, _⟩ => ⟨-500, 500, 0, 0, 500⟩
      | ⟨6, _⟩ => ⟨500, -500, 0, 500, 0⟩
      | ⟨7, _⟩ => ⟨-500, 500, 0, 0, 500⟩
      mus := [0, 0, 0, 0] }

private theorem ok_19 : checkAllJ spec_19 certs_19 = true := by decide

private def spec_20 : ChamberSpec :=
  { ineqs := [(0, 1, 0, 0), (0, -1, 0, 1), (0, 0, 1, -1), (1, 0, -1, 0)]
    e01 := 1, e12 := -1, e23 := 1, e02 := 1, e13 := -1
    eL1 := 1, eL2 := -1, m1 := 0, m2 := 1 }

private def certs_20 : Fin 4 → JCert
  | ⟨0, _⟩ =>
    { sg := fun
      | ⟨0, _⟩ => ⟨200, -125, 500, 0, 0⟩
      | ⟨1, _⟩ => ⟨-500, 500, 0, 0, 500⟩
      | ⟨2, _⟩ => ⟨500, -500, 0, 500, 0⟩
      | ⟨3, _⟩ => ⟨-500, -500, 0, 500, 0⟩
      | ⟨4, _⟩ => ⟨500, 500, 500, 0, 0⟩
      | ⟨5, _⟩ => ⟨500, 500, 0, 0, 500⟩
      | ⟨6, _⟩ => ⟨500, -500, 0, 500, 0⟩
      | ⟨7, _⟩ => ⟨500, 500, 0, 0, 500⟩
      mus := [0, 0, 524, 0] }
  | ⟨1, _⟩ =>
    { sg := fun
      | ⟨0, _⟩ => ⟨373, -215, 500, 0, 0⟩
      | ⟨1, _⟩ => ⟨-500, 500, 0, 480, 20⟩
      | ⟨2, _⟩ => ⟨500, -500, 0, 500, 0⟩
      | ⟨3, _⟩ => ⟨-500, -500, 0, 500, 0⟩
      | ⟨4, _⟩ => ⟨500, 500, 500, 0, 0⟩
      | ⟨5, _⟩ => ⟨500, 500, 0, 0, 500⟩
      | ⟨6, _⟩ => ⟨500, -500, 0, 500, 0⟩
      | ⟨7, _⟩ => ⟨500, 500, 0, 0, 500⟩
      mus := [0, 0, 0, 0] }
  | ⟨2, _⟩ =>
    { sg := fun
      | ⟨0, _⟩ => ⟨500, -111, 500, 0, 0⟩
      | ⟨1, _⟩ => ⟨-500, 500, 0, 500, 0⟩
      | ⟨2, _⟩ => ⟨500, -500, 0, 500, 0⟩
      | ⟨3, _⟩ => ⟨-500, -500, 0, 500, 0⟩
      | ⟨4, _⟩ => ⟨500, 500, 76, 424, 0⟩
      | ⟨5, _⟩ => ⟨500, 500, 0, 0, 500⟩
      | ⟨6, _⟩ => ⟨500, -500, 473, 27, 0⟩
      | ⟨7, _⟩ => ⟨500, 500, 0, 0, 500⟩
      mus := [0, 0, 0, 0] }
  | ⟨3, _⟩ =>
    { sg := fun
      | ⟨0, _⟩ => ⟨500, -27, 500, 0, 0⟩
      | ⟨1, _⟩ => ⟨-500, 500, 0, 500, 0⟩
      | ⟨2, _⟩ => ⟨500, -381, 0, 500, 0⟩
      | ⟨3, _⟩ => ⟨-500, 184, 0, 500, 0⟩
      | ⟨4, _⟩ => ⟨500, 500, 0, 500, 0⟩
      | ⟨5, _⟩ => ⟨500, 500, 0, 0, 500⟩
      | ⟨6, _⟩ => ⟨500, -500, 0, 500, 0⟩
      | ⟨7, _⟩ => ⟨500, 500, 0, 0, 500⟩
      mus := [0, 0, 0, 0] }

private theorem ok_20 : checkAllJ spec_20 certs_20 = true := by decide

-- ============================================================================
-- Section 4: Chamber exhaustion across all of `ℝ₊⁴`
-- ============================================================================

private theorem bern_perm_0 (j : Fin 4) (x : Fin 4 → ℝ)
    (h0 : 0 ≤ x 0) (h1 : x 0 ≤ x 1) (h2 : x 1 ≤ x 2) (h3 : x 2 ≤ x 3) :
    bernGoal j (x 0) (x 1) (x 2) (x 3) := by
  rcases le_total (2 * x 1) (x 0 + x 2) with hL1 | hL1 <;> rcases le_total (2 * x 2) (x 1 + x 3) with hL2 | hL2
  · exact chamber_sound spec_0 j (certs_0 j) (checkAllJ_at ok_0 j) x
      (by intro i; fin_cases i <;> dsimp <;> linarith)
      (by intro v hv; simp only [spec_0, List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [dot4] <;> push_cast <;> linarith)
      (by rw [abs_of_nonpos (by linarith)]; simp only [spec_0]; push_cast; ring)
      (by rw [abs_of_nonpos (by linarith)]; simp only [spec_0]; push_cast; ring)
      (by rw [abs_of_nonpos (by linarith)]; simp only [spec_0]; push_cast; ring)
      (by rw [abs_of_nonpos (by linarith)]; simp only [spec_0]; push_cast; ring)
      (by rw [abs_of_nonpos (by linarith)]; simp only [spec_0]; push_cast; ring)
      (by rw [abs_of_nonneg (by linarith)]; simp only [spec_0]; push_cast; ring)
      (by rw [abs_of_nonneg (by linarith)]; simp only [spec_0]; push_cast; ring)
      (by change max (x 0) (max (x 1) (x 2)) = x 2; exact le_antisymm (max_le (by linarith) (max_le (by linarith) (by linarith))) (le_trans (le_max_right _ _) (le_max_right _ _)))
      (by change max (x 1) (max (x 2) (x 3)) = x 3; exact le_antisymm (max_le (by linarith) (max_le (by linarith) (by linarith))) (le_trans (le_max_right _ _) (le_max_right _ _)))
  · exact chamber_sound spec_1 j (certs_1 j) (checkAllJ_at ok_1 j) x
      (by intro i; fin_cases i <;> dsimp <;> linarith)
      (by intro v hv; simp only [spec_1, List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [dot4] <;> push_cast <;> linarith)
      (by rw [abs_of_nonpos (by linarith)]; simp only [spec_1]; push_cast; ring)
      (by rw [abs_of_nonpos (by linarith)]; simp only [spec_1]; push_cast; ring)
      (by rw [abs_of_nonpos (by linarith)]; simp only [spec_1]; push_cast; ring)
      (by rw [abs_of_nonpos (by linarith)]; simp only [spec_1]; push_cast; ring)
      (by rw [abs_of_nonpos (by linarith)]; simp only [spec_1]; push_cast; ring)
      (by rw [abs_of_nonneg (by linarith)]; simp only [spec_1]; push_cast; ring)
      (by rw [abs_of_nonpos (by linarith)]; simp only [spec_1]; push_cast; ring)
      (by change max (x 0) (max (x 1) (x 2)) = x 2; exact le_antisymm (max_le (by linarith) (max_le (by linarith) (by linarith))) (le_trans (le_max_right _ _) (le_max_right _ _)))
      (by change max (x 1) (max (x 2) (x 3)) = x 3; exact le_antisymm (max_le (by linarith) (max_le (by linarith) (by linarith))) (le_trans (le_max_right _ _) (le_max_right _ _)))
  · exact chamber_sound spec_2 j (certs_2 j) (checkAllJ_at ok_2 j) x
      (by intro i; fin_cases i <;> dsimp <;> linarith)
      (by intro v hv; simp only [spec_2, List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [dot4] <;> push_cast <;> linarith)
      (by rw [abs_of_nonpos (by linarith)]; simp only [spec_2]; push_cast; ring)
      (by rw [abs_of_nonpos (by linarith)]; simp only [spec_2]; push_cast; ring)
      (by rw [abs_of_nonpos (by linarith)]; simp only [spec_2]; push_cast; ring)
      (by rw [abs_of_nonpos (by linarith)]; simp only [spec_2]; push_cast; ring)
      (by rw [abs_of_nonpos (by linarith)]; simp only [spec_2]; push_cast; ring)
      (by rw [abs_of_nonpos (by linarith)]; simp only [spec_2]; push_cast; ring)
      (by rw [abs_of_nonneg (by linarith)]; simp only [spec_2]; push_cast; ring)
      (by change max (x 0) (max (x 1) (x 2)) = x 2; exact le_antisymm (max_le (by linarith) (max_le (by linarith) (by linarith))) (le_trans (le_max_right _ _) (le_max_right _ _)))
      (by change max (x 1) (max (x 2) (x 3)) = x 3; exact le_antisymm (max_le (by linarith) (max_le (by linarith) (by linarith))) (le_trans (le_max_right _ _) (le_max_right _ _)))
  · exact chamber_sound spec_3 j (certs_3 j) (checkAllJ_at ok_3 j) x
      (by intro i; fin_cases i <;> dsimp <;> linarith)
      (by intro v hv; simp only [spec_3, List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [dot4] <;> push_cast <;> linarith)
      (by rw [abs_of_nonpos (by linarith)]; simp only [spec_3]; push_cast; ring)
      (by rw [abs_of_nonpos (by linarith)]; simp only [spec_3]; push_cast; ring)
      (by rw [abs_of_nonpos (by linarith)]; simp only [spec_3]; push_cast; ring)
      (by rw [abs_of_nonpos (by linarith)]; simp only [spec_3]; push_cast; ring)
      (by rw [abs_of_nonpos (by linarith)]; simp only [spec_3]; push_cast; ring)
      (by rw [abs_of_nonpos (by linarith)]; simp only [spec_3]; push_cast; ring)
      (by rw [abs_of_nonpos (by linarith)]; simp only [spec_3]; push_cast; ring)
      (by change max (x 0) (max (x 1) (x 2)) = x 2; exact le_antisymm (max_le (by linarith) (max_le (by linarith) (by linarith))) (le_trans (le_max_right _ _) (le_max_right _ _)))
      (by change max (x 1) (max (x 2) (x 3)) = x 3; exact le_antisymm (max_le (by linarith) (max_le (by linarith) (by linarith))) (le_trans (le_max_right _ _) (le_max_right _ _)))

private theorem bern_perm_1 (j : Fin 4) (x : Fin 4 → ℝ)
    (h0 : 0 ≤ x 0) (h1 : x 0 ≤ x 1) (h2 : x 1 ≤ x 3) (h3 : x 3 ≤ x 2) :
    bernGoal j (x 0) (x 1) (x 2) (x 3) := by
  rcases le_total (2 * x 1) (x 0 + x 2) with hL1 | hL1
  · exact chamber_sound spec_4 j (certs_4 j) (checkAllJ_at ok_4 j) x
      (by intro i; fin_cases i <;> dsimp <;> linarith)
      (by intro v hv; simp only [spec_4, List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl | rfl <;> simp only [dot4] <;> push_cast <;> linarith)
      (by rw [abs_of_nonpos (by linarith)]; simp only [spec_4]; push_cast; ring)
      (by rw [abs_of_nonpos (by linarith)]; simp only [spec_4]; push_cast; ring)
      (by rw [abs_of_nonneg (by linarith)]; simp only [spec_4]; push_cast; ring)
      (by rw [abs_of_nonpos (by linarith)]; simp only [spec_4]; push_cast; ring)
      (by rw [abs_of_nonpos (by linarith)]; simp only [spec_4]; push_cast; ring)
      (by rw [abs_of_nonneg (by linarith)]; simp only [spec_4]; push_cast; ring)
      (by rw [abs_of_nonpos (by linarith)]; simp only [spec_4]; push_cast; ring)
      (by change max (x 0) (max (x 1) (x 2)) = x 2; exact le_antisymm (max_le (by linarith) (max_le (by linarith) (by linarith))) (le_trans (le_max_right _ _) (le_max_right _ _)))
      (by change max (x 1) (max (x 2) (x 3)) = x 2; exact le_antisymm (max_le (by linarith) (max_le (by linarith) (by linarith))) (le_trans (le_max_left _ _) (le_max_right _ _)))
  · exact chamber_sound spec_5 j (certs_5 j) (checkAllJ_at ok_5 j) x
      (by intro i; fin_cases i <;> dsimp <;> linarith)
      (by intro v hv; simp only [spec_5, List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl | rfl <;> simp only [dot4] <;> push_cast <;> linarith)
      (by rw [abs_of_nonpos (by linarith)]; simp only [spec_5]; push_cast; ring)
      (by rw [abs_of_nonpos (by linarith)]; simp only [spec_5]; push_cast; ring)
      (by rw [abs_of_nonneg (by linarith)]; simp only [spec_5]; push_cast; ring)
      (by rw [abs_of_nonpos (by linarith)]; simp only [spec_5]; push_cast; ring)
      (by rw [abs_of_nonpos (by linarith)]; simp only [spec_5]; push_cast; ring)
      (by rw [abs_of_nonpos (by linarith)]; simp only [spec_5]; push_cast; ring)
      (by rw [abs_of_nonpos (by linarith)]; simp only [spec_5]; push_cast; ring)
      (by change max (x 0) (max (x 1) (x 2)) = x 2; exact le_antisymm (max_le (by linarith) (max_le (by linarith) (by linarith))) (le_trans (le_max_right _ _) (le_max_right _ _)))
      (by change max (x 1) (max (x 2) (x 3)) = x 2; exact le_antisymm (max_le (by linarith) (max_le (by linarith) (by linarith))) (le_trans (le_max_left _ _) (le_max_right _ _)))

private theorem bern_perm_2 (j : Fin 4) (x : Fin 4 → ℝ)
    (h0 : 0 ≤ x 0) (h1 : x 0 ≤ x 2) (h2 : x 2 ≤ x 1) (h3 : x 1 ≤ x 3) :
    bernGoal j (x 0) (x 1) (x 2) (x 3) := by
  exact chamber_sound spec_6 j (certs_6 j) (checkAllJ_at ok_6 j) x
    (by intro i; fin_cases i <;> dsimp <;> linarith)
    (by intro v hv; simp only [spec_6, List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> simp only [dot4] <;> push_cast <;> linarith)
    (by rw [abs_of_nonpos (by linarith)]; simp only [spec_6]; push_cast; ring)
    (by rw [abs_of_nonneg (by linarith)]; simp only [spec_6]; push_cast; ring)
    (by rw [abs_of_nonpos (by linarith)]; simp only [spec_6]; push_cast; ring)
    (by rw [abs_of_nonpos (by linarith)]; simp only [spec_6]; push_cast; ring)
    (by rw [abs_of_nonpos (by linarith)]; simp only [spec_6]; push_cast; ring)
    (by rw [abs_of_nonpos (by linarith)]; simp only [spec_6]; push_cast; ring)
    (by rw [abs_of_nonneg (by linarith)]; simp only [spec_6]; push_cast; ring)
    (by change max (x 0) (max (x 1) (x 2)) = x 1; exact le_antisymm (max_le (by linarith) (max_le (by linarith) (by linarith))) (le_trans (le_max_left _ _) (le_max_right _ _)))
    (by change max (x 1) (max (x 2) (x 3)) = x 3; exact le_antisymm (max_le (by linarith) (max_le (by linarith) (by linarith))) (le_trans (le_max_right _ _) (le_max_right _ _)))

private theorem bern_perm_3 (j : Fin 4) (x : Fin 4 → ℝ)
    (h0 : 0 ≤ x 0) (h1 : x 0 ≤ x 2) (h2 : x 2 ≤ x 3) (h3 : x 3 ≤ x 1) :
    bernGoal j (x 0) (x 1) (x 2) (x 3) := by
  exact chamber_sound spec_7 j (certs_7 j) (checkAllJ_at ok_7 j) x
    (by intro i; fin_cases i <;> dsimp <;> linarith)
    (by intro v hv; simp only [spec_7, List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> simp only [dot4] <;> push_cast <;> linarith)
    (by rw [abs_of_nonpos (by linarith)]; simp only [spec_7]; push_cast; ring)
    (by rw [abs_of_nonneg (by linarith)]; simp only [spec_7]; push_cast; ring)
    (by rw [abs_of_nonpos (by linarith)]; simp only [spec_7]; push_cast; ring)
    (by rw [abs_of_nonpos (by linarith)]; simp only [spec_7]; push_cast; ring)
    (by rw [abs_of_nonneg (by linarith)]; simp only [spec_7]; push_cast; ring)
    (by rw [abs_of_nonpos (by linarith)]; simp only [spec_7]; push_cast; ring)
    (by rw [abs_of_nonneg (by linarith)]; simp only [spec_7]; push_cast; ring)
    (by change max (x 0) (max (x 1) (x 2)) = x 1; exact le_antisymm (max_le (by linarith) (max_le (by linarith) (by linarith))) (le_trans (le_max_left _ _) (le_max_right _ _)))
    (by change max (x 1) (max (x 2) (x 3)) = x 1; exact le_antisymm (max_le (by linarith) (max_le (by linarith) (by linarith))) (le_max_left _ _))

private theorem bern_perm_4 (j : Fin 4) (x : Fin 4 → ℝ)
    (h0 : 0 ≤ x 0) (h1 : x 0 ≤ x 3) (h2 : x 3 ≤ x 1) (h3 : x 1 ≤ x 2) :
    bernGoal j (x 0) (x 1) (x 2) (x 3) := by
  rcases le_total (2 * x 1) (x 0 + x 2) with hL1 | hL1
  · exact chamber_sound spec_8 j (certs_8 j) (checkAllJ_at ok_8 j) x
      (by intro i; fin_cases i <;> dsimp <;> linarith)
      (by intro v hv; simp only [spec_8, List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl | rfl <;> simp only [dot4] <;> push_cast <;> linarith)
      (by rw [abs_of_nonpos (by linarith)]; simp only [spec_8]; push_cast; ring)
      (by rw [abs_of_nonpos (by linarith)]; simp only [spec_8]; push_cast; ring)
      (by rw [abs_of_nonneg (by linarith)]; simp only [spec_8]; push_cast; ring)
      (by rw [abs_of_nonpos (by linarith)]; simp only [spec_8]; push_cast; ring)
      (by rw [abs_of_nonneg (by linarith)]; simp only [spec_8]; push_cast; ring)
      (by rw [abs_of_nonneg (by linarith)]; simp only [spec_8]; push_cast; ring)
      (by rw [abs_of_nonpos (by linarith)]; simp only [spec_8]; push_cast; ring)
      (by change max (x 0) (max (x 1) (x 2)) = x 2; exact le_antisymm (max_le (by linarith) (max_le (by linarith) (by linarith))) (le_trans (le_max_right _ _) (le_max_right _ _)))
      (by change max (x 1) (max (x 2) (x 3)) = x 2; exact le_antisymm (max_le (by linarith) (max_le (by linarith) (by linarith))) (le_trans (le_max_left _ _) (le_max_right _ _)))
  · exact chamber_sound spec_9 j (certs_9 j) (checkAllJ_at ok_9 j) x
      (by intro i; fin_cases i <;> dsimp <;> linarith)
      (by intro v hv; simp only [spec_9, List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl | rfl <;> simp only [dot4] <;> push_cast <;> linarith)
      (by rw [abs_of_nonpos (by linarith)]; simp only [spec_9]; push_cast; ring)
      (by rw [abs_of_nonpos (by linarith)]; simp only [spec_9]; push_cast; ring)
      (by rw [abs_of_nonneg (by linarith)]; simp only [spec_9]; push_cast; ring)
      (by rw [abs_of_nonpos (by linarith)]; simp only [spec_9]; push_cast; ring)
      (by rw [abs_of_nonneg (by linarith)]; simp only [spec_9]; push_cast; ring)
      (by rw [abs_of_nonpos (by linarith)]; simp only [spec_9]; push_cast; ring)
      (by rw [abs_of_nonpos (by linarith)]; simp only [spec_9]; push_cast; ring)
      (by change max (x 0) (max (x 1) (x 2)) = x 2; exact le_antisymm (max_le (by linarith) (max_le (by linarith) (by linarith))) (le_trans (le_max_right _ _) (le_max_right _ _)))
      (by change max (x 1) (max (x 2) (x 3)) = x 2; exact le_antisymm (max_le (by linarith) (max_le (by linarith) (by linarith))) (le_trans (le_max_left _ _) (le_max_right _ _)))

private theorem bern_perm_5 (j : Fin 4) (x : Fin 4 → ℝ)
    (h0 : 0 ≤ x 0) (h1 : x 0 ≤ x 3) (h2 : x 3 ≤ x 2) (h3 : x 2 ≤ x 1) :
    bernGoal j (x 0) (x 1) (x 2) (x 3) := by
  rcases le_total (2 * x 2) (x 1 + x 3) with hL2 | hL2
  · exact chamber_sound spec_10 j (certs_10 j) (checkAllJ_at ok_10 j) x
      (by intro i; fin_cases i <;> dsimp <;> linarith)
      (by intro v hv; simp only [spec_10, List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl | rfl <;> simp only [dot4] <;> push_cast <;> linarith)
      (by rw [abs_of_nonpos (by linarith)]; simp only [spec_10]; push_cast; ring)
      (by rw [abs_of_nonneg (by linarith)]; simp only [spec_10]; push_cast; ring)
      (by rw [abs_of_nonneg (by linarith)]; simp only [spec_10]; push_cast; ring)
      (by rw [abs_of_nonpos (by linarith)]; simp only [spec_10]; push_cast; ring)
      (by rw [abs_of_nonneg (by linarith)]; simp only [spec_10]; push_cast; ring)
      (by rw [abs_of_nonpos (by linarith)]; simp only [spec_10]; push_cast; ring)
      (by rw [abs_of_nonneg (by linarith)]; simp only [spec_10]; push_cast; ring)
      (by change max (x 0) (max (x 1) (x 2)) = x 1; exact le_antisymm (max_le (by linarith) (max_le (by linarith) (by linarith))) (le_trans (le_max_left _ _) (le_max_right _ _)))
      (by change max (x 1) (max (x 2) (x 3)) = x 1; exact le_antisymm (max_le (by linarith) (max_le (by linarith) (by linarith))) (le_max_left _ _))
  · exact chamber_sound spec_11 j (certs_11 j) (checkAllJ_at ok_11 j) x
      (by intro i; fin_cases i <;> dsimp <;> linarith)
      (by intro v hv; simp only [spec_11, List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl | rfl <;> simp only [dot4] <;> push_cast <;> linarith)
      (by rw [abs_of_nonpos (by linarith)]; simp only [spec_11]; push_cast; ring)
      (by rw [abs_of_nonneg (by linarith)]; simp only [spec_11]; push_cast; ring)
      (by rw [abs_of_nonneg (by linarith)]; simp only [spec_11]; push_cast; ring)
      (by rw [abs_of_nonpos (by linarith)]; simp only [spec_11]; push_cast; ring)
      (by rw [abs_of_nonneg (by linarith)]; simp only [spec_11]; push_cast; ring)
      (by rw [abs_of_nonpos (by linarith)]; simp only [spec_11]; push_cast; ring)
      (by rw [abs_of_nonpos (by linarith)]; simp only [spec_11]; push_cast; ring)
      (by change max (x 0) (max (x 1) (x 2)) = x 1; exact le_antisymm (max_le (by linarith) (max_le (by linarith) (by linarith))) (le_trans (le_max_left _ _) (le_max_right _ _)))
      (by change max (x 1) (max (x 2) (x 3)) = x 1; exact le_antisymm (max_le (by linarith) (max_le (by linarith) (by linarith))) (le_max_left _ _))

private theorem bern_perm_6 (j : Fin 4) (x : Fin 4 → ℝ)
    (h0 : 0 ≤ x 1) (h1 : x 1 ≤ x 0) (h2 : x 0 ≤ x 2) (h3 : x 2 ≤ x 3) :
    bernGoal j (x 0) (x 1) (x 2) (x 3) := by
  rcases le_total (2 * x 2) (x 1 + x 3) with hL2 | hL2
  · exact chamber_sound spec_12 j (certs_12 j) (checkAllJ_at ok_12 j) x
      (by intro i; fin_cases i <;> dsimp <;> linarith)
      (by intro v hv; simp only [spec_12, List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl | rfl <;> simp only [dot4] <;> push_cast <;> linarith)
      (by rw [abs_of_nonneg (by linarith)]; simp only [spec_12]; push_cast; ring)
      (by rw [abs_of_nonpos (by linarith)]; simp only [spec_12]; push_cast; ring)
      (by rw [abs_of_nonpos (by linarith)]; simp only [spec_12]; push_cast; ring)
      (by rw [abs_of_nonpos (by linarith)]; simp only [spec_12]; push_cast; ring)
      (by rw [abs_of_nonpos (by linarith)]; simp only [spec_12]; push_cast; ring)
      (by rw [abs_of_nonneg (by linarith)]; simp only [spec_12]; push_cast; ring)
      (by rw [abs_of_nonneg (by linarith)]; simp only [spec_12]; push_cast; ring)
      (by change max (x 0) (max (x 1) (x 2)) = x 2; exact le_antisymm (max_le (by linarith) (max_le (by linarith) (by linarith))) (le_trans (le_max_right _ _) (le_max_right _ _)))
      (by change max (x 1) (max (x 2) (x 3)) = x 3; exact le_antisymm (max_le (by linarith) (max_le (by linarith) (by linarith))) (le_trans (le_max_right _ _) (le_max_right _ _)))
  · exact chamber_sound spec_13 j (certs_13 j) (checkAllJ_at ok_13 j) x
      (by intro i; fin_cases i <;> dsimp <;> linarith)
      (by intro v hv; simp only [spec_13, List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl | rfl <;> simp only [dot4] <;> push_cast <;> linarith)
      (by rw [abs_of_nonneg (by linarith)]; simp only [spec_13]; push_cast; ring)
      (by rw [abs_of_nonpos (by linarith)]; simp only [spec_13]; push_cast; ring)
      (by rw [abs_of_nonpos (by linarith)]; simp only [spec_13]; push_cast; ring)
      (by rw [abs_of_nonpos (by linarith)]; simp only [spec_13]; push_cast; ring)
      (by rw [abs_of_nonpos (by linarith)]; simp only [spec_13]; push_cast; ring)
      (by rw [abs_of_nonneg (by linarith)]; simp only [spec_13]; push_cast; ring)
      (by rw [abs_of_nonpos (by linarith)]; simp only [spec_13]; push_cast; ring)
      (by change max (x 0) (max (x 1) (x 2)) = x 2; exact le_antisymm (max_le (by linarith) (max_le (by linarith) (by linarith))) (le_trans (le_max_right _ _) (le_max_right _ _)))
      (by change max (x 1) (max (x 2) (x 3)) = x 3; exact le_antisymm (max_le (by linarith) (max_le (by linarith) (by linarith))) (le_trans (le_max_right _ _) (le_max_right _ _)))

private theorem bern_perm_7 (j : Fin 4) (x : Fin 4 → ℝ)
    (h0 : 0 ≤ x 1) (h1 : x 1 ≤ x 0) (h2 : x 0 ≤ x 3) (h3 : x 3 ≤ x 2) :
    bernGoal j (x 0) (x 1) (x 2) (x 3) := by
  exact chamber_sound spec_14 j (certs_14 j) (checkAllJ_at ok_14 j) x
    (by intro i; fin_cases i <;> dsimp <;> linarith)
    (by intro v hv; simp only [spec_14, List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> simp only [dot4] <;> push_cast <;> linarith)
    (by rw [abs_of_nonneg (by linarith)]; simp only [spec_14]; push_cast; ring)
    (by rw [abs_of_nonpos (by linarith)]; simp only [spec_14]; push_cast; ring)
    (by rw [abs_of_nonneg (by linarith)]; simp only [spec_14]; push_cast; ring)
    (by rw [abs_of_nonpos (by linarith)]; simp only [spec_14]; push_cast; ring)
    (by rw [abs_of_nonpos (by linarith)]; simp only [spec_14]; push_cast; ring)
    (by rw [abs_of_nonneg (by linarith)]; simp only [spec_14]; push_cast; ring)
    (by rw [abs_of_nonpos (by linarith)]; simp only [spec_14]; push_cast; ring)
    (by change max (x 0) (max (x 1) (x 2)) = x 2; exact le_antisymm (max_le (by linarith) (max_le (by linarith) (by linarith))) (le_trans (le_max_right _ _) (le_max_right _ _)))
    (by change max (x 1) (max (x 2) (x 3)) = x 2; exact le_antisymm (max_le (by linarith) (max_le (by linarith) (by linarith))) (le_trans (le_max_left _ _) (le_max_right _ _)))

private theorem bern_perm_8 (j : Fin 4) (x : Fin 4 → ℝ)
    (h0 : 0 ≤ x 1) (h1 : x 1 ≤ x 2) (h2 : x 2 ≤ x 0) (h3 : x 0 ≤ x 3) :
    bernGoal j (x 0) (x 1) (x 2) (x 3) := by
  rcases le_total (2 * x 2) (x 1 + x 3) with hL2 | hL2
  · exact chamber_sound spec_15 j (certs_15 j) (checkAllJ_at ok_15 j) x
      (by intro i; fin_cases i <;> dsimp <;> linarith)
      (by intro v hv; simp only [spec_15, List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl | rfl <;> simp only [dot4] <;> push_cast <;> linarith)
      (by rw [abs_of_nonneg (by linarith)]; simp only [spec_15]; push_cast; ring)
      (by rw [abs_of_nonpos (by linarith)]; simp only [spec_15]; push_cast; ring)
      (by rw [abs_of_nonpos (by linarith)]; simp only [spec_15]; push_cast; ring)
      (by rw [abs_of_nonneg (by linarith)]; simp only [spec_15]; push_cast; ring)
      (by rw [abs_of_nonpos (by linarith)]; simp only [spec_15]; push_cast; ring)
      (by rw [abs_of_nonneg (by linarith)]; simp only [spec_15]; push_cast; ring)
      (by rw [abs_of_nonneg (by linarith)]; simp only [spec_15]; push_cast; ring)
      (by change max (x 0) (max (x 1) (x 2)) = x 0; exact le_antisymm (max_le (by linarith) (max_le (by linarith) (by linarith))) (le_max_left _ _))
      (by change max (x 1) (max (x 2) (x 3)) = x 3; exact le_antisymm (max_le (by linarith) (max_le (by linarith) (by linarith))) (le_trans (le_max_right _ _) (le_max_right _ _)))
  · exact chamber_sound spec_16 j (certs_16 j) (checkAllJ_at ok_16 j) x
      (by intro i; fin_cases i <;> dsimp <;> linarith)
      (by intro v hv; simp only [spec_16, List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl | rfl <;> simp only [dot4] <;> push_cast <;> linarith)
      (by rw [abs_of_nonneg (by linarith)]; simp only [spec_16]; push_cast; ring)
      (by rw [abs_of_nonpos (by linarith)]; simp only [spec_16]; push_cast; ring)
      (by rw [abs_of_nonpos (by linarith)]; simp only [spec_16]; push_cast; ring)
      (by rw [abs_of_nonneg (by linarith)]; simp only [spec_16]; push_cast; ring)
      (by rw [abs_of_nonpos (by linarith)]; simp only [spec_16]; push_cast; ring)
      (by rw [abs_of_nonneg (by linarith)]; simp only [spec_16]; push_cast; ring)
      (by rw [abs_of_nonpos (by linarith)]; simp only [spec_16]; push_cast; ring)
      (by change max (x 0) (max (x 1) (x 2)) = x 0; exact le_antisymm (max_le (by linarith) (max_le (by linarith) (by linarith))) (le_max_left _ _))
      (by change max (x 1) (max (x 2) (x 3)) = x 3; exact le_antisymm (max_le (by linarith) (max_le (by linarith) (by linarith))) (le_trans (le_max_right _ _) (le_max_right _ _)))

private theorem bern_perm_9 (j : Fin 4) (x : Fin 4 → ℝ)
    (h0 : 0 ≤ x 1) (h1 : x 1 ≤ x 2) (h2 : x 2 ≤ x 3) (h3 : x 3 ≤ x 0) :
    bernGoal j (x 0) (x 1) (x 2) (x 3) := by
  rcases le_total (2 * x 2) (x 1 + x 3) with hL2 | hL2
  · exact chamber_sound spec_17 j (certs_17 j) (checkAllJ_at ok_17 j) x
      (by intro i; fin_cases i <;> dsimp <;> linarith)
      (by intro v hv; simp only [spec_17, List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl | rfl <;> simp only [dot4] <;> push_cast <;> linarith)
      (by rw [abs_of_nonneg (by linarith)]; simp only [spec_17]; push_cast; ring)
      (by rw [abs_of_nonpos (by linarith)]; simp only [spec_17]; push_cast; ring)
      (by rw [abs_of_nonpos (by linarith)]; simp only [spec_17]; push_cast; ring)
      (by rw [abs_of_nonneg (by linarith)]; simp only [spec_17]; push_cast; ring)
      (by rw [abs_of_nonpos (by linarith)]; simp only [spec_17]; push_cast; ring)
      (by rw [abs_of_nonneg (by linarith)]; simp only [spec_17]; push_cast; ring)
      (by rw [abs_of_nonneg (by linarith)]; simp only [spec_17]; push_cast; ring)
      (by change max (x 0) (max (x 1) (x 2)) = x 0; exact le_antisymm (max_le (by linarith) (max_le (by linarith) (by linarith))) (le_max_left _ _))
      (by change max (x 1) (max (x 2) (x 3)) = x 3; exact le_antisymm (max_le (by linarith) (max_le (by linarith) (by linarith))) (le_trans (le_max_right _ _) (le_max_right _ _)))
  · exact chamber_sound spec_18 j (certs_18 j) (checkAllJ_at ok_18 j) x
      (by intro i; fin_cases i <;> dsimp <;> linarith)
      (by intro v hv; simp only [spec_18, List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl | rfl <;> simp only [dot4] <;> push_cast <;> linarith)
      (by rw [abs_of_nonneg (by linarith)]; simp only [spec_18]; push_cast; ring)
      (by rw [abs_of_nonpos (by linarith)]; simp only [spec_18]; push_cast; ring)
      (by rw [abs_of_nonpos (by linarith)]; simp only [spec_18]; push_cast; ring)
      (by rw [abs_of_nonneg (by linarith)]; simp only [spec_18]; push_cast; ring)
      (by rw [abs_of_nonpos (by linarith)]; simp only [spec_18]; push_cast; ring)
      (by rw [abs_of_nonneg (by linarith)]; simp only [spec_18]; push_cast; ring)
      (by rw [abs_of_nonpos (by linarith)]; simp only [spec_18]; push_cast; ring)
      (by change max (x 0) (max (x 1) (x 2)) = x 0; exact le_antisymm (max_le (by linarith) (max_le (by linarith) (by linarith))) (le_max_left _ _))
      (by change max (x 1) (max (x 2) (x 3)) = x 3; exact le_antisymm (max_le (by linarith) (max_le (by linarith) (by linarith))) (le_trans (le_max_right _ _) (le_max_right _ _)))

private theorem bern_perm_10 (j : Fin 4) (x : Fin 4 → ℝ)
    (h0 : 0 ≤ x 1) (h1 : x 1 ≤ x 3) (h2 : x 3 ≤ x 0) (h3 : x 0 ≤ x 2) :
    bernGoal j (x 0) (x 1) (x 2) (x 3) := by
  exact chamber_sound spec_19 j (certs_19 j) (checkAllJ_at ok_19 j) x
    (by intro i; fin_cases i <;> dsimp <;> linarith)
    (by intro v hv; simp only [spec_19, List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> simp only [dot4] <;> push_cast <;> linarith)
    (by rw [abs_of_nonneg (by linarith)]; simp only [spec_19]; push_cast; ring)
    (by rw [abs_of_nonpos (by linarith)]; simp only [spec_19]; push_cast; ring)
    (by rw [abs_of_nonneg (by linarith)]; simp only [spec_19]; push_cast; ring)
    (by rw [abs_of_nonpos (by linarith)]; simp only [spec_19]; push_cast; ring)
    (by rw [abs_of_nonpos (by linarith)]; simp only [spec_19]; push_cast; ring)
    (by rw [abs_of_nonneg (by linarith)]; simp only [spec_19]; push_cast; ring)
    (by rw [abs_of_nonpos (by linarith)]; simp only [spec_19]; push_cast; ring)
    (by change max (x 0) (max (x 1) (x 2)) = x 2; exact le_antisymm (max_le (by linarith) (max_le (by linarith) (by linarith))) (le_trans (le_max_right _ _) (le_max_right _ _)))
    (by change max (x 1) (max (x 2) (x 3)) = x 2; exact le_antisymm (max_le (by linarith) (max_le (by linarith) (by linarith))) (le_trans (le_max_left _ _) (le_max_right _ _)))

private theorem bern_perm_11 (j : Fin 4) (x : Fin 4 → ℝ)
    (h0 : 0 ≤ x 1) (h1 : x 1 ≤ x 3) (h2 : x 3 ≤ x 2) (h3 : x 2 ≤ x 0) :
    bernGoal j (x 0) (x 1) (x 2) (x 3) := by
  exact chamber_sound spec_20 j (certs_20 j) (checkAllJ_at ok_20 j) x
    (by intro i; fin_cases i <;> dsimp <;> linarith)
    (by intro v hv; simp only [spec_20, List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> simp only [dot4] <;> push_cast <;> linarith)
    (by rw [abs_of_nonneg (by linarith)]; simp only [spec_20]; push_cast; ring)
    (by rw [abs_of_nonpos (by linarith)]; simp only [spec_20]; push_cast; ring)
    (by rw [abs_of_nonneg (by linarith)]; simp only [spec_20]; push_cast; ring)
    (by rw [abs_of_nonneg (by linarith)]; simp only [spec_20]; push_cast; ring)
    (by rw [abs_of_nonpos (by linarith)]; simp only [spec_20]; push_cast; ring)
    (by rw [abs_of_nonneg (by linarith)]; simp only [spec_20]; push_cast; ring)
    (by rw [abs_of_nonpos (by linarith)]; simp only [spec_20]; push_cast; ring)
    (by change max (x 0) (max (x 1) (x 2)) = x 0; exact le_antisymm (max_le (by linarith) (max_le (by linarith) (by linarith))) (le_max_left _ _))
    (by change max (x 1) (max (x 2) (x 3)) = x 2; exact le_antisymm (max_le (by linarith) (max_le (by linarith) (by linarith))) (le_trans (le_max_left _ _) (le_max_right _ _)))

private theorem bern_ineq_all (j : Fin 4) (a b c d : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    bernGoal j a b c d := by
  let x : Fin 4 → ℝ := ![a, b, c, d]
  have hx : ∀ i : Fin 4, 0 ≤ x i := by
    intro i; fin_cases i <;> simpa [x]
  change bernGoal j (x 0) (x 1) (x 2) (x 3)
  rcases le_total (x 0) (x 1) with h01 | h01 <;> rcases le_total (x 2) (x 3) with h23 | h23
  · rcases le_total (x 0) (x 2) with hA | hA
    · rcases le_total (x 1) (x 2) with hB | hB
      · exact bern_perm_0 j x (hx _) (by linarith) (by linarith) (by linarith)
      · rcases le_total (x 1) (x 3) with hC | hC
        · exact bern_perm_2 j x (hx _) (by linarith) (by linarith) (by linarith)
        · exact bern_perm_3 j x (hx _) (by linarith) (by linarith) (by linarith)
    · rcases le_total (x 3) (x 0) with hB | hB
      · rw [bernGoal_rev]
        exact bern_perm_7 j (fun i => x ⟨3 - i.1, by omega⟩) (hx _) (by simp; linarith) (by simp; linarith) (by simp; linarith)
      · rcases le_total (x 3) (x 1) with hC | hC
        · rw [bernGoal_rev]
          exact bern_perm_10 j (fun i => x ⟨3 - i.1, by omega⟩) (hx _) (by simp; linarith) (by simp; linarith) (by simp; linarith)
        · rw [bernGoal_rev]
          exact bern_perm_11 j (fun i => x ⟨3 - i.1, by omega⟩) (hx _) (by simp; linarith) (by simp; linarith) (by simp; linarith)
  · rcases le_total (x 0) (x 3) with hA | hA
    · rcases le_total (x 1) (x 3) with hB | hB
      · exact bern_perm_1 j x (hx _) (by linarith) (by linarith) (by linarith)
      · rcases le_total (x 1) (x 2) with hC | hC
        · exact bern_perm_4 j x (hx _) (by linarith) (by linarith) (by linarith)
        · exact bern_perm_5 j x (hx _) (by linarith) (by linarith) (by linarith)
    · rcases le_total (x 2) (x 0) with hB | hB
      · rw [bernGoal_rev]
        exact bern_perm_1 j (fun i => x ⟨3 - i.1, by omega⟩) (hx _) (by simp; linarith) (by simp; linarith) (by simp; linarith)
      · rcases le_total (x 2) (x 1) with hC | hC
        · rw [bernGoal_rev]
          exact bern_perm_4 j (fun i => x ⟨3 - i.1, by omega⟩) (hx _) (by simp; linarith) (by simp; linarith) (by simp; linarith)
        · rw [bernGoal_rev]
          exact bern_perm_5 j (fun i => x ⟨3 - i.1, by omega⟩) (hx _) (by simp; linarith) (by simp; linarith) (by simp; linarith)
  · rcases le_total (x 1) (x 2) with hA | hA
    · rcases le_total (x 0) (x 2) with hB | hB
      · exact bern_perm_6 j x (hx _) (by linarith) (by linarith) (by linarith)
      · rcases le_total (x 0) (x 3) with hC | hC
        · exact bern_perm_8 j x (hx _) (by linarith) (by linarith) (by linarith)
        · exact bern_perm_9 j x (hx _) (by linarith) (by linarith) (by linarith)
    · rcases le_total (x 3) (x 1) with hB | hB
      · rw [bernGoal_rev]
        exact bern_perm_6 j (fun i => x ⟨3 - i.1, by omega⟩) (hx _) (by simp; linarith) (by simp; linarith) (by simp; linarith)
      · rcases le_total (x 3) (x 0) with hC | hC
        · rw [bernGoal_rev]
          exact bern_perm_8 j (fun i => x ⟨3 - i.1, by omega⟩) (hx _) (by simp; linarith) (by simp; linarith) (by simp; linarith)
        · rw [bernGoal_rev]
          exact bern_perm_9 j (fun i => x ⟨3 - i.1, by omega⟩) (hx _) (by simp; linarith) (by simp; linarith) (by simp; linarith)
  · rcases le_total (x 1) (x 3) with hA | hA
    · rcases le_total (x 0) (x 3) with hB | hB
      · exact bern_perm_7 j x (hx _) (by linarith) (by linarith) (by linarith)
      · rcases le_total (x 0) (x 2) with hC | hC
        · exact bern_perm_10 j x (hx _) (by linarith) (by linarith) (by linarith)
        · exact bern_perm_11 j x (hx _) (by linarith) (by linarith) (by linarith)
    · rcases le_total (x 2) (x 1) with hB | hB
      · rw [bernGoal_rev]
        exact bern_perm_0 j (fun i => x ⟨3 - i.1, by omega⟩) (hx _) (by simp; linarith) (by simp; linarith) (by simp; linarith)
      · rcases le_total (x 2) (x 0) with hC | hC
        · rw [bernGoal_rev]
          exact bern_perm_2 j (fun i => x ⟨3 - i.1, by omega⟩) (hx _) (by simp; linarith) (by simp; linarith) (by simp; linarith)
        · rw [bernGoal_rev]
          exact bern_perm_3 j (fun i => x ⟨3 - i.1, by omega⟩) (hx _) (by simp; linarith) (by simp; linarith) (by simp; linarith)

-- ============================================================================
-- Section 5: Bernstein combination for all `p ∈ [29/125, 3/10]`
-- ============================================================================

private lemma bernstein_decomp (p : ℝ) (b0 b1 b2 : Bool) :
    (if b0 then p else 1 - p) * (if b1 then p else 1 - p) * (if b2 then p else 1 - p) =
    let t := (p - 29 / 125) / (3 / 10 - 29 / 125)
    (1 - t) ^ 3 * ((bwNum (boolCount3 b0 b1 b2) 0 : ℝ) / (bwDen 0 : ℝ)) +
    3 * t * (1 - t) ^ 2 * ((bwNum (boolCount3 b0 b1 b2) 1 : ℝ) / (bwDen 1 : ℝ)) +
    3 * t ^ 2 * (1 - t) * ((bwNum (boolCount3 b0 b1 b2) 2 : ℝ) / (bwDen 2 : ℝ)) +
    t ^ 3 * ((bwNum (boolCount3 b0 b1 b2) 3 : ℝ) / (bwDen 3 : ℝ)) := by
  cases b0 <;> cases b1 <;> cases b2 <;>
    simp only [boolCount3, bwNum, bwDen, Bool.toNat_true, Bool.toNat_false,
      ↓reduceIte, Bool.false_eq_true] <;>
    push_cast <;> ring

private theorem local_step_ineq {p : ℝ} (hpL : (29 : ℝ) / 125 ≤ p) (hpR : p ≤ 3 / 10)
    (a b c d : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    (1001 / 1000 : ℝ) * ((phi a b c + phi b c d) / 2) -
      ((-51 : ℝ) * T0 a b c d + (583 / 5 : ℝ) * T1 a b c d) ≤
    ∑ b0 : Bool, ∑ b1 : Bool, ∑ b2 : Bool,
      (if b0 then p else 1 - p) * (if b1 then p else 1 - p) * (if b2 then p else 1 - p) *
        phi (combR b0 a b) (combR b1 b c) (combR b2 c d) := by
  let t : ℝ := (p - 29 / 125) / (3 / 10 - 29 / 125)
  have ht0 : 0 ≤ t := div_nonneg (by linarith) (by norm_num)
  have ht1 : 0 ≤ 1 - t := by
    have : t ≤ 1 := (div_le_one (by norm_num)).mpr (by linarith)
    linarith
  have h0 := bern_ineq_all 0 a b c d ha hb hc hd
  have h1 := bern_ineq_all 1 a b c d ha hb hc hd
  have h2 := bern_ineq_all 2 a b c d ha hb hc hd
  have h3 := bern_ineq_all 3 a b c d ha hb hc hd
  unfold bernGoal at h0 h1 h2 h3
  have hw0 : 0 ≤ (1 - t) ^ 3 := by positivity
  have hw1 : 0 ≤ 3 * t * (1 - t) ^ 2 := by positivity
  have hw2 : 0 ≤ 3 * t ^ 2 * (1 - t) := by positivity
  have hw3 : 0 ≤ t ^ 3 := by positivity
  have hcomb :
      ((1 - t) ^ 3 + 3 * t * (1 - t) ^ 2 + 3 * t ^ 2 * (1 - t) + t ^ 3) *
        ((1001 / 1000 : ℝ) * ((phi a b c + phi b c d) / 2) -
          ((-51 : ℝ) * T0 a b c d + (583 / 5 : ℝ) * T1 a b c d)) ≤
      (1 - t) ^ 3 * bernSum 0 a b c d + 3 * t * (1 - t) ^ 2 * bernSum 1 a b c d +
        3 * t ^ 2 * (1 - t) * bernSum 2 a b c d + t ^ 3 * bernSum 3 a b c d := by
    nlinarith
  have hsum1 : (1 - t) ^ 3 + 3 * t * (1 - t) ^ 2 + 3 * t ^ 2 * (1 - t) + t ^ 3 = 1 := by ring
  rw [hsum1, one_mul] at hcomb
  refine hcomb.trans_eq ?_
  unfold bernSum
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b0 _ => Finset.sum_congr rfl fun b1 _ =>
    Finset.sum_congr rfl fun b2 _ => ?_
  rw [bernstein_decomp p b0 b1 b2]
  dsimp only [t]
  ring

-- ============================================================================
-- Section 6: 3-coin Bernoulli sum, padded rows, telescoping, and main theorem
-- ============================================================================

private lemma sum_prod_bernoulli_triple {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ℝ) {i₁ i₂ i₃ : ι} (h12 : i₁ ≠ i₂) (h13 : i₁ ≠ i₃) (h23 : i₂ ≠ i₃)
    (f : Bool → Bool → Bool → ℝ) :
    (∑ b : ι → Bool, (∏ i : ι, if b i then p else 1 - p) * f (b i₁) (b i₂) (b i₃)) =
      ∑ b0 : Bool, ∑ b1 : Bool, ∑ b2 : Bool,
        (if b0 then p else 1 - p) * (if b1 then p else 1 - p) * (if b2 then p else 1 - p) *
          f b0 b1 b2 := by
  let e : (ι → Bool) ≃ Bool × ({q : ι // q ≠ i₁} → Bool) :=
    { toFun := fun b => (b i₁, fun q => b q.1)
      invFun := fun tu q => if h : q = i₁ then tu.1 else tu.2 ⟨q, h⟩
      left_inv := fun b => by
        funext q; by_cases hq : q = i₁
        · subst hq; simp
        · simp [hq]
      right_inv := fun ⟨t, u⟩ => by
        ext
        · simp
        · rename_i q; simp [q.2] }
  rw [Fintype.sum_equiv e _ (fun tu : Bool × ({q : ι // q ≠ i₁} → Bool) =>
      ((if tu.1 then p else 1 - p) * ∏ q : {q : ι // q ≠ i₁}, if tu.2 q then p else 1 - p) *
        f tu.1 (tu.2 ⟨i₂, h12.symm⟩) (tu.2 ⟨i₃, h13.symm⟩))]
  · rw [Fintype.sum_prod_type]
    have hinner : ∀ b0 : Bool,
        (∑ u : {q : ι // q ≠ i₁} → Bool,
          ((if b0 then p else 1 - p) * ∏ q : {q : ι // q ≠ i₁}, if u q then p else 1 - p) *
            f b0 (u ⟨i₂, h12.symm⟩) (u ⟨i₃, h13.symm⟩)) =
        ∑ b1 : Bool, ∑ b2 : Bool,
          (if b0 then p else 1 - p) * (if b1 then p else 1 - p) * (if b2 then p else 1 - p) *
            f b0 b1 b2 := by
      intro b0
      have hfac :
          (∑ u : {q : ι // q ≠ i₁} → Bool,
            ((if b0 then p else 1 - p) * ∏ q : {q : ι // q ≠ i₁}, if u q then p else 1 - p) *
              f b0 (u ⟨i₂, h12.symm⟩) (u ⟨i₃, h13.symm⟩)) =
          (if b0 then p else 1 - p) *
            (∑ u : {q : ι // q ≠ i₁} → Bool,
              (∏ q : {q : ι // q ≠ i₁}, if u q then p else 1 - p) *
                f b0 (u ⟨i₂, h12.symm⟩) (u ⟨i₃, h13.symm⟩)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ => by ring
      have hne' : (⟨i₂, h12.symm⟩ : {q : ι // q ≠ i₁}) ≠ ⟨i₃, h13.symm⟩ := by
        intro h; exact h23 (congrArg Subtype.val h)
      rw [hfac, sum_prod_bernoulli_pair p hne' (f b0)]
      simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]
      ring
    simp_rw [hinner]
  · intro b
    simp only [e, Equiv.coe_fn_mk]
    congr 1
    exact Fintype.prod_eq_mul_prod_subtype_ne (fun i : ι => if b i then p else 1 - p) i₁

private noncomputable def padRow (c : ℕ × ℕ → Bool) (n : ℕ) (j : ℤ) : ℝ :=
  if 0 ≤ j ∧ j ≤ n then ((row c n).getD j.toNat 0 : ℝ) else 0

private lemma padRow_nonneg (c : ℕ × ℕ → Bool) (n : ℕ) (j : ℤ) : 0 ≤ padRow c n j := by
  unfold padRow; split_ifs <;> positivity

private lemma padRow_eq_zero_of_lt (c : ℕ × ℕ → Bool) (n : ℕ) {j : ℤ} (hj : j < 0) :
    padRow c n j = 0 := by
  unfold padRow; rw [if_neg (by omega)]

private lemma padRow_eq_zero_of_gt (c : ℕ × ℕ → Bool) (n : ℕ) {j : ℤ} (hj : (n : ℤ) < j) :
    padRow c n j = 0 := by
  unfold padRow; rw [if_neg (by omega)]

private lemma padRow_zero_val (c : ℕ × ℕ → Bool) (n : ℕ) : padRow c n 0 = 1 := by
  unfold padRow
  rw [if_pos ⟨le_rfl, by omega⟩, Int.toNat_zero, row_getD_zero]
  norm_num

private lemma padRow_last_val (c : ℕ × ℕ → Bool) (n : ℕ) : padRow c n n = 1 := by
  unfold padRow
  rw [if_pos ⟨by omega, le_rfl⟩, Int.toNat_natCast, row_getD_last]
  norm_num

private lemma padRow_succ (c_old : ℕ × ℕ → Bool) (n : ℕ) (b_pad : Fin (n + 6) → Bool) (j : ℤ)
    (hj1 : -2 ≤ j) (hj2 : j ≤ n + 3) :
    let c_of : ℕ × ℕ → Bool := fun ij =>
      if h : ij.1 = n + 1 ∧ ij.2 < n + 2 then b_pad ⟨ij.2 + 2, by omega⟩ else c_old ij
    padRow c_of (n + 1) j =
      combR (b_pad ⟨(j + 2).toNat, by omega⟩) (padRow c_old n (j - 1)) (padRow c_old n j) := by
  intro c_of
  have hprev : row c_of n = row c_old n :=
    row_congr c_of c_old n (fun r k hr _ => by simp [c_of, show r ≠ n + 1 by omega])
  by_cases hj0 : j < 0
  · rw [padRow_eq_zero_of_lt _ _ hj0, padRow_eq_zero_of_lt _ _ (by omega),
      padRow_eq_zero_of_lt _ _ hj0]
    cases b_pad ⟨(j + 2).toNat, by omega⟩ <;> simp [combR]
  · by_cases hjn : (n : ℤ) + 1 < j
    · rw [padRow_eq_zero_of_gt _ _ (by omega : ((n + 1 : ℕ) : ℤ) < j),
        padRow_eq_zero_of_gt _ _ (by omega : (n : ℤ) < j - 1),
        padRow_eq_zero_of_gt _ _ (by omega : (n : ℤ) < j)]
      cases b_pad ⟨(j + 2).toNat, by omega⟩ <;> simp [combR]
    · by_cases hje0 : j = 0
      · subst hje0
        rw [padRow_zero_val, padRow_eq_zero_of_lt _ _ (by omega), padRow_zero_val]
        cases b_pad ⟨((0 : ℤ) + 2).toNat, by omega⟩ <;> simp [combR]
      · by_cases hjen : j = (n : ℤ) + 1
        · subst hjen
          have h1 : padRow c_of (n + 1) ((n : ℤ) + 1) = 1 := by
            simpa [Nat.cast_add, Nat.cast_one] using padRow_last_val c_of (n + 1)
          have h2 : padRow c_old n ((n : ℤ) + 1 - 1) = 1 := by
            simpa using padRow_last_val c_old n
          have h3 : padRow c_old n ((n : ℤ) + 1) = 0 := padRow_eq_zero_of_gt c_old n (by omega)
          rw [h1, h2, h3]
          cases b_pad ⟨((n : ℤ) + 1 + 2).toNat, by omega⟩ <;> simp [combR]
        · have hjm_nat : (j - 1).toNat = j.toNat - 1 := by omega
          have hjp_nat : (j + 2).toNat = j.toNat + 2 := by omega
          unfold padRow
          rw [if_pos (by omega : 0 ≤ j ∧ j ≤ ((n + 1 : ℕ) : ℤ)),
              if_pos (by omega : 0 ≤ j - 1 ∧ j - 1 ≤ (n : ℤ)),
              if_pos (by omega : 0 ≤ j ∧ j ≤ (n : ℤ))]
          rw [row_succ_getD c_of n j.toNat (by omega), hprev]
          have hne0 : j.toNat ≠ 0 := by omega
          rw [if_neg hne0, combine_cast_real]
          have hcoin : c_of (n + 1, j.toNat) = b_pad ⟨(j + 2).toNat, by omega⟩ := by
            dsimp only [c_of]
            rw [dif_pos ⟨rfl, by omega⟩]
            congr 1; apply Fin.ext; exact hjp_nat.symm
          rw [hcoin, hjm_nat]
          rfl

private noncomputable def PhiRow (c : ℕ × ℕ → Bool) (n : ℕ) : ℝ :=
  ∑ j ∈ Finset.Icc (-1 : ℤ) (n + 1),
    phi (padRow c n (j - 1)) (padRow c n j) (padRow c n (j + 1))

private lemma PhiRow_congr (c₁ c₂ : ℕ × ℕ → Bool) (n : ℕ)
    (h : ∀ r j, r ≤ n → j ≤ n → c₁ (r, j) = c₂ (r, j)) :
    PhiRow c₁ n = PhiRow c₂ n := by
  unfold PhiRow padRow
  rw [row_congr c₁ c₂ n h]

private lemma PhiRow_zero (c : ℕ × ℕ → Bool) : PhiRow c 0 = 2000 := by
  unfold PhiRow
  have hIcc : Finset.Icc (-1 : ℤ) ((0 : ℕ) + 1) = {-1, 0, 1} := by decide
  rw [hIcc]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  have hp_m2 : padRow c 0 (-2) = 0 := padRow_eq_zero_of_lt c 0 (by omega)
  have hp_m1 : padRow c 0 (-1) = 0 := padRow_eq_zero_of_lt c 0 (by omega)
  have hp_0 : padRow c 0 0 = 1 := padRow_zero_val c 0
  have hp_1 : padRow c 0 1 = 0 := padRow_eq_zero_of_gt c 0 (by omega)
  have hp_2 : padRow c 0 2 = 0 := padRow_eq_zero_of_gt c 0 (by omega)
  norm_num [hp_m2, hp_m1, hp_0, hp_1, hp_2, phi]

private lemma sum_padRow_Icc (c : ℕ × ℕ → Bool) (n : ℕ) (a b : ℤ)
    (ha : a ≤ 0) (hb : (n : ℤ) ≤ b) :
    (∑ j ∈ Finset.Icc a b, padRow c n j) = ((row c n).sum : ℝ) := by
  have hsub : Finset.Icc (0 : ℤ) n ⊆ Finset.Icc a b := Finset.Icc_subset_Icc ha hb
  rw [← Finset.sum_subset hsub]
  · rw [row_sum_eq_finset_sum]
    refine Finset.sum_nbij (fun j : ℤ => j.toNat) ?_ ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_Icc] at hj
      exact Finset.mem_range.mpr (by omega)
    · intro j₁ hj₁ j₂ hj₂ h
      simp only [Finset.mem_coe, Finset.mem_Icc] at hj₁ hj₂
      dsimp at h; omega
    · intro k hk
      simp only [Finset.mem_coe, Finset.mem_range] at hk
      exact ⟨(k : ℤ), Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩), Int.toNat_natCast k⟩
    · intro j hj
      simp only [Finset.mem_Icc] at hj
      unfold padRow
      rw [if_pos hj]
  · intro j _ hj
    simp only [Finset.mem_Icc] at hj
    unfold padRow
    rw [if_neg hj]

private lemma sum_shift_Icc (f : ℤ → ℝ) (a b s : ℤ) :
    (∑ j ∈ Finset.Icc a b, f (j + s)) = ∑ k ∈ Finset.Icc (a + s) (b + s), f k := by
  refine Finset.sum_nbij (fun j => j + s) ?_ ?_ ?_ ?_
  · intro j hj; simp only [Finset.mem_Icc] at hj ⊢; omega
  · intro _ _ _ _ h; dsimp at h; omega
  · intro k hk; simp only [Finset.mem_coe, Finset.mem_Icc] at hk
    exact ⟨k - s, Finset.mem_coe.mpr (Finset.mem_Icc.mpr (by omega)), by dsimp; omega⟩
  · intro _ _; rfl

private lemma PhiRow_le_sum (c : ℕ × ℕ → Bool) (n : ℕ) :
    PhiRow c n ≤ 3156 * ((row c n).sum : ℝ) := by
  unfold PhiRow
  have h1 :
      (∑ j ∈ Finset.Icc (-1 : ℤ) (n + 1),
        phi (padRow c n (j - 1)) (padRow c n j) (padRow c n (j + 1))) ≤
      ∑ j ∈ Finset.Icc (-1 : ℤ) (n + 1),
        1052 * (padRow c n (j - 1) + padRow c n j + padRow c n (j + 1)) :=
    Finset.sum_le_sum fun j _ =>
      phi_le_sum (padRow_nonneg _ _ _) (padRow_nonneg _ _ _) (padRow_nonneg _ _ _)
  refine h1.trans_eq ?_
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib]
  have s1 : (∑ j ∈ Finset.Icc (-1 : ℤ) (n + 1), padRow c n (j - 1)) = ((row c n).sum : ℝ) := by
    have := sum_shift_Icc (padRow c n) (-1) (n + 1) (-1)
    simp only [sub_eq_add_neg] at this ⊢
    rw [this]
    exact sum_padRow_Icc c n _ _ (by omega) (by omega)
  have s2 : (∑ j ∈ Finset.Icc (-1 : ℤ) (n + 1), padRow c n j) = ((row c n).sum : ℝ) :=
    sum_padRow_Icc c n _ _ (by omega) (by omega)
  have s3 : (∑ j ∈ Finset.Icc (-1 : ℤ) (n + 1), padRow c n (j + 1)) = ((row c n).sum : ℝ) := by
    rw [sum_shift_Icc]
    exact sum_padRow_Icc c n _ _ (by omega) (by omega)
  rw [s1, s2, s3]; ring

private lemma sum_T0_zero (c : ℕ × ℕ → Bool) (n : ℕ) :
    (∑ j ∈ Finset.Icc (-1 : ℤ) (n + 2),
      T0 (padRow c n (j - 2)) (padRow c n (j - 1)) (padRow c n j) (padRow c n (j + 1))) = 0 := by
  unfold T0
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have s1 : (∑ j ∈ Finset.Icc (-1 : ℤ) (n + 2), padRow c n (j - 2)) = ((row c n).sum : ℝ) := by
    have := sum_shift_Icc (padRow c n) (-1) (n + 2) (-2)
    simpa [sub_eq_add_neg] using this.trans (sum_padRow_Icc c n _ _ (by omega) (by omega))
  have s2 : (∑ j ∈ Finset.Icc (-1 : ℤ) (n + 2), padRow c n (j - 1)) = ((row c n).sum : ℝ) := by
    have := sum_shift_Icc (padRow c n) (-1) (n + 2) (-1)
    simpa [sub_eq_add_neg] using this.trans (sum_padRow_Icc c n _ _ (by omega) (by omega))
  have s3 : (∑ j ∈ Finset.Icc (-1 : ℤ) (n + 2), padRow c n j) = ((row c n).sum : ℝ) :=
    sum_padRow_Icc c n _ _ (by omega) (by omega)
  have s4 : (∑ j ∈ Finset.Icc (-1 : ℤ) (n + 2), padRow c n (j + 1)) = ((row c n).sum : ℝ) := by
    rw [sum_shift_Icc]
    exact sum_padRow_Icc c n _ _ (by omega) (by omega)
  rw [s1, s2, s3, s4]; ring

private lemma sum_abs_diff_Icc (c : ℕ × ℕ → Bool) (n : ℕ) (a b : ℤ)
    (ha : a ≤ -1) (hb : (n : ℤ) ≤ b) :
    (∑ j ∈ Finset.Icc a b, |padRow c n j - padRow c n (j + 1)|) =
      ∑ j ∈ Finset.Icc (-1 : ℤ) n, |padRow c n j - padRow c n (j + 1)| := by
  have hsub : Finset.Icc (-1 : ℤ) n ⊆ Finset.Icc a b := Finset.Icc_subset_Icc ha hb
  rw [← Finset.sum_subset hsub]
  intro j _ hj
  simp only [Finset.mem_Icc] at hj
  by_cases hlt : j < -1
  · rw [padRow_eq_zero_of_lt c n (by omega), padRow_eq_zero_of_lt c n (by omega)]; simp
  · rw [padRow_eq_zero_of_gt c n (by omega), padRow_eq_zero_of_gt c n (by omega)]; simp

private lemma sum_T1_zero (c : ℕ × ℕ → Bool) (n : ℕ) :
    (∑ j ∈ Finset.Icc (-1 : ℤ) (n + 2),
      T1 (padRow c n (j - 2)) (padRow c n (j - 1)) (padRow c n j) (padRow c n (j + 1))) = 0 := by
  unfold T1
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  let g : ℤ → ℝ := fun k => |padRow c n k - padRow c n (k + 1)|
  have s1 : (∑ j ∈ Finset.Icc (-1 : ℤ) (n + 2), |padRow c n (j - 2) - padRow c n (j - 1)|) =
      ∑ k ∈ Finset.Icc (-1 : ℤ) n, g k := by
    have hrew : (∑ j ∈ Finset.Icc (-1 : ℤ) (n + 2), |padRow c n (j - 2) - padRow c n (j - 1)|) =
        ∑ j ∈ Finset.Icc (-1 : ℤ) (n + 2), g (j + (-2)) := by
      refine Finset.sum_congr rfl fun j _ => by
        dsimp only [g]
        rw [show j + (-2) + 1 = j - 1 by omega, show j + (-2) = j - 2 by omega]
    rw [hrew, sum_shift_Icc]
    exact sum_abs_diff_Icc c n _ _ (by omega) (by omega)
  have s2 : (∑ j ∈ Finset.Icc (-1 : ℤ) (n + 2), |padRow c n (j - 1) - padRow c n j|) =
      ∑ k ∈ Finset.Icc (-1 : ℤ) n, g k := by
    have hrew : (∑ j ∈ Finset.Icc (-1 : ℤ) (n + 2), |padRow c n (j - 1) - padRow c n j|) =
        ∑ j ∈ Finset.Icc (-1 : ℤ) (n + 2), g (j + (-1)) := by
      refine Finset.sum_congr rfl fun j _ => by
        dsimp only [g]
        rw [show j + (-1) + 1 = j by omega, show j + (-1) = j - 1 by omega]
    rw [hrew, sum_shift_Icc]
    exact sum_abs_diff_Icc c n _ _ (by omega) (by omega)
  have s3 : (∑ j ∈ Finset.Icc (-1 : ℤ) (n + 2), |padRow c n j - padRow c n (j + 1)|) =
      ∑ k ∈ Finset.Icc (-1 : ℤ) n, g k :=
    sum_abs_diff_Icc c n _ _ (by omega) (by omega)
  rw [s1, s2, s3]; ring

private lemma sum_phi_avg_eq (c : ℕ × ℕ → Bool) (n : ℕ) :
    (∑ j ∈ Finset.Icc (-1 : ℤ) (n + 2),
      (phi (padRow c n (j - 2)) (padRow c n (j - 1)) (padRow c n j) +
        phi (padRow c n (j - 1)) (padRow c n j) (padRow c n (j + 1))) / 2) =
    PhiRow c n := by
  let f : ℤ → ℝ := fun k => phi (padRow c n (k - 1)) (padRow c n k) (padRow c n (k + 1))
  have hf_Icc : ∀ a b : ℤ, a ≤ -1 → (n : ℤ) + 1 ≤ b →
      (∑ k ∈ Finset.Icc a b, f k) = PhiRow c n := by
    intro a b ha hb
    unfold PhiRow
    rw [← Finset.sum_subset (Finset.Icc_subset_Icc ha hb)]
    intro k _ hk
    simp only [Finset.mem_Icc] at hk
    by_cases hlt : k < -1
    · dsimp only [f]
      rw [padRow_eq_zero_of_lt c n (by omega : k - 1 < 0),
          padRow_eq_zero_of_lt c n (by omega : k < 0),
          padRow_eq_zero_of_lt c n (by omega : k + 1 < 0), phi_zero]
    · dsimp only [f]
      rw [padRow_eq_zero_of_gt c n (by omega : (n : ℤ) < k - 1),
          padRow_eq_zero_of_gt c n (by omega : (n : ℤ) < k),
          padRow_eq_zero_of_gt c n (by omega : (n : ℤ) < k + 1), phi_zero]
  simp only [add_div, Finset.sum_add_distrib, ← Finset.sum_div]
  have s1 : (∑ j ∈ Finset.Icc (-1 : ℤ) (n + 2),
      phi (padRow c n (j - 2)) (padRow c n (j - 1)) (padRow c n j)) = PhiRow c n := by
    have hrew : (∑ j ∈ Finset.Icc (-1 : ℤ) (n + 2),
        phi (padRow c n (j - 2)) (padRow c n (j - 1)) (padRow c n j)) =
        ∑ j ∈ Finset.Icc (-1 : ℤ) (n + 2), f (j + (-1)) := by
      refine Finset.sum_congr rfl fun j _ => by simp only [f]; congr 1 <;> congr 1 <;> omega
    rw [hrew, sum_shift_Icc]
    exact hf_Icc _ _ (by omega) (by omega)
  have s2 : (∑ j ∈ Finset.Icc (-1 : ℤ) (n + 2),
      phi (padRow c n (j - 1)) (padRow c n j) (padRow c n (j + 1))) = PhiRow c n :=
    hf_Icc _ _ (by omega) (by omega)
  rw [s1, s2]; ring

private lemma one_step_Phi_cond {p : ℝ} (hpL : (29 : ℝ) / 125 ≤ p) (hpR : p ≤ 3 / 10)
    (c_old : ℕ × ℕ → Bool) (n : ℕ) :
    let c_of : (Fin (n + 2) → Bool) → ℕ × ℕ → Bool := fun b_new ij =>
      if h : ij.1 = n + 1 ∧ ij.2 < n + 2 then b_new ⟨ij.2, h.2⟩ else c_old ij
    (1001 / 1000 : ℝ) * PhiRow c_old n ≤
      ∑ b_new : Fin (n + 2) → Bool,
        (∏ k : Fin (n + 2), if b_new k then p else 1 - p) * PhiRow (c_of b_new) (n + 1) := by
  intro c_of
  let c_pad : (Fin (n + 6) → Bool) → ℕ × ℕ → Bool := fun b_pad ij =>
    if h : ij.1 = n + 1 ∧ ij.2 < n + 2 then b_pad ⟨ij.2 + 2, by omega⟩ else c_old ij
  have hpad_eq :
      (∑ b_new : Fin (n + 2) → Bool,
        (∏ k : Fin (n + 2), if b_new k then p else 1 - p) * PhiRow (c_of b_new) (n + 1)) =
      ∑ b_pad : Fin (n + 6) → Bool,
        (∏ k : Fin (n + 6), if b_pad k then p else 1 - p) * PhiRow (c_pad b_pad) (n + 1) := by
    let P : Fin (n + 6) → Prop := fun k => 2 ≤ k.1 ∧ k.1 < n + 4
    let e1 : (Fin (n + 6) → Bool) ≃ ({k // P k} → Bool) × ({k // ¬ P k} → Bool) :=
      Equiv.piEquivPiSubtypeProd P (fun _ => Bool)
    let eSub : {k : Fin (n + 6) // P k} ≃ Fin (n + 2) :=
      { toFun := fun k => ⟨k.1.1 - 2, by have := k.2; dsimp [P] at this; omega⟩
        invFun := fun k => ⟨⟨k.1 + 2, by omega⟩, by dsimp [P]; omega⟩
        left_inv := fun ⟨⟨k, hk⟩, hP⟩ => Subtype.ext (Fin.ext (by dsimp [P] at hP ⊢; omega))
        right_inv := fun ⟨k, hk⟩ => Fin.ext (by dsimp; omega) }
    let e : (Fin (n + 6) → Bool) ≃ (Fin (n + 2) → Bool) × ({k // ¬ P k} → Bool) :=
      e1.trans (Equiv.prodCongr (Equiv.arrowCongr eSub (Equiv.refl Bool)) (Equiv.refl _))
    symm
    rw [Fintype.sum_equiv e _ (fun uv =>
      ((∏ k : Fin (n + 2), if uv.1 k then p else 1 - p) *
        (∏ k : {k // ¬ P k}, if uv.2 k then p else 1 - p)) * PhiRow (c_of uv.1) (n + 1))]
    · rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun b_new _ => ?_
      have hfac :
          (∑ u : {k // ¬ P k} → Bool,
            ((∏ k : Fin (n + 2), if b_new k then p else 1 - p) *
              (∏ k : {k // ¬ P k}, if u k then p else 1 - p)) * PhiRow (c_of b_new) (n + 1)) =
          ((∏ k : Fin (n + 2), if b_new k then p else 1 - p) * PhiRow (c_of b_new) (n + 1)) *
            (∑ u : {k // ¬ P k} → Bool, ∏ k : {k // ¬ P k}, if u k then p else 1 - p) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ => by ring
      rw [hfac, sum_prod_bernoulli (ι := {k // ¬ P k}), mul_one]
    · intro b_pad
      have hprod :
          (∏ k : Fin (n + 6), if b_pad k then p else 1 - p) =
          (∏ k : Fin (n + 2), if (e b_pad).1 k then p else 1 - p) *
            (∏ k : {k // ¬ P k}, if (e b_pad).2 k then p else 1 - p) := by
        rw [← Fintype.prod_subtype_mul_prod_subtype P (fun k : Fin (n + 6) => if b_pad k then p else 1 - p)]
        congr 1
        exact Fintype.prod_equiv eSub _ _ (fun x => by
          have hidx : (eSub.symm (eSub x)).1 = x.1 := congrArg Subtype.val (eSub.symm_apply_apply x)
          change (if b_pad x.1 then p else 1 - p) = if b_pad (eSub.symm (eSub x)).1 then p else 1 - p
          rw [hidx])
      have hPhi : PhiRow (c_pad b_pad) (n + 1) = PhiRow (c_of (e b_pad).1) (n + 1) := by
        refine PhiRow_congr _ _ (n + 1) fun r j hr hj => ?_
        by_cases hr1 : r = n + 1
        · subst hr1
          dsimp only [c_pad, c_of]
          rw [dif_pos ⟨rfl, by omega⟩, dif_pos ⟨rfl, by omega⟩]
          simp [e, e1, eSub]
        · simp [c_pad, c_of, hr1]
      rw [hprod, hPhi]
  rw [hpad_eq]
  have hswap :
      (∑ b_pad : Fin (n + 6) → Bool,
        (∏ k : Fin (n + 6), if b_pad k then p else 1 - p) * PhiRow (c_pad b_pad) (n + 1)) =
      ∑ j ∈ Finset.Icc (-1 : ℤ) (n + 2),
        ∑ b_pad : Fin (n + 6) → Bool,
          (∏ k : Fin (n + 6), if b_pad k then p else 1 - p) *
            phi (padRow (c_pad b_pad) (n + 1) (j - 1))
                (padRow (c_pad b_pad) (n + 1) j)
                (padRow (c_pad b_pad) (n + 1) (j + 1)) := by
    have hIcc : ((n + 1 : ℕ) : ℤ) + 1 = (n : ℤ) + 2 := by push_cast; ring
    simp_rw [PhiRow, hIcc, Finset.mul_sum]
    exact Finset.sum_comm
  rw [hswap]
  have hpoint : ∀ j ∈ Finset.Icc (-1 : ℤ) (n + 2),
      (1001 / 1000 : ℝ) *
          ((phi (padRow c_old n (j - 2)) (padRow c_old n (j - 1)) (padRow c_old n j) +
            phi (padRow c_old n (j - 1)) (padRow c_old n j) (padRow c_old n (j + 1))) / 2) -
        ((-51 : ℝ) * T0 (padRow c_old n (j - 2)) (padRow c_old n (j - 1)) (padRow c_old n j) (padRow c_old n (j + 1)) +
          (583 / 5 : ℝ) * T1 (padRow c_old n (j - 2)) (padRow c_old n (j - 1)) (padRow c_old n j) (padRow c_old n (j + 1))) ≤
      ∑ b_pad : Fin (n + 6) → Bool,
        (∏ k : Fin (n + 6), if b_pad k then p else 1 - p) *
          phi (padRow (c_pad b_pad) (n + 1) (j - 1))
              (padRow (c_pad b_pad) (n + 1) j)
              (padRow (c_pad b_pad) (n + 1) (j + 1)) := by
    intro j hj
    simp only [Finset.mem_Icc] at hj
    let i1 : Fin (n + 6) := ⟨(j - 1 + 2).toNat, by omega⟩
    let i2 : Fin (n + 6) := ⟨(j + 2).toNat, by omega⟩
    let i3 : Fin (n + 6) := ⟨(j + 1 + 2).toNat, by omega⟩
    have h12 : i1 ≠ i2 := by intro h; have := congrArg Fin.val h; dsimp [i1, i2] at this; omega
    have h13 : i1 ≠ i3 := by intro h; have := congrArg Fin.val h; dsimp [i1, i3] at this; omega
    have h23 : i2 ≠ i3 := by intro h; have := congrArg Fin.val h; dsimp [i2, i3] at this; omega
    have hrew : ∀ b_pad : Fin (n + 6) → Bool,
        phi (padRow (c_pad b_pad) (n + 1) (j - 1))
            (padRow (c_pad b_pad) (n + 1) j)
            (padRow (c_pad b_pad) (n + 1) (j + 1)) =
        phi (combR (b_pad i1) (padRow c_old n (j - 2)) (padRow c_old n (j - 1)))
            (combR (b_pad i2) (padRow c_old n (j - 1)) (padRow c_old n j))
            (combR (b_pad i3) (padRow c_old n j) (padRow c_old n (j + 1))) := by
      intro b_pad
      have s1 := padRow_succ c_old n b_pad (j - 1) (by omega) (by omega)
      have s2 := padRow_succ c_old n b_pad j (by omega) (by omega)
      have s3 := padRow_succ c_old n b_pad (j + 1) (by omega) (by omega)
      have hjm2 : j - 1 - 1 = j - 2 := by omega
      have hjp1 : j + 1 - 1 = j := by omega
      rw [hjm2] at s1; rw [hjp1] at s3
      dsimp only at s1 s2 s3
      rw [s1, s2, s3]
    simp_rw [hrew]
    rw [sum_prod_bernoulli_triple p h12 h13 h23 (fun b0 b1 b2 =>
      phi (combR b0 (padRow c_old n (j - 2)) (padRow c_old n (j - 1)))
          (combR b1 (padRow c_old n (j - 1)) (padRow c_old n j))
          (combR b2 (padRow c_old n j) (padRow c_old n (j + 1))))]
    exact local_step_ineq hpL hpR _ _ _ _
      (padRow_nonneg _ _ _) (padRow_nonneg _ _ _) (padRow_nonneg _ _ _) (padRow_nonneg _ _ _)
  have hsum := Finset.sum_le_sum hpoint
  have hlhs_eq :
      (∑ j ∈ Finset.Icc (-1 : ℤ) (n + 2),
        ((1001 / 1000 : ℝ) *
            ((phi (padRow c_old n (j - 2)) (padRow c_old n (j - 1)) (padRow c_old n j) +
              phi (padRow c_old n (j - 1)) (padRow c_old n j) (padRow c_old n (j + 1))) / 2) -
          ((-51 : ℝ) * T0 (padRow c_old n (j - 2)) (padRow c_old n (j - 1)) (padRow c_old n j) (padRow c_old n (j + 1)) +
            (583 / 5 : ℝ) * T1 (padRow c_old n (j - 2)) (padRow c_old n (j - 1)) (padRow c_old n j) (padRow c_old n (j + 1))))) =
      (1001 / 1000 : ℝ) * PhiRow c_old n := by
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ← Finset.mul_sum, sum_phi_avg_eq, sum_T0_zero, sum_T1_zero]
    ring
  rwa [hlhs_eq] at hsum

private noncomputable def E_Phi (p : ℝ) (n : ℕ) : ℝ :=
  ∑ b : Fin (n + 1) × Fin (n + 1) → Bool,
    (∏ i : Fin (n + 1) × Fin (n + 1), if b i then p else 1 - p) *
      PhiRow (fun ij => if h : ij.1 < n + 1 ∧ ij.2 < n + 1
        then b (⟨ij.1, h.1⟩, ⟨ij.2, h.2⟩) else false) n

private lemma one_step_E_Phi {p : ℝ} (hpL : (29 : ℝ) / 125 ≤ p) (hpR : p ≤ 3 / 10) (n : ℕ) :
    (1001 / 1000 : ℝ) * E_Phi p n ≤ E_Phi p (n + 1) := by
  let I := Fin (n + 2) × Fin (n + 2)
  let P : I → Prop := fun ij => ij.1.1 = n + 1
  let e1 : (I → Bool) ≃ ({ij : I // P ij} → Bool) × ({ij : I // ¬ P ij} → Bool) :=
    Equiv.piEquivPiSubtypeProd P (fun _ => Bool)
  let eRow : {ij : I // P ij} ≃ Fin (n + 2) :=
    { toFun := fun x => x.1.2
      invFun := fun j => ⟨(⟨n + 1, by omega⟩, j), rfl⟩
      left_inv := fun ⟨⟨⟨r, hr⟩, j⟩, h⟩ => by simp only [P] at h; subst h; rfl
      right_inv := fun _ => rfl }
  let e : (I → Bool) ≃ ({ij : I // ¬ P ij} → Bool) × (Fin (n + 2) → Bool) :=
    (e1.trans (Equiv.prodCongr (Equiv.arrowCongr eRow (Equiv.refl Bool)) (Equiv.refl _))).trans
      (Equiv.prodComm _ _)
  let ext_old : ({ij : I // ¬ P ij} → Bool) → ℕ × ℕ → Bool := fun b_old ij =>
    if h : ij.1 < n + 1 ∧ ij.2 < n + 2 then
      b_old ⟨(⟨ij.1, by omega⟩, ⟨ij.2, h.2⟩), by simp [P]; omega⟩
    else false
  let ext_both : ({ij : I // ¬ P ij} → Bool) → (Fin (n + 2) → Bool) → ℕ × ℕ → Bool :=
    fun b_old b_new ij =>
      if h : ij.1 = n + 1 ∧ ij.2 < n + 2 then b_new ⟨ij.2, h.2⟩ else ext_old b_old ij
  have hsplit : ∀ f : (ℕ × ℕ → Bool) → ℝ,
      (∑ b : I → Bool, (∏ i : I, if b i then p else 1 - p) *
        f (fun ij => if h : ij.1 < n + 2 ∧ ij.2 < n + 2
          then b (⟨ij.1, h.1⟩, ⟨ij.2, h.2⟩) else false)) =
      ∑ b_old : {ij : I // ¬ P ij} → Bool,
        (∏ i : {ij : I // ¬ P ij}, if b_old i then p else 1 - p) *
          (∑ b_new : Fin (n + 2) → Bool,
            (∏ k : Fin (n + 2), if b_new k then p else 1 - p) * f (ext_both b_old b_new)) := by
    intro f
    rw [Fintype.sum_equiv e _ (fun uv : ({ij : I // ¬ P ij} → Bool) × (Fin (n + 2) → Bool) =>
      ((∏ i : {ij : I // ¬ P ij}, if uv.1 i then p else 1 - p) *
        (∏ k : Fin (n + 2), if uv.2 k then p else 1 - p)) * f (ext_both uv.1 uv.2))]
    · rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun b_old _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b_new _ => by ring
    · intro b
      have hprod :
          (∏ i : I, if b i then p else 1 - p) =
          (∏ i : {ij : I // ¬ P ij}, if (e b).1 i then p else 1 - p) *
            (∏ k : Fin (n + 2), if (e b).2 k then p else 1 - p) := by
        rw [← Fintype.prod_subtype_mul_prod_subtype P (fun i : I => if b i then p else 1 - p), mul_comm]
        congr 1
        exact Fintype.prod_equiv eRow _ _ (fun x => by
          have hx : x.1 = (⟨n + 1, by omega⟩, x.1.2) := Prod.ext (Fin.ext x.2) rfl
          simp [e, e1, eRow, ← hx])
      have hfun :
          (fun ij : ℕ × ℕ => if h : ij.1 < n + 2 ∧ ij.2 < n + 2
            then b (⟨ij.1, h.1⟩, ⟨ij.2, h.2⟩) else false) =
          ext_both (e b).1 (e b).2 := by
        funext ⟨r, j⟩
        by_cases h1 : r = n + 1 ∧ j < n + 2
        · rcases h1 with ⟨rfl, hj⟩
          rw [dif_pos ⟨by omega, hj⟩]
          dsimp only [ext_both]
          rw [dif_pos ⟨rfl, hj⟩]; rfl
        · by_cases h2 : r < n + 1 ∧ j < n + 2
          · rw [dif_pos ⟨by omega, h2.2⟩]
            dsimp only [ext_both, ext_old]
            rw [dif_neg h1, dif_pos h2]; rfl
          · have h2' : ¬ (r < n + 2 ∧ j < n + 2) := by omega
            rw [dif_neg h2']
            dsimp only [ext_both, ext_old]
            rw [dif_neg h1, dif_neg h2]
      rw [hprod, hfun]
  have hold_eq :
      (∑ b_old : {ij : I // ¬ P ij} → Bool,
        (∏ i : {ij : I // ¬ P ij}, if b_old i then p else 1 - p) * PhiRow (ext_old b_old) n) =
      E_Phi p n := by
    have h1 := hsplit (fun c => PhiRow c n)
    have h2 :
        (∑ b_old : {ij : I // ¬ P ij} → Bool,
          (∏ i : {ij : I // ¬ P ij}, if b_old i then p else 1 - p) *
            (∑ b_new : Fin (n + 2) → Bool,
              (∏ k : Fin (n + 2), if b_new k then p else 1 - p) * PhiRow (ext_both b_old b_new) n)) =
        ∑ b_old : {ij : I // ¬ P ij} → Bool,
          (∏ i : {ij : I // ¬ P ij}, if b_old i then p else 1 - p) * PhiRow (ext_old b_old) n := by
      refine Finset.sum_congr rfl fun b_old _ => ?_
      have hconst : ∀ b_new, PhiRow (ext_both b_old b_new) n = PhiRow (ext_old b_old) n := fun b_new =>
        PhiRow_congr _ _ n (fun r j hr _ => by simp [ext_both, show r ≠ n + 1 by omega])
      simp_rw [hconst, ← Finset.sum_mul]
      rw [sum_prod_bernoulli (ι := Fin (n + 2)), one_mul]
    rw [← h2, ← h1]
    exact sum_box_extend_congr (by omega : n + 1 ≤ n + 2) p (fun c => PhiRow c n)
      (fun c₁ c₂ h => PhiRow_congr c₁ c₂ n (fun r j hr hj => h r j (by omega) (by omega)))
  rw [← hold_eq, Finset.mul_sum]
  unfold E_Phi
  rw [hsplit (fun c => PhiRow c (n + 1))]
  refine Finset.sum_le_sum fun b_old _ => ?_
  have hw : 0 ≤ ∏ i : {ij : I // ¬ P ij}, if b_old i then p else 1 - p := by
    refine Finset.prod_nonneg fun i _ => ?_
    split_ifs <;> linarith
  have hstep := one_step_Phi_cond hpL hpR (ext_old b_old) n
  have hmul := mul_le_mul_of_nonneg_left hstep hw
  linarith

private lemma E_Phi_zero (p : ℝ) : E_Phi p 0 = 2000 := by
  unfold E_Phi
  simp_rw [PhiRow_zero, ← Finset.sum_mul, sum_prod_bernoulli, one_mul]

private lemma E_Phi_ge {p : ℝ} (hpL : (29 : ℝ) / 125 ≤ p) (hpR : p ≤ 3 / 10) (n : ℕ) :
    2000 * (1001 / 1000 : ℝ) ^ n ≤ E_Phi p n := by
  induction n with
  | zero => simp [E_Phi_zero]
  | succ n ih =>
    have hstep := one_step_E_Phi hpL hpR n
    have hmul : (1001 / 1000 : ℝ) * (2000 * (1001 / 1000 : ℝ) ^ n) ≤ (1001 / 1000 : ℝ) * E_Phi p n :=
      mul_le_mul_of_nonneg_left ih (by norm_num)
    calc 2000 * (1001 / 1000 : ℝ) ^ (n + 1)
        = (1001 / 1000 : ℝ) * (2000 * (1001 / 1000 : ℝ) ^ n) := by ring
      _ ≤ (1001 / 1000 : ℝ) * E_Phi p n := hmul
      _ ≤ E_Phi p (n + 1) := hstep

private lemma one_sub_inv_sqrt_two_le : 1 - 1 / Real.sqrt 2 ≤ (3 : ℝ) / 10 := by
  have hsq2_pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsq2_lt : Real.sqrt 2 < 10 / 7 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hdiv : (7 : ℝ) / 10 < 1 / Real.sqrt 2 := by
    rw [lt_div_iff₀ hsq2_pos]
    linarith
  linarith

end MO479618H1

theorem OMA.solution : OMA.R_mo_479618_R1.H1 := by
  intro p hpL hpU
  have hpR : p ≤ 3 / 10 := le_trans hpU MO479618H1.one_sub_inv_sqrt_two_le
  refine ⟨2000 / 3156, by norm_num, 1001 / 1000, by norm_num, fun n => ?_⟩
  have hlb := MO479618H1.E_Phi_ge hpL hpR n
  have hub : MO479618H1.E_Phi p n ≤ 3156 *
      ∑ b : Fin (n + 1) × Fin (n + 1) → Bool,
        (∏ i : Fin (n + 1) × Fin (n + 1), if b i then p else 1 - p) *
          ((OMA.S_mo_479618.row (fun ij => if h : ij.1 < n + 1 ∧ ij.2 < n + 1
            then b (⟨ij.1, h.1⟩, ⟨ij.2, h.2⟩) else false) n).sum : ℝ) := by
    unfold MO479618H1.E_Phi
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun b _ => ?_
    have hw : 0 ≤ ∏ i : Fin (n + 1) × Fin (n + 1), if b i then p else 1 - p := by
      refine Finset.prod_nonneg fun i _ => ?_
      split_ifs <;> linarith
    have hphi := MO479618H1.PhiRow_le_sum
      (fun ij => if h : ij.1 < n + 1 ∧ ij.2 < n + 1
        then b (⟨ij.1, h.1⟩, ⟨ij.2, h.2⟩) else false) n
    have hmul := mul_le_mul_of_nonneg_left hphi hw
    linarith
  linarith
