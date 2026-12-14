/-
SPDX-License-Identifier: Apache-2.0
Formal statement by Marcus Buffett (upstream commit 5f33a175b70f50e6e14afb49ec9b80449398351b).
Proof from @marcusbuffett (PR #121439, commit 9fc7309a8b1436bd7e6698cccffe543c1f6843e4).
Source: https://github.com/lefttosolve2/open-math-agents/blob/9fc7309a8b1436bd7e6698cccffe543c1f6843e4/proofs/arxiv-2107.04516.lean
Changes: added source attribution and normalized line endings.
-/

import OMAStatements.S_arxiv_2107_04516

/-!
The Figure 16 cone satisfies three quadratic relations. A binomial change
of coordinates would let us move a generic point in the blue-stage
direction by a diagonal action in the changed coordinates. The resulting
infinitesimal action would preserve the quadrics. A finite rational
linear combination of their polarizations shows that such an action
must preserve the ratio of the first two leaf coordinates. Varying the
blue-stage parameter changes that ratio.
-/

open OMA.S_arxiv_2107_04516

open MvPolynomial
open scoped BigOperators

noncomputable section

namespace StagedTreeCounterexample

abbrev V (n : ℕ) := Fin n → ℝ

def stagedPoint {R : Type*} [CommRing R] (a b c d : R) : Fin 8 → R :=
  ![a*b*c, a*b*(1-c), a*(1-b)*d, a*(1-b)*(1-d),
    (1-a)*c*d, (1-a)*c*(1-d), (1-a)*(1-c)*b, (1-a)*(1-c)*(1-b)]

def stagedCone : Set (V 8) :=
  {x | ∃ a b c d z : ℝ, x = z • stagedPoint a b c d}

def quad (j : Fin 3) : MvPolynomial (Fin 8) ℝ :=
  ![X 1 * (X 4 + X 5) - X 0 * (X 6 + X 7),
    X 3 * X 4 - X 2 * X 5,
    (X 2 + X 3) * X 6 - (X 0 + X 1) * X 7] j

def polar (j : Fin 3) (x y : V 8) : ℝ :=
  ![y 1 * (x 4 + x 5) + x 1 * (y 4 + y 5) - y 0 * (x 6 + x 7) - x 0 * (y 6 + y 7),
    y 3 * x 4 + x 3 * y 4 - y 2 * x 5 - x 2 * y 5,
    (y 2 + y 3) * x 6 + (x 2 + x 3) * y 6 - (y 0 + y 1) * x 7 - (x 0 + x 1) * y 7] j

lemma quad_zero (j : Fin 3) (x : V 8) (h : x ∈ stagedCone) : eval x (quad j) = 0 := by
  obtain ⟨a,b,c,d,z,rfl⟩ := h
  fin_cases j <;> simp [quad, stagedPoint, smul_eq_mul] <;> ring

lemma polar_eq (j : Fin 3) (x y : V 8) :
    eval (x + y) (quad j) - eval (x - y) (quad j) = 2 * polar j x y := by
  fin_cases j <;> simp [quad, polar, Pi.add_apply, Pi.sub_apply] <;> ring

lemma binom_scaling {n : ℕ} {f : MvPolynomial (Fin n) ℝ}
    (hf : f ∈ binomials n) (x y z : V n) (hy : ∀ i, y i ≠ 0)
    (hx : eval x f = 0) (hY : eval y f = 0) (hz : eval z f = 0) :
    eval (fun i => x i / y i * z i) f = 0 := by
  rcases hf with ⟨a,b,c,d,rfl⟩
  simp only [map_sub, eval_monomial, sub_eq_zero] at *
  have hprod (a : Fin n →₀ ℕ) :
      (a.prod fun i k => (x i / y i * z i) ^ k) =
      (a.prod fun i k => x i ^ k) / (a.prod fun i k => y i ^ k) *
        (a.prod fun i k => z i ^ k) := by
    simp only [Finsupp.prod, mul_pow, div_pow, Finset.prod_mul_distrib, Finset.prod_div_distrib]
  rw [hprod, hprod]
  have ha : (a.prod fun i k => y i ^ k) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun i _ => pow_ne_zero _ (hy i))
  have hb : (b.prod fun i k => y i ^ k) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun i _ => pow_ne_zero _ (hy i))
  by_cases hc : c = 0
  · have hd : d = 0 := (mul_eq_zero.mp (by simpa [hc] using hY.symm)).resolve_right hb
    simp [hc, hd]
  field_simp
  apply mul_left_cancel₀ hc
  linear_combination
    c * (a.prod fun i k => z i ^ k) * (b.prod fun i k => y i ^ k) * hx +
    d * (b.prod fun i k => x i ^ k) * (b.prod fun i k => y i ^ k) * hz -
    d * (b.prod fun i k => x i ^ k) * (b.prod fun i k => z i ^ k) * hY

def mulCoords {n : ℕ} (r : V n) : V n →ₗ[ℝ] V n where
  toFun x i := r i * x i
  map_add' x y := by ext i; simp [mul_add]
  map_smul' c x := by ext i; simp [mul_comm c, mul_assoc]

lemma toric_scales {n : ℕ} {S : Set (V n)} {e : V n ≃ₗ[ℝ] V n}
    {B : Set (MvPolynomial (Fin n) ℝ)} (hB : B ⊆ binomials n)
    (h : ∀ f, (∀ x ∈ S, eval (e x) f = 0) ↔ f ∈ Ideal.span B)
    {x y z : V n} (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S)
    (hY : ∀ i, e y i ≠ 0)
    {f : MvPolynomial (Fin n) ℝ} (hf : ∀ v ∈ S, eval v f = 0) :
    eval (e.symm (fun i => e x i / e y i * e z i)) f = 0 := by
  classical
  let g := aeval (R := ℝ) (fun i => ∑ j, C (e.symm (Pi.single j 1) i) * X j) f
  have hg (q : V n) : eval q g = eval (e.symm q) f := by
    dsimp only [g]
    rw [← aeval_eq_eval, comp_aeval_apply, aeval_eq_eval]
    simp only [aeval_eq_eval]
    apply congrArg (fun y : V n => eval y f)
    funext i
    simp only [map_sum, map_mul, eval_C, eval_X]
    have hq : (∑ j, q j • Pi.single j (1 : ℝ)) = q := by
      funext j
      simp [Pi.single_apply]
    have hi := congrArg (fun y => e.symm y i) hq
    simpa [map_sum, Finset.sum_apply, mul_comm] using hi
  have hmem : g ∈ Ideal.span B := (h g).mp (by simpa only [hg, e.symm_apply_apply] using hf)
  rw [← hg]
  change g ∈ RingHom.ker (eval (fun i => e x i / e y i * e z i))
  refine Ideal.span_le.mpr (fun b hb => ?_) hmem
  exact binom_scaling (hB hb) (e x) (e y) (e z) hY
    ((h b).mpr (Ideal.subset_span hb) x hx)
    ((h b).mpr (Ideal.subset_span hb) y hy)
    ((h b).mpr (Ideal.subset_span hb) z hz)

lemma stagedPoint0 (a b c d : ℝ) : stagedPoint a b c d 0 = a*b*c := rfl
lemma stagedPoint1 (a b c d : ℝ) : stagedPoint a b c d 1 = a*b*(1-c) := rfl
lemma stagedPoint2 (a b c d : ℝ) : stagedPoint a b c d 2 = a*(1-b)*d := rfl
lemma stagedPoint3 (a b c d : ℝ) : stagedPoint a b c d 3 = a*(1-b)*(1-d) := rfl
lemma stagedPoint4 (a b c d : ℝ) : stagedPoint a b c d 4 = (1-a)*c*d := rfl
lemma stagedPoint5 (a b c d : ℝ) : stagedPoint a b c d 5 = (1-a)*c*(1-d) := rfl
lemma stagedPoint6 (a b c d : ℝ) : stagedPoint a b c d 6 = (1-a)*(1-c)*b := rfl
lemma stagedPoint7 (a b c d : ℝ) : stagedPoint a b c d 7 = (1-a)*(1-c)*(1-b) := rfl
lemma polar0 (x y : V 8) : polar 0 x y = y 1 * (x 4 + x 5) + x 1 * (y 4 + y 5) - y 0 * (x 6 + x 7) - x 0 * (y 6 + y 7) := rfl
lemma polar1 (x y : V 8) : polar 1 x y = y 3 * x 4 + x 3 * y 4 - y 2 * x 5 - x 2 * y 5 := rfl
lemma polar2 (x y : V 8) : polar 2 x y = (y 2 + y 3) * x 6 + (x 2 + x 3) * y 6 - (y 0 + y 1) * x 7 - (x 0 + x 1) * y 7 := rfl

set_option maxHeartbeats 5000000 in
/-- A rational certificate obtained by evaluating the polarizations on a grid. -/
lemma preserves_ratio (L : V 8 →ₗ[ℝ] V 8)
    (h : ∀ j a b c d, polar j (stagedPoint a b c d) (L (stagedPoint a b c d)) = 0)
    (x : V 8) : x 1 * L x 0 - x 0 * L x 1 = 0 := by
  classical
  have expand (v : V 8) : v = ∑ j, v j • Pi.single j (1 : ℝ) := by
    ext j
    simp [Pi.single_apply]
  have writeL (v : V 8) (i : Fin 8) :
      L v i = ∑ j, v j * L (Pi.single j (1 : ℝ)) i := by
    conv_lhs => rw [expand v]
    simp [map_sum, Pi.smul_apply, smul_eq_mul]
  have h0 := h 0 0 0 0 0
  simp only [polar0] at h0
  simp only [writeL (stagedPoint 0 0 0 0), Fin.sum_univ_eight] at h0
  simp only [stagedPoint0, stagedPoint1, stagedPoint2, stagedPoint3, stagedPoint4, stagedPoint5, stagedPoint6, stagedPoint7] at h0
  have h3 := h 0 0 0 1 0
  simp only [polar0] at h3
  simp only [writeL (stagedPoint 0 0 1 0), Fin.sum_univ_eight] at h3
  simp only [stagedPoint0, stagedPoint1, stagedPoint2, stagedPoint3, stagedPoint4, stagedPoint5, stagedPoint6, stagedPoint7] at h3
  have h5 := h 0 0 0 1 1
  simp only [polar0] at h5
  simp only [writeL (stagedPoint 0 0 1 1), Fin.sum_univ_eight] at h5
  simp only [stagedPoint0, stagedPoint1, stagedPoint2, stagedPoint3, stagedPoint4, stagedPoint5, stagedPoint6, stagedPoint7] at h5
  have h7 := h 0 0 1 0 0
  simp only [polar0] at h7
  simp only [writeL (stagedPoint 0 1 0 0), Fin.sum_univ_eight] at h7
  simp only [stagedPoint0, stagedPoint1, stagedPoint2, stagedPoint3, stagedPoint4, stagedPoint5, stagedPoint6, stagedPoint7] at h7
  have h19 := h 2 1 0 0 0
  simp only [polar2] at h19
  simp only [writeL (stagedPoint 1 0 0 0), Fin.sum_univ_eight] at h19
  simp only [stagedPoint0, stagedPoint1, stagedPoint2, stagedPoint3, stagedPoint4, stagedPoint5, stagedPoint6, stagedPoint7] at h19
  have h33 := h 2 1 1 1 0
  simp only [polar2] at h33
  simp only [writeL (stagedPoint 1 1 1 0), Fin.sum_univ_eight] at h33
  simp only [stagedPoint0, stagedPoint1, stagedPoint2, stagedPoint3, stagedPoint4, stagedPoint5, stagedPoint6, stagedPoint7] at h33
  have h36 := h 2 0 0 0 0
  simp only [polar2] at h36
  simp only [writeL (stagedPoint 0 0 0 0), Fin.sum_univ_eight] at h36
  simp only [stagedPoint0, stagedPoint1, stagedPoint2, stagedPoint3, stagedPoint4, stagedPoint5, stagedPoint6, stagedPoint7] at h36
  have h39 := h 2 0 1 0 0
  simp only [polar2] at h39
  simp only [writeL (stagedPoint 0 1 0 0), Fin.sum_univ_eight] at h39
  simp only [stagedPoint0, stagedPoint1, stagedPoint2, stagedPoint3, stagedPoint4, stagedPoint5, stagedPoint6, stagedPoint7] at h39
  have h45 := h 0 1 1 1 0
  simp only [polar0] at h45
  simp only [writeL (stagedPoint 1 1 1 0), Fin.sum_univ_eight] at h45
  simp only [stagedPoint0, stagedPoint1, stagedPoint2, stagedPoint3, stagedPoint4, stagedPoint5, stagedPoint6, stagedPoint7] at h45
  have h64 := h 0 2 0 0 0
  simp only [polar0] at h64
  simp only [writeL (stagedPoint 2 0 0 0), Fin.sum_univ_eight] at h64
  simp only [stagedPoint0, stagedPoint1, stagedPoint2, stagedPoint3, stagedPoint4, stagedPoint5, stagedPoint6, stagedPoint7] at h64
  have h65 := h 0 2 0 0 1
  simp only [polar0] at h65
  simp only [writeL (stagedPoint 2 0 0 1), Fin.sum_univ_eight] at h65
  simp only [stagedPoint0, stagedPoint1, stagedPoint2, stagedPoint3, stagedPoint4, stagedPoint5, stagedPoint6, stagedPoint7] at h65
  have h66 := h 0 2 0 1 0
  simp only [polar0] at h66
  simp only [writeL (stagedPoint 2 0 1 0), Fin.sum_univ_eight] at h66
  simp only [stagedPoint0, stagedPoint1, stagedPoint2, stagedPoint3, stagedPoint4, stagedPoint5, stagedPoint6, stagedPoint7] at h66
  have h67 := h 0 2 0 1 1
  simp only [polar0] at h67
  simp only [writeL (stagedPoint 2 0 1 1), Fin.sum_univ_eight] at h67
  simp only [stagedPoint0, stagedPoint1, stagedPoint2, stagedPoint3, stagedPoint4, stagedPoint5, stagedPoint6, stagedPoint7] at h67
  have h68 := h 1 2 1 1 0
  simp only [polar1] at h68
  simp only [writeL (stagedPoint 2 1 1 0), Fin.sum_univ_eight] at h68
  simp only [stagedPoint0, stagedPoint1, stagedPoint2, stagedPoint3, stagedPoint4, stagedPoint5, stagedPoint6, stagedPoint7] at h68
  have h69 := h 1 2 1 1 1
  simp only [polar1] at h69
  simp only [writeL (stagedPoint 2 1 1 1), Fin.sum_univ_eight] at h69
  simp only [stagedPoint0, stagedPoint1, stagedPoint2, stagedPoint3, stagedPoint4, stagedPoint5, stagedPoint6, stagedPoint7] at h69
  have h70 := h 1 0 0 2 0
  simp only [polar1] at h70
  simp only [writeL (stagedPoint 0 0 2 0), Fin.sum_univ_eight] at h70
  simp only [stagedPoint0, stagedPoint1, stagedPoint2, stagedPoint3, stagedPoint4, stagedPoint5, stagedPoint6, stagedPoint7] at h70
  have h71 := h 1 0 0 2 1
  simp only [polar1] at h71
  simp only [writeL (stagedPoint 0 0 2 1), Fin.sum_univ_eight] at h71
  simp only [stagedPoint0, stagedPoint1, stagedPoint2, stagedPoint3, stagedPoint4, stagedPoint5, stagedPoint6, stagedPoint7] at h71
  have h74 := h 1 2 0 0 0
  simp only [polar1] at h74
  simp only [writeL (stagedPoint 2 0 0 0), Fin.sum_univ_eight] at h74
  simp only [stagedPoint0, stagedPoint1, stagedPoint2, stagedPoint3, stagedPoint4, stagedPoint5, stagedPoint6, stagedPoint7] at h74
  have h75 := h 1 2 0 0 1
  simp only [polar1] at h75
  simp only [writeL (stagedPoint 2 0 0 1), Fin.sum_univ_eight] at h75
  simp only [stagedPoint0, stagedPoint1, stagedPoint2, stagedPoint3, stagedPoint4, stagedPoint5, stagedPoint6, stagedPoint7] at h75
  have h76 := h 2 2 0 1 0
  simp only [polar2] at h76
  simp only [writeL (stagedPoint 2 0 1 0), Fin.sum_univ_eight] at h76
  simp only [stagedPoint0, stagedPoint1, stagedPoint2, stagedPoint3, stagedPoint4, stagedPoint5, stagedPoint6, stagedPoint7] at h76
  have h78 := h 2 2 1 1 0
  simp only [polar2] at h78
  simp only [writeL (stagedPoint 2 1 1 0), Fin.sum_univ_eight] at h78
  simp only [stagedPoint0, stagedPoint1, stagedPoint2, stagedPoint3, stagedPoint4, stagedPoint5, stagedPoint6, stagedPoint7] at h78
  have h86 := h 2 0 0 2 0
  simp only [polar2] at h86
  simp only [writeL (stagedPoint 0 0 2 0), Fin.sum_univ_eight] at h86
  simp only [stagedPoint0, stagedPoint1, stagedPoint2, stagedPoint3, stagedPoint4, stagedPoint5, stagedPoint6, stagedPoint7] at h86
  have h87 := h 2 0 0 2 1
  simp only [polar2] at h87
  simp only [writeL (stagedPoint 0 0 2 1), Fin.sum_univ_eight] at h87
  simp only [stagedPoint0, stagedPoint1, stagedPoint2, stagedPoint3, stagedPoint4, stagedPoint5, stagedPoint6, stagedPoint7] at h87
  have h88 := h 2 0 1 2 0
  simp only [polar2] at h88
  simp only [writeL (stagedPoint 0 1 2 0), Fin.sum_univ_eight] at h88
  simp only [stagedPoint0, stagedPoint1, stagedPoint2, stagedPoint3, stagedPoint4, stagedPoint5, stagedPoint6, stagedPoint7] at h88
  have h94 := h 0 0 1 2 0
  simp only [polar0] at h94
  simp only [writeL (stagedPoint 0 1 2 0), Fin.sum_univ_eight] at h94
  simp only [stagedPoint0, stagedPoint1, stagedPoint2, stagedPoint3, stagedPoint4, stagedPoint5, stagedPoint6, stagedPoint7] at h94
  have h102 := h 2 1 2 1 0
  simp only [polar2] at h102
  simp only [writeL (stagedPoint 1 2 1 0), Fin.sum_univ_eight] at h102
  simp only [stagedPoint0, stagedPoint1, stagedPoint2, stagedPoint3, stagedPoint4, stagedPoint5, stagedPoint6, stagedPoint7] at h102
  have h112 := h 1 2 1 2 0
  simp only [polar1] at h112
  simp only [writeL (stagedPoint 2 1 2 0), Fin.sum_univ_eight] at h112
  simp only [stagedPoint0, stagedPoint1, stagedPoint2, stagedPoint3, stagedPoint4, stagedPoint5, stagedPoint6, stagedPoint7] at h112
  have h113 := h 1 2 1 2 1
  simp only [polar1] at h113
  simp only [writeL (stagedPoint 2 1 2 1), Fin.sum_univ_eight] at h113
  simp only [stagedPoint0, stagedPoint1, stagedPoint2, stagedPoint3, stagedPoint4, stagedPoint5, stagedPoint6, stagedPoint7] at h113
  have h114 := h 1 2 2 0 0
  simp only [polar1] at h114
  simp only [writeL (stagedPoint 2 2 0 0), Fin.sum_univ_eight] at h114
  simp only [stagedPoint0, stagedPoint1, stagedPoint2, stagedPoint3, stagedPoint4, stagedPoint5, stagedPoint6, stagedPoint7] at h114
  have h115 := h 1 2 2 0 1
  simp only [polar1] at h115
  simp only [writeL (stagedPoint 2 2 0 1), Fin.sum_univ_eight] at h115
  simp only [stagedPoint0, stagedPoint1, stagedPoint2, stagedPoint3, stagedPoint4, stagedPoint5, stagedPoint6, stagedPoint7] at h115
  have h131 := h 0 2 1 0 0
  simp only [polar0] at h131
  simp only [writeL (stagedPoint 2 1 0 0), Fin.sum_univ_eight] at h131
  simp only [stagedPoint0, stagedPoint1, stagedPoint2, stagedPoint3, stagedPoint4, stagedPoint5, stagedPoint6, stagedPoint7] at h131
  have h134 := h 0 2 1 1 0
  simp only [polar0] at h134
  simp only [writeL (stagedPoint 2 1 1 0), Fin.sum_univ_eight] at h134
  simp only [stagedPoint0, stagedPoint1, stagedPoint2, stagedPoint3, stagedPoint4, stagedPoint5, stagedPoint6, stagedPoint7] at h134
  have h191 := h 2 2 2 0 0
  simp only [polar2] at h191
  simp only [writeL (stagedPoint 2 2 0 0), Fin.sum_univ_eight] at h191
  simp only [stagedPoint0, stagedPoint1, stagedPoint2, stagedPoint3, stagedPoint4, stagedPoint5, stagedPoint6, stagedPoint7] at h191
  have h198 := h 2 2 2 2 0
  simp only [polar2] at h198
  simp only [writeL (stagedPoint 2 2 2 0), Fin.sum_univ_eight] at h198
  simp only [stagedPoint0, stagedPoint1, stagedPoint2, stagedPoint3, stagedPoint4, stagedPoint5, stagedPoint6, stagedPoint7] at h198
  have z01 : L (Pi.single 1 (1 : ℝ)) 0 = 0 := by
    linear_combination (-1/2) * h7 + (-1/4) * h74 + (1/4) * h75 + (1/4) * h114 + (-1/4) * h115 + (1/2) * h131
  have z02 : L (Pi.single 2 (1 : ℝ)) 0 = 0 := by
    linear_combination (-1/2) * h0 + (1/2) * h65
  have z03 : L (Pi.single 3 (1 : ℝ)) 0 = 0 := by
    linear_combination (-1/2) * h0 + (1/2) * h64
  have z04 : L (Pi.single 4 (1 : ℝ)) 0 = 0 := by
    linear_combination (-1) * h5 + (-1/2) * h36 + (1/2) * h87
  have z05 : L (Pi.single 5 (1 : ℝ)) 0 = 0 := by
    linear_combination (-1) * h3 + (-1/2) * h36 + (1/2) * h86
  have z06 : L (Pi.single 6 (1 : ℝ)) 0 = 0 := by
    linear_combination (-1) * h7
  have z07 : L (Pi.single 7 (1 : ℝ)) 0 = 0 := by
    linear_combination (-1) * h0
  have z10 : L (Pi.single 0 (1 : ℝ)) 1 = 0 := by
    linear_combination (1/2) * h3 + (2) * h19 + (-2) * h33 + (2) * h45 + (-1/2) * h76 + (1/2) * h78 + (-1/2) * h134
  have z12 : L (Pi.single 2 (1 : ℝ)) 1 = 0 := by
    linear_combination (1/2) * h5 + (-1/2) * h67
  have z13 : L (Pi.single 3 (1 : ℝ)) 1 = 0 := by
    linear_combination (1/2) * h3 + (-1/2) * h66
  have z14 : L (Pi.single 4 (1 : ℝ)) 1 = 0 := by
    linear_combination (1) * h5
  have z15 : L (Pi.single 5 (1 : ℝ)) 1 = 0 := by
    linear_combination (1) * h3
  have z16 : L (Pi.single 6 (1 : ℝ)) 1 = 0 := by
    linear_combination (1) * h3 + (1/2) * h7 + (-1/2) * h36 + (1/2) * h86 + (-1/2) * h94
  have z17 : L (Pi.single 7 (1 : ℝ)) 1 = 0 := by
    linear_combination (1) * h0 + (-1) * h36
  have diag : L (Pi.single 0 (1 : ℝ)) 0 = L (Pi.single 1 (1 : ℝ)) 1 := by
    linear_combination (-1) * h3 + (-1/4) * h7 + (-3) * h19 + (4) * h33 + (-1/8) * h36 + (1/4) * h39 + (-2) * h45 + (1) * h68 + (-1) * h69 + (1/4) * h70 + (-1/4) * h71 + (-1/4) * h74 + (1/4) * h75 + (3/4) * h76 + (-1) * h78 + (-1/8) * h86 + (-1/4) * h88 + (1/4) * h94 + (-1) * h102 + (-1/2) * h112 + (1/2) * h113 + (1/4) * h114 + (-1/4) * h115 + (1/2) * h131 + (1/2) * h134 + (1/8) * h191 + (1/8) * h198
  simp only [writeL x, Fin.sum_univ_eight, mul_zero, add_zero, zero_add, z01, z02, z03, z04, z05, z06, z07, z10, z12, z13, z14, z15, z16, z17, diag]
  ring

lemma polynomial_nonzero_point {n : ℕ} (f : MvPolynomial (Fin n) ℝ)
    (hf : f ≠ 0) : ∃ x, eval x f ≠ 0 := by
  classical
  by_contra! h
  apply hf
  let S := (Finset.range (f.totalDegree + 1)).image (fun k : ℕ => (k : ℝ))
  apply eq_zero_of_eval_zero_at_prod_finset f (fun _ => S)
  · intro i
    dsimp [S]
    rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
    exact Nat.lt_succ_of_le (degreeOf_le_totalDegree f i)
  · exact fun x _ => h x

lemma point_axes (i : Fin 8) : ∃ a b c d : ℝ, stagedPoint a b c d = Pi.single i 1 := by
  fin_cases i
  · refine ⟨1,1,1,0,?_⟩
    ext j; fin_cases j <;> norm_num [stagedPoint, Pi.single_apply]
  · refine ⟨1,1,0,0,?_⟩
    ext j; fin_cases j <;> norm_num [stagedPoint, Pi.single_apply]
  · refine ⟨1,0,0,1,?_⟩
    ext j; fin_cases j <;> norm_num [stagedPoint, Pi.single_apply]
  · refine ⟨1,0,0,0,?_⟩
    ext j; fin_cases j <;> norm_num [stagedPoint, Pi.single_apply]
  · refine ⟨0,0,1,1,?_⟩
    ext j; fin_cases j <;> norm_num [stagedPoint, Pi.single_apply]
  · refine ⟨0,0,1,0,?_⟩
    ext j; fin_cases j <;> norm_num [stagedPoint, Pi.single_apply]
  · refine ⟨0,1,0,0,?_⟩
    ext j; fin_cases j <;> norm_num [stagedPoint, Pi.single_apply]
  · refine ⟨0,0,0,0,?_⟩
    ext j; fin_cases j <;> norm_num [stagedPoint, Pi.single_apply]

lemma point_generic (e : V 8 ≃ₗ[ℝ] V 8) :
    ∃ a b c d : ℝ, a * b ≠ 0 ∧ ∀ i, e (stagedPoint a b c d) i ≠ 0 := by
  classical
  let f (i : Fin 8) : MvPolynomial (Fin 4) ℝ :=
    ∑ j, C (e (Pi.single j 1) i) * stagedPoint (X 0) (X 1) (X 2) (X 3) j
  have hx (v : V 8) : (∑ j, v j • Pi.single j (1 : ℝ)) = v := by
    funext j
    simp [Pi.single_apply]
  have writeE (v : V 8) (i : Fin 8) :
      e v i = ∑ j, v j * e (Pi.single j 1) i := by
    have hi := congrArg (fun y => e y i) (hx v)
    simpa [map_sum, Finset.sum_apply] using hi.symm
  have eval_f (x : Fin 4 → ℝ) (i : Fin 8) :
      eval x (f i) = e (stagedPoint (x 0) (x 1) (x 2) (x 3)) i := by
    rw [writeE]
    simp only [f, map_sum, map_mul, eval_C]
    apply Finset.sum_congr rfl
    intro j _
    fin_cases j <;> simp [stagedPoint, mul_comm]
  have fn (i : Fin 8) : f i ≠ 0 := by
    intro hz
    have hv (v : V 8) : e v i = 0 := by
      rw [writeE]
      apply Finset.sum_eq_zero
      intro j _
      obtain ⟨a,b,c,d,hj⟩ := point_axes j
      have hs := eval_f ![a,b,c,d] i
      rw [hz, map_zero] at hs
      have hs' : e (stagedPoint a b c d) i = 0 := hs.symm
      simpa [hj] using congrArg (fun x : ℝ => v j * x) hs'
    obtain ⟨w, hw⟩ := e.surjective (Pi.single i 1)
    have := hv w
    rw [hw, Pi.single_eq_same] at this
    norm_num at this
  let g := (X (0 : Fin 4) : MvPolynomial (Fin 4) ℝ) * X 1 * ∏ i, f i
  obtain ⟨x,hg⟩ := polynomial_nonzero_point g
    (mul_ne_zero (mul_ne_zero (X_ne_zero _) (X_ne_zero _))
      (Finset.prod_ne_zero_iff.mpr fun i _ => fn i))
  have hh : (x 0 * x 1) * (∏ i, e (stagedPoint (x 0) (x 1) (x 2) (x 3)) i) ≠ 0 := by
    simpa [g, map_prod, eval_f] using hg
  exact ⟨x 0,x 1,x 2,x 3,(mul_ne_zero_iff.mp hh).1,
    fun i => Finset.prod_ne_zero_iff.mp (mul_ne_zero_iff.mp hh).2 i (Finset.mem_univ _)⟩


lemma stagedCone_not_toric : ¬ hasToricStructure stagedCone := by
  rintro ⟨e, B, hB, hspan⟩
  obtain ⟨a, b, c, d, hab, hgen⟩ := point_generic e
  let q := stagedPoint a b c d
  let v := stagedPoint a b (c + 1) d - q
  have hv (t : ℝ) : q + t • v = stagedPoint a b (c + t) d := by
    funext i
    fin_cases i <;> simp [q, v, stagedPoint, Pi.add_apply] <;> ring
  let r : V 8 := fun i => e v i / e q i
  let L := e.symm.toLinearMap.comp ((mulCoords r).comp e.toLinearMap)
  have hL (x : V 8) (i : Fin 8) : e (L x) i = r i * e x i := by
    change e (e.symm (fun j => r j * e x j)) i = _
    rw [e.apply_symm_apply]
  have hq : L q = v := by
    apply e.injective
    funext i
    rw [hL]
    exact div_mul_cancel₀ _ (hgen i)
  have mem (a b c d : ℝ) : stagedPoint a b c d ∈ stagedCone := ⟨a,b,c,d,1,(one_smul ℝ _).symm⟩
  have scale (t : ℝ) (x : V 8) :
      e.symm (fun i => e (q + t • v) i / e q i * e x i) = x + t • L x := by
    apply e.injective
    rw [e.apply_symm_apply]
    funext i
    simp only [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hL, r]
    have hqne : e q i ≠ 0 := hgen i
    field_simp [hqne]
  have hpolar (j : Fin 3) (a b c d : ℝ) :
      polar j (stagedPoint a b c d) (L (stagedPoint a b c d)) = 0 := by
    let x := stagedPoint a b c d
    have hx : x ∈ stagedCone := mem a b c d
    have hzero (t : ℝ) : eval (x + t • L x) (quad j) = 0 := by
      rw [← scale t]
      apply toric_scales hB hspan _ (mem _ _ _ _) hx hgen (quad_zero j)
      rw [hv]
      exact mem _ _ _ _
    have hp := polar_eq j x (L x)
    have hp1 : eval (x + L x) (quad j) = 0 := by simpa using hzero 1
    rw [hp1] at hp
    have hm : x - L x = x + (-1 : ℝ) • L x := by simp [sub_eq_add_neg]
    rw [hm, hzero (-1)] at hp
    linarith
  have h := preserves_ratio L hpolar q
  rw [hq] at h
  have hsq : (a * b)^2 = 0 := by
    dsimp [q, v] at h
    simp only [stagedPoint0, stagedPoint1] at h
    linear_combination h
  exact pow_ne_zero _ hab hsq

/-- Stage colours in Figure 16, from the root and then green, blue and rose. -/
abbrev binaryArity : ℕ → ℕ := fun _ => 1

def fork (s : ℕ) (l r : StagedTree binaryArity) : StagedTree binaryArity :=
  .node s ![l, r]

def figure16 : StagedTree binaryArity :=
  let green := fork 1 .leaf .leaf
  let blue := fork 2 .leaf .leaf
  let rose := fork 3 .leaf .leaf
  fork 0 (fork 1 blue rose) (fork 2 rose green)

lemma figure16_point (θ : Parameters binaryArity) :
    (fun i : Fin 8 => ((figure16.paths.get i).map (label θ)).prod) =
      stagedPoint (θ 0 0) (θ 1 0) (θ 2 0) (θ 3 0) := by
  let paths : List (List (Edge binaryArity)) :=
    [[⟨0, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩], [⟨0, 0⟩, ⟨1, 0⟩, ⟨2, 1⟩],
      [⟨0, 0⟩, ⟨1, 1⟩, ⟨3, 0⟩], [⟨0, 0⟩, ⟨1, 1⟩, ⟨3, 1⟩],
      [⟨0, 1⟩, ⟨2, 0⟩, ⟨3, 0⟩], [⟨0, 1⟩, ⟨2, 0⟩, ⟨3, 1⟩],
      [⟨0, 1⟩, ⟨2, 1⟩, ⟨1, 0⟩], [⟨0, 1⟩, ⟨2, 1⟩, ⟨1, 1⟩]]
  change (fun i : Fin 8 => ((paths.get i).map (label θ)).prod) = _
  have first (s : ℕ) : label θ ⟨s, 0⟩ = θ s 0 := rfl
  have second (s : ℕ) : label θ ⟨s, 1⟩ = 1 - θ s 0 := by
    change 1 - (∑ i : Fin 1, θ s i) = _
    rw [Fin.sum_univ_one]
  funext i
  fin_cases i <;> simp [paths, first, second, stagedPoint, mul_assoc]

lemma figure16_cone : figure16.cone = stagedCone := by
  ext x
  change (∃ (θ : Parameters binaryArity) (z : ℝ),
    x = z • (fun i : Fin 8 => ((figure16.paths.get i).map (label θ)).prod)) ↔ _
  simp only [figure16_point]
  constructor
  · rintro ⟨θ, z, rfl⟩
    exact ⟨θ 0 0, θ 1 0, θ 2 0, θ 3 0, z, rfl⟩
  · rintro ⟨a, b, c, d, z, rfl⟩
    exact ⟨fun s _ => if s = 0 then a else if s = 1 then b else if s = 2 then c else d, z, rfl⟩

end StagedTreeCounterexample

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2107_04516.main) := by
  intro h
  have ht := h _ StagedTreeCounterexample.figure16
  rw [StagedTreeCounterexample.figure16_cone] at ht
  exact StagedTreeCounterexample.stagedCone_not_toric ht
