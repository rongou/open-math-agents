import OMAStatements.S_mo_489248
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_489248


noncomputable def rhoMat (X : Matrix (Fin 7) (Fin 7) ℝ) : Matrix (Fin 8) (Fin 8) ℝ :=
  !![0, (-X 1 2 - X 3 4 + X 5 6) / 2, (X 0 2 - X 3 5 - X 4 6) / 2, (-X 0 1 - X 3 6 + X 4 5) / 2, (X 0 4 + X 1 5 + X 2 6) / 2, (-X 0 3 + X 1 6 - X 2 5) / 2, (-X 0 6 - X 1 3 + X 2 4) / 2, (X 0 5 - X 1 4 - X 2 3) / 2;
    (X 1 2 + X 3 4 - X 5 6) / 2, 0, (X 0 1 - X 3 6 + X 4 5) / 2, (X 0 2 + X 3 5 + X 4 6) / 2, (X 0 3 + X 1 6 - X 2 5) / 2, (X 0 4 - X 1 5 - X 2 6) / 2, (X 0 5 + X 1 4 + X 2 3) / 2, (X 0 6 - X 1 3 + X 2 4) / 2;
    (-X 0 2 + X 3 5 + X 4 6) / 2, (-X 0 1 + X 3 6 - X 4 5) / 2, 0, (X 1 2 - X 3 4 + X 5 6) / 2, (-X 0 6 + X 1 3 + X 2 4) / 2, (X 0 5 + X 1 4 - X 2 3) / 2, (-X 0 4 + X 1 5 - X 2 6) / 2, (X 0 3 + X 1 6 + X 2 5) / 2;
    (X 0 1 + X 3 6 - X 4 5) / 2, (-X 0 2 - X 3 5 - X 4 6) / 2, (-X 1 2 + X 3 4 - X 5 6) / 2, 0, (X 0 5 - X 1 4 + X 2 3) / 2, (X 0 6 + X 1 3 + X 2 4) / 2, (-X 0 3 + X 1 6 + X 2 5) / 2, (-X 0 4 - X 1 5 + X 2 6) / 2;
    (-X 0 4 - X 1 5 - X 2 6) / 2, (-X 0 3 - X 1 6 + X 2 5) / 2, (X 0 6 - X 1 3 - X 2 4) / 2, (-X 0 5 + X 1 4 - X 2 3) / 2, 0, (-X 1 2 + X 3 4 + X 5 6) / 2, (X 0 2 + X 3 5 - X 4 6) / 2, (-X 0 1 + X 3 6 + X 4 5) / 2;
    (X 0 3 - X 1 6 + X 2 5) / 2, (-X 0 4 + X 1 5 + X 2 6) / 2, (-X 0 5 - X 1 4 + X 2 3) / 2, (-X 0 6 - X 1 3 - X 2 4) / 2, (X 1 2 - X 3 4 - X 5 6) / 2, 0, (X 0 1 + X 3 6 + X 4 5) / 2, (X 0 2 - X 3 5 + X 4 6) / 2;
    (X 0 6 + X 1 3 - X 2 4) / 2, (-X 0 5 - X 1 4 - X 2 3) / 2, (X 0 4 - X 1 5 + X 2 6) / 2, (X 0 3 - X 1 6 - X 2 5) / 2, (-X 0 2 - X 3 5 + X 4 6) / 2, (-X 0 1 - X 3 6 - X 4 5) / 2, 0, (X 1 2 + X 3 4 + X 5 6) / 2;
    (-X 0 5 + X 1 4 + X 2 3) / 2, (-X 0 6 + X 1 3 - X 2 4) / 2, (-X 0 3 - X 1 6 - X 2 5) / 2, (X 0 4 + X 1 5 - X 2 6) / 2, (X 0 1 - X 3 6 - X 4 5) / 2, (-X 0 2 + X 3 5 - X 4 6) / 2, (-X 1 2 - X 3 4 - X 5 6) / 2, 0]
noncomputable def sk7 (A : Matrix (Fin 7) (Fin 7) ℝ) : Matrix (Fin 7) (Fin 7) ℝ :=
  !![0, A 0 1, A 0 2, A 0 3, A 0 4, A 0 5, A 0 6;
    -A 0 1, 0, A 1 2, A 1 3, A 1 4, A 1 5, A 1 6;
    -A 0 2, -A 1 2, 0, A 2 3, A 2 4, A 2 5, A 2 6;
    -A 0 3, -A 1 3, -A 2 3, 0, A 3 4, A 3 5, A 3 6;
    -A 0 4, -A 1 4, -A 2 4, -A 3 4, 0, A 4 5, A 4 6;
    -A 0 5, -A 1 5, -A 2 5, -A 3 5, -A 4 5, 0, A 5 6;
    -A 0 6, -A 1 6, -A 2 6, -A 3 6, -A 4 6, -A 5 6, 0]

lemma sk7_eq (A : Matrix (Fin 7) (Fin 7) ℝ) (h : Matrix.transpose A = -A) : A = sk7 A := by
  have h0 : ∀ i j, A j i = -A i j := fun i j => by
    have := congrFun (congrFun h i) j
    simpa [Matrix.transpose_apply] using this
  ext i j
  have h1 := h0 i j
  fin_cases i <;> fin_cases j <;> simp [sk7] at h1 ⊢ <;> linarith

lemma rhoMat_skew (X : Matrix (Fin 7) (Fin 7) ℝ) : Matrix.transpose (rhoMat X) = -rhoMat X := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rhoMat] <;> ring


set_option maxHeartbeats 4000000 in
lemma rhoMat_bracket (A B : Matrix (Fin 7) (Fin 7) ℝ) (hA : Matrix.transpose A = -A)
    (hB : Matrix.transpose B = -B) :
    rhoMat (A * B - B * A) = rhoMat A * rhoMat B - rhoMat B * rhoMat A := by
  rw [sk7_eq A hA, sk7_eq B hB]
  ext i j
  fin_cases i <;> fin_cases j <;>
  simp only [Fin.reduceFinMk, Fin.isValue, rhoMat, sk7, Matrix.mul_apply, Fin.sum_univ_eight, Fin.sum_univ_seven, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, Matrix.cons_val] <;> ring

lemma rhoMat_add (A B : Matrix (Fin 7) (Fin 7) ℝ) : rhoMat (A + B) = rhoMat A + rhoMat B := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp only [Fin.reduceFinMk, Fin.isValue, rhoMat, sk7, Matrix.mul_apply, Fin.sum_univ_eight, Fin.sum_univ_seven, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, Matrix.cons_val] <;> ring

lemma rhoMat_smul (c : ℝ) (A : Matrix (Fin 7) (Fin 7) ℝ) : rhoMat (c • A) = c • rhoMat A := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp only [Fin.reduceFinMk, Fin.isValue, rhoMat, sk7, Matrix.mul_apply, Fin.sum_univ_eight, Fin.sum_univ_seven, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, Matrix.cons_val] <;> ring
lemma octToVec_0 (x : Oct) : octToVec x 0 = x.c0 := rfl
lemma octToVec_1 (x : Oct) : octToVec x 1 = x.c1 := rfl
lemma octToVec_2 (x : Oct) : octToVec x 2 = x.c2 := rfl
lemma octToVec_3 (x : Oct) : octToVec x 3 = x.c3 := rfl
lemma octToVec_4 (x : Oct) : octToVec x 4 = x.c4 := rfl
lemma octToVec_5 (x : Oct) : octToVec x 5 = x.c5 := rfl
lemma octToVec_6 (x : Oct) : octToVec x 6 = x.c6 := rfl
lemma octToVec_7 (x : Oct) : octToVec x 7 = x.c7 := rfl
lemma imOctToVec_0 (t : ImOct) : imOctToVec t 0 = t.v1 := rfl
lemma imOctToVec_1 (t : ImOct) : imOctToVec t 1 = t.v2 := rfl
lemma imOctToVec_2 (t : ImOct) : imOctToVec t 2 = t.v3 := rfl
lemma imOctToVec_3 (t : ImOct) : imOctToVec t 3 = t.v4 := rfl
lemma imOctToVec_4 (t : ImOct) : imOctToVec t 4 = t.v5 := rfl
lemma imOctToVec_5 (t : ImOct) : imOctToVec t 5 = t.v6 := rfl
lemma imOctToVec_6 (t : ImOct) : imOctToVec t 6 = t.v7 := rfl

set_option maxHeartbeats 4000000 in
lemma deriv_id (X : Matrix (Fin 7) (Fin 7) ℝ) (hX : Matrix.transpose X = -X) (x y : Oct) :
    matActImOct X (octIm (octMul (octConj x) y)) =
      imOctAdd (octIm (octMul (octConj (matActOct (rhoMat X) x)) y))
        (octIm (octMul (octConj x) (matActOct (rhoMat X) y))) := by
  rw [sk7_eq X hX]
  obtain ⟨x0, x1, x2, x3, x4, x5, x6, x7⟩ := x
  obtain ⟨y0, y1, y2, y3, y4, y5, y6, y7⟩ := y
  simp only [matActImOct, matActOct, vecToImOct, vecToOct, octToVec_0, octToVec_1, octToVec_2, octToVec_3, octToVec_4, octToVec_5, octToVec_6, octToVec_7, imOctToVec_0, imOctToVec_1, imOctToVec_2, imOctToVec_3, imOctToVec_4, imOctToVec_5, imOctToVec_6, Matrix.mulVec, dotProduct,
    octIm, octMul, octConj, imOctAdd, Fin.reduceFinMk, Fin.isValue, rhoMat, sk7, Matrix.mul_apply, Fin.sum_univ_eight, Fin.sum_univ_seven, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, Matrix.cons_val, ImOct.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring

lemma rhoMat_inj (X : Matrix (Fin 7) (Fin 7) ℝ) (hX : Matrix.transpose X = -X)
    (h : rhoMat X = 0) : X = 0 := by
  have h01 := congrFun (congrFun h 0) 1
  have h02 := congrFun (congrFun h 0) 2
  have h03 := congrFun (congrFun h 0) 3
  have h04 := congrFun (congrFun h 0) 4
  have h05 := congrFun (congrFun h 0) 5
  have h06 := congrFun (congrFun h 0) 6
  have h07 := congrFun (congrFun h 0) 7
  have h12 := congrFun (congrFun h 1) 2
  have h13 := congrFun (congrFun h 1) 3
  have h14 := congrFun (congrFun h 1) 4
  have h15 := congrFun (congrFun h 1) 5
  have h16 := congrFun (congrFun h 1) 6
  have h17 := congrFun (congrFun h 1) 7
  have h23 := congrFun (congrFun h 2) 3
  have h24 := congrFun (congrFun h 2) 4
  have h25 := congrFun (congrFun h 2) 5
  have h26 := congrFun (congrFun h 2) 6
  have h27 := congrFun (congrFun h 2) 7
  have h34 := congrFun (congrFun h 3) 4
  have h35 := congrFun (congrFun h 3) 5
  have h36 := congrFun (congrFun h 3) 6
  have h37 := congrFun (congrFun h 3) 7
  have h45 := congrFun (congrFun h 4) 5
  have h46 := congrFun (congrFun h 4) 6
  have h47 := congrFun (congrFun h 4) 7
  have h56 := congrFun (congrFun h 5) 6
  have h57 := congrFun (congrFun h 5) 7
  have h67 := congrFun (congrFun h 6) 7
  simp only [Fin.reduceFinMk, Fin.isValue, rhoMat, sk7, Matrix.mul_apply, Fin.sum_univ_eight, Fin.sum_univ_seven, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, Matrix.cons_val, Matrix.zero_apply] at h01 h02 h03 h04 h05 h06 h07 h12 h13 h14 h15 h16 h17 h23 h24 h25 h26 h27 h34 h35 h36 h37 h45 h46 h47 h56 h57 h67
  rw [sk7_eq X hX]
  have x01 : X 0 1 = 0 := by linarith
  have x02 : X 0 2 = 0 := by linarith
  have x03 : X 0 3 = 0 := by linarith
  have x04 : X 0 4 = 0 := by linarith
  have x05 : X 0 5 = 0 := by linarith
  have x06 : X 0 6 = 0 := by linarith
  have x12 : X 1 2 = 0 := by linarith
  have x13 : X 1 3 = 0 := by linarith
  have x14 : X 1 4 = 0 := by linarith
  have x15 : X 1 5 = 0 := by linarith
  have x16 : X 1 6 = 0 := by linarith
  have x23 : X 2 3 = 0 := by linarith
  have x24 : X 2 4 = 0 := by linarith
  have x25 : X 2 5 = 0 := by linarith
  have x26 : X 2 6 = 0 := by linarith
  have x34 : X 3 4 = 0 := by linarith
  have x35 : X 3 5 = 0 := by linarith
  have x36 : X 3 6 = 0 := by linarith
  have x45 : X 4 5 = 0 := by linarith
  have x46 : X 4 6 = 0 := by linarith
  have x56 : X 5 6 = 0 := by linarith
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sk7, x01, x02, x03, x04, x05, x06, x12, x13, x14, x15, x16, x23, x24, x25, x26, x34, x35, x36, x45, x46, x56]

noncomputable def rhoLin : SoLie 7 →ₗ[ℝ] SoLie 8 where
  toFun X := ⟨rhoMat X.1, rhoMat_skew X.1⟩
  map_add' X Y := Subtype.ext (rhoMat_add X.1 Y.1)
  map_smul' c X := Subtype.ext (rhoMat_smul c X.1)

noncomputable def rhoHom : SoLieHom 7 8 where
  toLinearMap := rhoLin
  map_bracket A B := Subtype.ext (rhoMat_bracket A.1 B.1 A.2 B.2)

lemma part2 : ∃ ρ : SoLieHom 7 8,
      Function.Injective ρ.toLinearMap ∧
      ∀ (X : SoLie 7) (x y : Oct),
        matActImOct X.1 (octIm (octMul (octConj x) y)) =
          imOctAdd
            (octIm (octMul (octConj (matActOct (ρ.toLinearMap X).1 x)) y))
            (octIm (octMul (octConj x) (matActOct (ρ.toLinearMap X).1 y))) := by
  refine ⟨rhoHom, ?_, fun X x y => deriv_id X.1 X.2 x y⟩
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro X hX
  apply Subtype.ext
  exact rhoMat_inj X.1 X.2 (congrArg Subtype.val hX)

end OMA.S_mo_489248

namespace OMA.S_mo_489248

def phiF (u : Oct) (g : OctHeis) : OctHeis :=
  ⟨octMul g.x u, octIm (octMul (octMul u (imOctToOct g.t)) (octConj u))⟩

lemma heis_mul_def (g h : OctHeis) : g * h =
    ⟨octAdd g.x h.x, imOctAdd (imOctAdd g.t h.t) (octIm (octMul (octConj g.x) h.x))⟩ := rfl

set_option maxHeartbeats 4000000 in
lemma phiF_mul (u : Oct) (hu : u.c0 = 0) (g h : OctHeis) :
    phiF u (g * h) = phiF u g * phiF u h := by
  rw [heis_mul_def, heis_mul_def]
  obtain ⟨⟨a0, a1, a2, a3, a4, a5, a6, a7⟩, ⟨s1, s2, s3, s4, s5, s6, s7⟩⟩ := g
  obtain ⟨⟨b0, b1, b2, b3, b4, b5, b6, b7⟩, ⟨t1, t2, t3, t4, t5, t6, t7⟩⟩ := h
  obtain ⟨u0, u1, u2, u3, u4, u5, u6, u7⟩ := u
  simp only at hu
  subst hu
  simp only [phiF, octAdd, imOctAdd, octIm, octMul, octConj, imOctToOct, OctHeis.mk.injEq,
    Oct.mk.injEq, ImOct.mk.injEq]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring

set_option maxHeartbeats 4000000 in
lemma phiF_inv (u : Oct) (hu : u.c0 = 0) (hn : octNormSq u = 1) (g : OctHeis) :
    phiF (octConj u) (phiF u g) = g := by
  obtain ⟨⟨a0, a1, a2, a3, a4, a5, a6, a7⟩, ⟨s1, s2, s3, s4, s5, s6, s7⟩⟩ := g
  obtain ⟨u0, u1, u2, u3, u4, u5, u6, u7⟩ := u
  simp only at hu
  subst hu
  simp only [octNormSq] at hn
  simp only [phiF, octIm, octMul, octConj, imOctToOct, OctHeis.mk.injEq,
    Oct.mk.injEq, ImOct.mk.injEq]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · linear_combination a0 * hn
  · linear_combination a1 * hn
  · linear_combination a2 * hn
  · linear_combination a3 * hn
  · linear_combination a4 * hn
  · linear_combination a5 * hn
  · linear_combination a6 * hn
  · linear_combination a7 * hn
  · linear_combination s1 * (u1 * u1 + u2 * u2 + u3 * u3 + u4 * u4 + u5 * u5 + u6 * u6 + u7 * u7 + 1) * hn
  · linear_combination s2 * (u1 * u1 + u2 * u2 + u3 * u3 + u4 * u4 + u5 * u5 + u6 * u6 + u7 * u7 + 1) * hn
  · linear_combination s3 * (u1 * u1 + u2 * u2 + u3 * u3 + u4 * u4 + u5 * u5 + u6 * u6 + u7 * u7 + 1) * hn
  · linear_combination s4 * (u1 * u1 + u2 * u2 + u3 * u3 + u4 * u4 + u5 * u5 + u6 * u6 + u7 * u7 + 1) * hn
  · linear_combination s5 * (u1 * u1 + u2 * u2 + u3 * u3 + u4 * u4 + u5 * u5 + u6 * u6 + u7 * u7 + 1) * hn
  · linear_combination s6 * (u1 * u1 + u2 * u2 + u3 * u3 + u4 * u4 + u5 * u5 + u6 * u6 + u7 * u7 + 1) * hn
  · linear_combination s7 * (u1 * u1 + u2 * u2 + u3 * u3 + u4 * u4 + u5 * u5 + u6 * u6 + u7 * u7 + 1) * hn

lemma conj_c0 (u : Oct) (hu : u.c0 = 0) : (octConj u).c0 = 0 := hu

lemma conj_norm (u : Oct) (hn : octNormSq u = 1) : octNormSq (octConj u) = 1 := by
  rw [← hn]
  simp only [octNormSq, octConj]
  ring

lemma conj_conj (u : Oct) : octConj (octConj u) = u := by
  obtain ⟨u0, u1, u2, u3, u4, u5, u6, u7⟩ := u
  simp [octConj]

def phiE (u : Oct) (hu : u.c0 = 0) (hn : octNormSq u = 1) : OctHeis ≃* OctHeis where
  toFun := phiF u
  invFun := phiF (octConj u)
  left_inv g := phiF_inv u hu hn g
  right_inv g := by
    have := phiF_inv (octConj u) (conj_c0 u hu) (conj_norm u hn) g
    rwa [conj_conj] at this
  map_mul' := phiF_mul u hu

lemma phiF_nontriv (u : Oct) (hu : u.c0 = 0) (hn : octNormSq u = 1) :
    ∃ t : ImOct, phiF u ⟨octZero, t⟩ ≠ ⟨octZero, t⟩ := by
  obtain ⟨u0, u1, u2, u3, u4, u5, u6, u7⟩ := u
  simp only at hu
  subst hu
  simp only [octNormSq] at hn
  by_contra hcon
  simp only [not_exists, not_not] at hcon
  have h1 := congrArg (fun g => g.t.v1) (hcon ⟨1, 0, 0, 0, 0, 0, 0⟩)
  have h2 := congrArg (fun g => g.t.v2) (hcon ⟨0, 1, 0, 0, 0, 0, 0⟩)
  simp only [phiF, octMul, octConj, octIm, imOctToOct] at h1 h2
  nlinarith [sq_nonneg u1, sq_nonneg u2, sq_nonneg u3, sq_nonneg u4, sq_nonneg u5,
    sq_nonneg u6, sq_nonneg u7]

lemma part1 : ∀ u : Oct, u.c0 = 0 → octNormSq u = 1 →
      (∃ Φ : OctHeis ≃* OctHeis,
        (∀ g : OctHeis,
          Φ g = ⟨octMul g.x u, octIm (octMul (octMul u (imOctToOct g.t)) (octConj u))⟩) ∧
        (∃ t : ImOct, Φ ⟨octZero, t⟩ ≠ ⟨octZero, t⟩)) := by
  intro u hu hn
  exact ⟨phiE u hu hn, fun g => rfl, phiF_nontriv u hu hn⟩

end OMA.S_mo_489248

namespace OMA.S_mo_489248

def Fm (a b : Fin 9) : Matrix (Fin 9) (Fin 9) ℝ :=
  Matrix.of fun x y => (if x = a ∧ y = b then 1 else 0) - (if x = b ∧ y = a then 1 else 0)

lemma Fm_apply (a b x y : Fin 9) :
    Fm a b x y = (if x = a ∧ y = b then 1 else 0) - (if x = b ∧ y = a then 1 else 0) := rfl

lemma Fm_skew (a b : Fin 9) : Matrix.transpose (Fm a b) = -Fm a b := by
  ext x y
  simp only [Matrix.transpose_apply, Matrix.neg_apply, Fm_apply, and_comm (a := y = a),
    and_comm (a := y = b)]
  ring

lemma Fm_mul (a b : Fin 9) (M : Matrix (Fin 9) (Fin 9) ℝ) (x y : Fin 9) :
    (Fm a b * M) x y = (if x = a then M b y else 0) - (if x = b then M a y else 0) := by
  simp only [Matrix.mul_apply, Fm_apply, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul,
    zero_mul, ite_and]
  by_cases h1 : x = a <;> by_cases h2 : x = b <;> simp [h1, h2]

lemma mul_Fm (a b : Fin 9) (M : Matrix (Fin 9) (Fin 9) ℝ) (x y : Fin 9) :
    (M * Fm a b) x y = (if y = b then M x a else 0) - (if y = a then M x b else 0) := by
  simp only [Matrix.mul_apply, Fm_apply, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one,
    mul_zero, ite_and]
  by_cases h1 : y = a <;> by_cases h2 : y = b <;> simp [h1, h2]

lemma T_formula (a b c d : Fin 9) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d)
    (X : Matrix (Fin 9) (Fin 9) ℝ) (hX : Matrix.transpose X = -X) :
    Fm a b * (Fm c d * X - X * Fm c d) - (Fm c d * X - X * Fm c d) * Fm a b =
      -(X b c • Fm a d - X b d • Fm a c - X a c • Fm b d + X a d • Fm b c) := by
  have hs : ∀ i j, X j i = -X i j := fun i j => by
    have := congrFun (congrFun hX i) j
    simpa [Matrix.transpose_apply] using this
  ext x y
  simp only [Matrix.sub_apply, Fm_mul, mul_Fm, Matrix.neg_apply, Matrix.add_apply,
    Matrix.smul_apply, Fm_apply, smul_eq_mul]
  rw [hs d a, hs c a, hs d b, hs c b]
  clear hs hX
  by_cases h1 : x = a <;> by_cases h2 : x = b <;> by_cases h3 : x = c <;> by_cases h4 : x = d <;>
    by_cases h5 : y = a <;> by_cases h6 : y = b <;> by_cases h7 : y = c <;>
    by_cases h8 : y = d <;> simp_all <;> ring

def Fs (a b : Fin 9) : SoLie 9 := ⟨Fm a b, Fm_skew a b⟩

lemma T_val (a b c d : Fin 9) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d)
    (B : SoLie 9) : (soBracket (Fs a b) (soBracket (Fs c d) B)).1 =
      -(B.1 b c • Fm a d - B.1 b d • Fm a c - B.1 a c • Fm b d + B.1 a d • Fm b c) :=
  T_formula a b c d hac had hbc hbd B.1 B.2

lemma fresh (l : List (Fin 9)) (hl : l.length < 9) : ∃ z, z ∉ l := by
  by_contra h
  simp only [not_exists, not_not] at h
  have h1 : (Finset.univ : Finset (Fin 9)) ⊆ l.toFinset := fun z _ => List.mem_toFinset.2 (h z)
  have h2 := Finset.card_le_card h1
  have h3 := List.toFinset_card_le l
  simp at h2
  omega

lemma step (I : Submodule ℝ (SoLie 9)) (hI : IsSoLieIdeal I) (x y p q : Fin 9) (hxy : x ≠ y)
    (hpq : p ≠ q) (hpx : p ≠ x) (hpy : p ≠ y) (hqx : q ≠ x) (hqy : q ≠ y) (h : Fs x y ∈ I) :
    Fs p q ∈ I := by
  have hm := hI (Fs p x) _ (hI (Fs y q) _ h)
  have hv := T_val p x y q hpy hpq hxy (Ne.symm hqx) (Fs x y)
  have e : Fs p q = (-1 : ℝ) • soBracket (Fs p x) (soBracket (Fs y q) (Fs x y)) := by
    apply Subtype.ext
    rw [Submodule.coe_smul, hv]
    ext i j
    simp [Fs, Fm_apply, hxy, hpq, hpx, hpy, hqx, hqy, Ne.symm hxy, Ne.symm hpq, Ne.symm hpx,
      Ne.symm hpy, Ne.symm hqx, Ne.symm hqy]
  rw [e]
  exact I.smul_mem _ hm

lemma all_mem (I : Submodule ℝ (SoLie 9)) (hI : IsSoLieIdeal I) (x y : Fin 9) (hxy : x ≠ y)
    (h : Fs x y ∈ I) (p q : Fin 9) : Fs p q ∈ I := by
  by_cases hpq : p = q
  · subst hpq
    have : Fs p p = 0 := by
      apply Subtype.ext
      ext i j
      simp [Fs, Fm_apply]
    rw [this]; exact I.zero_mem
  obtain ⟨u, hu⟩ := fresh [x, y, p, q] (by simp)
  obtain ⟨v, hv⟩ := fresh [x, y, p, q, u] (by simp)
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hu hv
  have h1 := step I hI x y u v hxy (Ne.symm hv.2.2.2.2) hu.1 hu.2.1 hv.1 hv.2.1 h
  exact step I hI u v p q (Ne.symm hv.2.2.2.2) hpq (Ne.symm hu.2.2.1) (Ne.symm hv.2.2.1)
    (Ne.symm hu.2.2.2) (Ne.symm hv.2.2.2.1) h1

lemma so9_simple (I : Submodule ℝ (SoLie 9)) (hI : IsSoLieIdeal I) : I = ⊥ ∨ I = ⊤ := by
  by_cases h : I = ⊥
  · exact Or.inl h
  right
  obtain ⟨B, hBI, hB0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  have hs : ∀ i j, B.1 j i = -B.1 i j := fun i j => by
    have := congrFun (congrFun B.2 i) j
    simpa [Matrix.transpose_apply] using this
  have hex : ∃ i j, B.1 i j ≠ 0 := by
    by_contra hc
    simp only [not_exists, not_not] at hc
    apply hB0
    apply Subtype.ext
    ext i j
    simp [hc i j]
  obtain ⟨i, j, hij⟩ := hex
  have hne : i ≠ j := by
    rintro rfl
    have := hs i i
    apply hij; linarith
  obtain ⟨b, hb⟩ := fresh [i, j] (by simp)
  obtain ⟨d, hd⟩ := fresh [i, j, b] (by simp)
  obtain ⟨a', ha⟩ := fresh [i, j, b, d] (by simp)
  obtain ⟨d', hd'⟩ := fresh [i, j, b, d, a'] (by simp)
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hb hd ha hd'
  obtain ⟨hb1, hb2⟩ := hb
  obtain ⟨hd1, hd2, hd3⟩ := hd
  obtain ⟨ha1, ha2, ha3, ha4⟩ := ha
  obtain ⟨he1, he2, he3, he4, he5⟩ := hd'
  set S := soBracket (Fs i b) (soBracket (Fs j d) B) with hSdef
  have hS : S ∈ I := hI _ _ (hI _ _ hBI)
  have hSv := T_val i b j d hne (Ne.symm hd1) hb2 (Ne.symm hd3) B
  have hS2 : soBracket (Fs a' b) (soBracket (Fs d d') S) ∈ I := hI _ _ (hI _ _ hS)
  have hS2v := T_val a' b d d' ha4 (Ne.symm he5) (Ne.symm hd3) (Ne.symm he3) S
  have e1 : S.1 b d = B.1 i j := by
    rw [hSv]
    simp [Fm_apply, hb1, hb2, hd1, hd2, hd3, Ne.symm hb1, Ne.symm hb2, Ne.symm hd1,
      Ne.symm hd2, Ne.symm hd3, hne, Ne.symm hne]
  have e2 : S.1 b d' = 0 := by
    rw [hSv]
    simp [Fm_apply, hb1, hb2, hd1, hd2, hd3, Ne.symm hb1, Ne.symm hb2, Ne.symm hd1,
      Ne.symm hd2, Ne.symm hd3, hne, Ne.symm hne, he1, he2, he3, he4, Ne.symm he1,
      Ne.symm he2, Ne.symm he3, Ne.symm he4]
  have e3 : S.1 a' d = 0 := by
    rw [hSv]
    simp [Fm_apply, hb1, hb2, hd1, hd2, hd3, Ne.symm hb1, Ne.symm hb2, Ne.symm hd1,
      Ne.symm hd2, Ne.symm hd3, hne, Ne.symm hne, ha1, ha2, ha3, ha4, Ne.symm ha1,
      Ne.symm ha2, Ne.symm ha3, Ne.symm ha4]
  have e4 : S.1 a' d' = 0 := by
    rw [hSv]
    simp [Fm_apply, hb1, hb2, hd1, hd2, hd3, Ne.symm hb1, Ne.symm hb2, Ne.symm hd1,
      Ne.symm hd2, Ne.symm hd3, hne, Ne.symm hne, ha1, ha2, ha3, ha4, Ne.symm ha1,
      Ne.symm ha2, Ne.symm ha3, Ne.symm ha4, he1, he2, he3, he4, he5, Ne.symm he1,
      Ne.symm he2, Ne.symm he3, Ne.symm he4, Ne.symm he5]
  have hF : Fs a' d' = (-(B.1 i j)⁻¹) • soBracket (Fs a' b) (soBracket (Fs d d') S) := by
    apply Subtype.ext
    rw [Submodule.coe_smul, hS2v, e1, e2, e3, e4]
    ext x y
    simp only [Fs, zero_smul, sub_zero, add_zero, Matrix.smul_apply, Matrix.neg_apply,
      smul_eq_mul]
    field_simp
  have hmem : Fs a' d' ∈ I := by rw [hF]; exact I.smul_mem _ hS2
  have hall := all_mem I hI a' d' (Ne.symm he5) hmem
  rw [Submodule.eq_top_iff']
  intro A
  have hA : ∀ i j, A.1 j i = -A.1 i j := fun i j => by
    have := congrFun (congrFun A.2 i) j
    simpa [Matrix.transpose_apply] using this
  have hsum : A = ∑ p, ∑ q, (A.1 p q / 2) • Fs p q := by
    apply Subtype.ext
    simp only [Submodule.coe_sum, Submodule.coe_smul]
    ext x y
    simp only [Matrix.sum_apply, Matrix.smul_apply, Fs, Fm_apply, smul_eq_mul, mul_sub,
      Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero, ite_and, Finset.sum_ite_irrel,
      Finset.sum_const_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [hA x y]
    ring
  rw [hsum]
  exact Submodule.sum_mem _ fun p _ => Submodule.sum_mem _ fun q _ => I.smul_mem _ (hall p q)

def skewEquiv (n : ℕ) : SoLie n ≃ₗ[ℝ] ({p : Fin n × Fin n // p.1 < p.2} → ℝ) where
  toFun A p := A.1 p.1.1 p.1.2
  invFun f := ⟨Matrix.of fun i j => if h : i < j then f ⟨(i, j), h⟩ else
      if h' : j < i then -f ⟨(j, i), h'⟩ else 0, by
    show Matrix.transpose _ = -_
    ext i j
    simp only [Matrix.transpose_apply, Matrix.of_apply, Matrix.neg_apply]
    by_cases h1 : i < j
    · have h2 : ¬ j < i := by omega
      simp [h1, h2]
    · by_cases h2 : j < i
      · simp [h1, h2]
      · simp [h1, h2]⟩
  map_add' A B := rfl
  map_smul' c A := rfl
  left_inv A := by
    have hA : ∀ i j, A.1 j i = -A.1 i j := fun i j => by
      have := congrFun (congrFun A.2 i) j
      simpa [Matrix.transpose_apply] using this
    apply Subtype.ext
    ext i j
    simp only [Matrix.of_apply]
    by_cases h1 : i < j
    · simp [h1]
    · by_cases h2 : j < i
      · simp [h1, h2, hA j i]
      · have : i = j := by omega
        subst this
        simp only [lt_self_iff_false, dite_false]
        have := hA i i
        linarith
  right_inv f := by
    funext p
    simp [p.2]

lemma finrank_so (n : ℕ) : Module.finrank ℝ (SoLie n) =
    Fintype.card {p : Fin n × Fin n // p.1 < p.2} := by
  rw [(skewEquiv n).finrank_eq, Module.finrank_fintype_fun_eq_card]

lemma finrank_so7 : Module.finrank ℝ (SoLie 7) = 21 := by rw [finrank_so]; decide
lemma finrank_so8 : Module.finrank ℝ (SoLie 8) = 28 := by rw [finrank_so]; decide
lemma finrank_so9 : Module.finrank ℝ (SoLie 9) = 36 := by rw [finrank_so]; decide

lemma finrank_le28 (m : ℕ) (hm : m ≤ 8) : Module.finrank ℝ (SoLie m) ≤ 28 := by
  rw [finrank_so]
  interval_cases m <;> decide


lemma hom_zero (m : ℕ) (hm : m ≤ 8) (φ : SoLieHom 9 m) (X : SoLie 9) : φ.toLinearMap X = 0 := by
  have hK : IsSoLieIdeal (LinearMap.ker φ.toLinearMap) := by
    intro A B hB
    simp only [LinearMap.mem_ker] at hB ⊢
    rw [φ.map_bracket, hB]
    apply Subtype.ext
    simp [soBracket]
  rcases so9_simple _ hK with h | h
  · exfalso
    have hinj : Function.Injective φ.toLinearMap := LinearMap.ker_eq_bot.1 h
    have h1 := LinearMap.finrank_le_finrank_of_injective hinj
    rw [finrank_so9] at h1
    have h2 := finrank_le28 m hm
    omega
  · have : X ∈ LinearMap.ker φ.toLinearMap := h ▸ Submodule.mem_top
    exact this

end OMA.S_mo_489248

namespace OMA.S_mo_489248

theorem solution_aux : type_of% @main :=
  ⟨part1, part2, ⟨so9_simple, hom_zero, fun φ₁ φ₂ X =>
    ⟨hom_zero 8 le_rfl φ₁ X, hom_zero 7 (by norm_num) φ₂ X⟩⟩,
    finrank_so7, finrank_so8, finrank_so9⟩

end OMA.S_mo_489248

theorem OMA.solution : type_of% @OMA.S_mo_489248.main := OMA.S_mo_489248.solution_aux
