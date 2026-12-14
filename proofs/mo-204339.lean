import OMAStatements.S_mo_204339

/-
Crux of the disproof. Let J be the complex diagonal matrix diag(1, -1, 1) and
let G be the real Lie algebra of trace-zero complex 3 by 3 matrices A with
-J Aᴴ J = A. For every A and B in G, the real Killing form satisfies
(killingForm ℝ G A B : ℂ) = 6 * trace (A * B). In particular, for every
nonzero A in G, -killingForm ℝ G A (J A J) is strictly positive. This
certifies that conjugation by J gives the required Cartan decomposition.

For the direction diag(1, 0, -1), take the ordered negative root vectors
E₃₂, E₂₁, E₃₁ and the highest weight of the first standard basis vector.
In the standard quotient the first two root vectors have noncompact degree
one and the third has degree zero. The witness E₃₂ E₂₁ - E₃₁ kills the
highest vector, and its rescaling at t = 2 sends that vector to 3 e₃.
-/

open scoped TensorProduct Matrix
open OMA.S_mo_204339
open LieAlgebra

namespace OMA.Counter204339

universe u

noncomputable section

local instance : LieRing (Matrix (Fin 3) (Fin 3) ℂ) := LieRing.ofAssociativeRing
local instance (K : Type*) [CommRing K] [Algebra K ℂ] :
    LieAlgebra K (Matrix (Fin 3) (Fin 3) ℂ) := LieAlgebra.ofAssociativeAlgebra

abbrev Mat := Matrix (Fin 3) (Fin 3) ℂ
noncomputable def sig : Fin 3 → ℂ := ![1,-1,1]
noncomputable def J : Mat := Matrix.diagonal sig

lemma sig_sq (i : Fin 3) : sig i * sig i = 1 := by fin_cases i <;> norm_num [sig]
lemma J_sq : J * J = 1 := by
  rw [J, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext i
  exact sig_sq i
lemma J_star : Jᴴ = J := by
  rw [J, Matrix.diagonal_conjTranspose]
  congr 1
  funext i
  fin_cases i <;> norm_num [sig]

noncomputable def th (A : Mat) : Mat := J * A * J

lemma th_apply (A : Mat) (i j : Fin 3) : th A i j = sig i * A i j * sig j := by
  simp [th, J, Matrix.diagonal_mul, Matrix.mul_diagonal]

lemma th_add (A B : Mat) : th (A + B) = th A + th B := by
  simp [th, mul_add, add_mul]
lemma th_neg (A : Mat) : th (-A) = -th A := by simp [th]
lemma th_sub (A B : Mat) : th (A - B) = th A - th B := by
  simp [th, mul_sub, sub_mul]
lemma th_zero : th 0 = 0 := by simp [th]
lemma th_smul {K : Type*} [CommRing K] [Algebra K ℂ] (a : K) (A : Mat) :
    th (a • A) = a • th A := by
  simp [th, Matrix.mul_smul, Matrix.smul_mul]
lemma th_mul (A B : Mat) : th (A * B) = th A * th B := by
  unfold th
  calc
    J * (A * B) * J = J * A * (J * J) * B * J := by simp [J_sq, mul_assoc]
    _ = (J * A * J) * (J * B * J) := by simp only [mul_assoc]
lemma th_invol (A : Mat) : th (th A) = A := by
  unfold th
  calc
    J * (J * A * J) * J = (J * J) * A * (J * J) := by simp only [mul_assoc]
    _ = A := by simp [J_sq]
lemma th_star (A : Mat) : (th A)ᴴ = th Aᴴ := by
  simp [th, Matrix.conjTranspose_mul, J_star, mul_assoc]
lemma th_trace (A : Mat) : (th A).trace = A.trace := by
  rw [th, Matrix.trace_mul_comm, ← mul_assoc, J_sq, one_mul]
lemma th_lie (A B : Mat) : th ⁅A, B⁆ = ⁅th A, th B⁆ := by
  simp only [Ring.lie_def, th_sub, th_mul]

noncomputable def sc (A : Mat) : Mat := -th Aᴴ

lemma sc_invol (A : Mat) : sc (sc A) = A := by
  simp [sc, Matrix.conjTranspose_neg, th_neg, th_star, th_invol]
lemma sc_smul (a : ℂ) (A : Mat) : sc (a • A) = star a • sc A := by
  simp [sc, Matrix.conjTranspose_smul, th_smul]
lemma sc_real_smul (a : ℝ) (A : Mat) : sc (a • A) = a • sc A := by
  simp [sc, Matrix.conjTranspose_smul, th_smul]
lemma sc_add (A B : Mat) : sc (A + B) = sc A + sc B := by
  simp [sc, Matrix.conjTranspose_add, th_add, neg_add, add_comm]
lemma sc_neg (A : Mat) : sc (-A) = -sc A := by simp [sc, th_neg]
lemma sc_sub (A B : Mat) : sc (A - B) = sc A - sc B := by
  simp [sub_eq_add_neg, sc_add, sc_neg]
lemma sc_zero : sc 0 = 0 := by simp [sc, th_zero]
lemma sc_trace (A : Mat) : (sc A).trace = -star A.trace := by
  simp [sc, th_trace, Matrix.trace_conjTranspose]
lemma sc_lie (A B : Mat) : sc ⁅A, B⁆ = ⁅sc A, sc B⁆ := by
  simp only [sc, Ring.lie_def, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, th_sub,
    th_mul, neg_mul_neg, neg_sub]

noncomputable def realForm : LieSubalgebra ℝ Mat where
  carrier := {A | A.trace = 0 ∧ sc A = A}
  zero_mem' := by simp [sc_zero]
  add_mem' {A B} hA hB := by
    change (A + B).trace = 0 ∧ sc (A + B) = A + B
    exact ⟨by rw [Matrix.trace_add, hA.1, hB.1, add_zero], by rw [sc_add, hA.2, hB.2]⟩
  smul_mem' a {A} hA := by
    change (a • A).trace = 0 ∧ sc (a • A) = a • A
    exact ⟨by rw [Matrix.trace_smul, hA.1, smul_zero], by rw [sc_real_smul, hA.2]⟩
  lie_mem' {A B} hA hB := by
    change (⁅A, B⁆ : Mat).trace = 0 ∧ sc ⁅A, B⁆ = ⁅A,B⁆
    exact ⟨by rw [Ring.lie_def, Matrix.trace_sub, Matrix.trace_mul_comm A B, sub_self],
      by rw [sc_lie, hA.2, hB.2]⟩

local instance liftLieRing (A : Type*) [LieRing A] : LieRing (ULift.{u} A) where
  bracket x y := ⟨⁅x.down, y.down⁆⟩
  add_lie x y z := ULift.ext _ _ (LieRing.add_lie x.down y.down z.down)
  lie_add x y z := ULift.ext _ _ (LieRing.lie_add x.down y.down z.down)
  lie_self x := ULift.ext _ _ (LieRing.lie_self x.down)
  leibniz_lie x y z := ULift.ext _ _ (LieRing.leibniz_lie x.down y.down z.down)

local instance liftLieAlgebra (R A : Type*) [CommRing R] [LieRing A] [LieAlgebra R A] :
    LieAlgebra R (ULift.{u} A) where
  lie_smul r x y := ULift.ext _ _ (LieAlgebra.lie_smul r x.down y.down)

abbrev G := ULift.{u} ↥realForm
abbrev L := Complexification G.{u}
abbrev Sl := SpecialLinear.sl (Fin 3) ℂ

local instance : Coe G.{u} Mat := ⟨fun x => (x.down : Mat)⟩

lemma g_inj : Function.Injective (fun x : G.{u} => (x : Mat)) :=
  fun x y h => ULift.ext x y (Subtype.ext h)

def baseEquiv : G.{u} ≃ₗ⁅ℝ⁆ ↥realForm where
  __ := ULift.moduleEquiv
  map_lie' := rfl

def realIncl : G.{u} →ₗ⁅ℝ⁆ Mat := realForm.incl.comp (baseEquiv.{u}).toLieHom

lemma trG (x : G.{u}) : (x : Mat).trace = 0 := x.down.property.1
lemma scG (x : G.{u}) : sc (x : Mat) = x := x.down.property.2

noncomputable def theta (x : G.{u}) : G.{u} :=
  ⟨⟨th (x : Mat), by
    change (th (x : Mat)).trace = 0 ∧ sc (th (x : Mat)) = th (x : Mat)
    refine ⟨(th_trace _).trans (trG.{u} x), ?_⟩
    calc
      sc (th (x : Mat)) = th (sc (x : Mat)) := by simp [sc, th_star, th_neg]
      _ = th (x : Mat) := by rw [scG.{u}]⟩⟩

lemma theta_invol : Function.Involutive theta.{u} :=
  fun x => g_inj.{u} (th_invol (x : Mat))

noncomputable def thetaEquiv : G.{u} ≃ₗ⁅ℝ⁆ G.{u} where
  toFun := theta.{u}
  invFun := theta.{u}
  left_inv := theta_invol.{u}
  right_inv := theta_invol.{u}
  map_add' x y := g_inj.{u} (th_add (x : Mat) (y : Mat))
  map_smul' a x := g_inj.{u} (th_smul a (x : Mat))
  map_lie' {x y} := g_inj.{u} (th_lie (x : Mat) (y : Mat))

lemma theta_adj (x : G.{u}) : (theta.{u} x : Mat) = -(x : Mat)ᴴ := by
  change th (x : Mat) = _
  have h := congrArg th (scG.{u} x)
  simpa only [sc, th_neg, th_invol] using h.symm

def realInclusion : G.{u} →ₗ[ℝ] Mat := (realIncl.{u}).toLinearMap

local instance : FiniteDimensional ℝ G.{u} :=
  FiniteDimensional.of_injective realInclusion.{u} g_inj.{u}

noncomputable def matLinear : L.{u} →ₗ[ℂ] Mat :=
  TensorProduct.AlgebraTensorModule.lift
    { toFun := fun a => a • realInclusion.{u}
      map_add' := fun a b => add_smul a b _
      map_smul' := fun a b => smul_assoc a b _ }

@[simp] lemma matLinear_tmul (a : ℂ) (x : G.{u}) :
    matLinear.{u} (a ⊗ₜ[ℝ] x) = a • (x : Mat) := rfl

lemma matLinear_lie (x y : L.{u}) : matLinear.{u} ⁅x, y⁆ = ⁅matLinear.{u} x, matLinear.{u} y⁆ := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a x =>
    induction y using TensorProduct.induction_on with
    | zero =>
      have h : ⁅(a ⊗ₜ[ℝ] x : L.{u}), (0 : L.{u})⁆ = 0 := by
        have q := LieRing.lie_add (a ⊗ₜ[ℝ] x : L.{u}) (0 : L.{u}) 0
        simp only [add_zero] at q
        exact add_left_cancel (by simpa only [add_zero] using q.symm)
      simp only [h, map_zero, lie_zero]
    | tmul b y =>
      simp only [LieAlgebra.ExtendScalars.bracket_tmul, matLinear_tmul.{u}, smul_lie, lie_smul]
      rw [smul_smul, mul_comm a b]
      rfl
    | add y z hy hz => rw [LieRing.lie_add, map_add, hy, hz, map_add, LieRing.lie_add]
  | add x z hx hz => simp only [add_lie, map_add, hx, hz]

noncomputable def matLie : L.{u} →ₗ⁅ℂ⁆ Mat :=
  { matLinear.{u} with map_lie' := fun {x y} => matLinear_lie.{u} x y }

lemma mat_trace (x : L.{u}) : (matLie.{u} x).trace = 0 := by
  change (matLinear.{u} x).trace = 0
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a x => simp [trG.{u}]
  | add x y hx hy => simp [Matrix.trace_add, hx, hy]

lemma tensor_repr (z : L.{u}) :
    ∃ x y : G.{u}, z = (1 : ℂ) ⊗ₜ[ℝ] x + Complex.I ⊗ₜ[ℝ] y := by
  induction z using TensorProduct.induction_on with
  | zero => exact ⟨0, 0, by simp⟩
  | tmul a x =>
    refine ⟨a.re • x, a.im • x, ?_⟩
    rw [← TensorProduct.smul_tmul, ← TensorProduct.smul_tmul, ← TensorProduct.add_tmul]
    congr 1
    simpa [Complex.real_smul, mul_comm] using (Complex.re_add_im a).symm
  | add x y hx hy =>
    obtain ⟨a,b,rfl⟩ := hx
    obtain ⟨c,d,rfl⟩ := hy
    exact ⟨a+c,b+d, by simp only [TensorProduct.tmul_add]; abel⟩

lemma mat_inj : Function.Injective matLie.{u} := by
  apply LinearMap.ker_eq_bot.mp
  change LinearMap.ker matLinear.{u} = ⊥
  rw [Submodule.eq_bot_iff]
  intro z hz
  obtain ⟨x, y, rfl⟩ := tensor_repr.{u} z
  have a : (x : Mat) + Complex.I • (y : Mat) = 0 := by
    simpa only [LinearMap.mem_ker, map_add, matLinear_tmul.{u}, one_smul] using hz
  have b : (x : Mat) - Complex.I • (y : Mat) = 0 := by
    have := congrArg sc a
    simpa [sc_add, sc_smul, scG.{u}, sc_zero, Complex.star_def, sub_eq_add_neg] using this
  have hx : (x : Mat) = 0 := by
    have q : (2 : ℂ) • (x : Mat) = 0 := by
      rw [two_smul]
      calc
        (x : Mat) + x = ((x : Mat) + Complex.I • (y : Mat)) +
            ((x : Mat) - Complex.I • (y : Mat)) := by abel
        _ = 0 := by rw [a, b, add_zero]
    exact (smul_eq_zero.mp q).resolve_left (by norm_num)
  have hy : (y : Mat) = 0 := by
    rw [hx, zero_add] at a
    exact (smul_eq_zero.mp a).resolve_left Complex.I_ne_zero
  rw [show x = 0 from g_inj.{u} hx, show y = 0 from g_inj.{u} hy]
  simp

lemma exists_mat (A : Mat) (hA : A.trace = 0) : ∃ z : L.{u}, matLie.{u} z = A := by
  have hsc : (sc A).trace = 0 := by simp [sc_trace, hA]
  let x : G.{u} := ⟨⟨(2 : ℝ)⁻¹ • (A + sc A), by
    change ((2 : ℝ)⁻¹ • (A + sc A)).trace = 0 ∧
      sc ((2 : ℝ)⁻¹ • (A + sc A)) = (2 : ℝ)⁻¹ • (A + sc A)
    simp [Matrix.trace_smul, Matrix.trace_add, hA, hsc, sc_real_smul, sc_add, sc_invol, add_comm]⟩⟩
  let y : G.{u} := ⟨⟨(2 : ℝ)⁻¹ • (-Complex.I • (A - sc A)), by
    change ((2 : ℝ)⁻¹ • (-Complex.I • (A - sc A))).trace = 0 ∧
      sc ((2 : ℝ)⁻¹ • (-Complex.I • (A - sc A))) = (2 : ℝ)⁻¹ • (-Complex.I • (A - sc A))
    refine ⟨by simp [Matrix.trace_smul, Matrix.trace_sub, hA, hsc], ?_⟩
    rw [sc_real_smul, sc_smul, sc_sub, sc_invol]
    rw [show star (-Complex.I) = Complex.I by simp [Complex.star_def],
      show sc A - A = -(A - sc A) by abel, smul_neg, neg_smul]⟩⟩
  refine ⟨(1 : ℂ) ⊗ₜ[ℝ] x + Complex.I ⊗ₜ[ℝ] y, ?_⟩
  change matLinear.{u} _ = _
  rw [map_add, matLinear_tmul.{u}, matLinear_tmul.{u}, one_smul]
  change (2 : ℝ)⁻¹ • (A + sc A) + Complex.I • ((2 : ℝ)⁻¹ • (-Complex.I • (A - sc A))) = A
  rw [smul_comm Complex.I, smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul, ← smul_add]
  rw [show A + sc A + (A - sc A) = (2 : ℝ) • A by rw [two_smul]; abel]
  rw [smul_smul, inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_smul]

noncomputable def slHom : L.{u} →ₗ⁅ℂ⁆ Sl where
  toFun x := ⟨matLie.{u} x, mat_trace.{u} x⟩
  map_add' x y := Subtype.ext (map_add matLie.{u} x y)
  map_smul' a x := Subtype.ext (map_smul matLie.{u} a x)
  map_lie' {x y} := Subtype.ext ((matLie.{u}).map_lie x y)

noncomputable def slEquiv : L.{u} ≃ₗ⁅ℂ⁆ Sl :=
  LieEquiv.ofBijective slHom.{u}
    ⟨fun _ _ h => mat_inj.{u} (congrArg Subtype.val h), fun A => by
      obtain ⟨x, hx⟩ := exists_mat.{u} (A : Mat) A.property
      exact ⟨x, Subtype.ext hx⟩⟩

lemma basis_mat_repr (A : Mat) (i j : Fin 3) :
    (Matrix.stdBasis ℂ (Fin 3) (Fin 3)).repr A (i,j) = A i j := by
  let b := Matrix.stdBasis ℂ (Fin 3) (Fin 3)
  have h := congrArg (fun B : Mat => B i j) (b.sum_repr A)
  simpa [b, Matrix.sum_apply, Matrix.stdBasis_eq_single, Matrix.single, Matrix.smul_apply,
    Fintype.sum_prod_type, ite_and] using h

lemma trace_mat_end (f : Mat →ₗ[ℂ] Mat) :
    LinearMap.trace ℂ Mat f =
      ∑ i : Fin 3, ∑ j : Fin 3, f (Matrix.single i j 1) i j := by
  rw [LinearMap.trace_eq_matrix_trace ℂ (Matrix.stdBasis ℂ (Fin 3) (Fin 3))]
  simp only [Matrix.trace, Matrix.diag_apply, LinearMap.toMatrix_apply, Fintype.sum_prod_type]
  simp only [Matrix.stdBasis_eq_single, basis_mat_repr]

lemma sandwich_single (A B : Mat) (i j : Fin 3) :
    (A * (Matrix.single i j 1 : Mat) * B) i j = A i i * B j j := by
  rw [Matrix.mul_apply, Finset.sum_eq_single j]
  · simp
  · intro k _ h
    rw [Matrix.mul_single_apply_of_ne _ _ _ _ _ h, zero_mul]
  · simp

lemma trace_ad_mat (A B : Mat) :
    LinearMap.trace ℂ Mat (ad ℂ Mat A ∘ₗ ad ℂ Mat B) =
      6 * (A * B).trace - 2 * A.trace * B.trace := by
  have h (i j : Fin 3) :
      (ad ℂ Mat A ∘ₗ ad ℂ Mat B) (Matrix.single i j 1) i j =
        (A * B) i i - A i i * B j j - (B i i * A j j - (B * A) j j) := by
    let E : Mat := Matrix.single i j 1
    have q : (ad ℂ Mat A ∘ₗ ad ℂ Mat B) E =
        (A * B) * E - (A * E) * B - ((B * E) * A - E * (B * A)) := by
      simp only [LinearMap.comp_apply, LieAlgebra.ad_apply, Ring.lie_def]
      noncomm_ring
    change ((ad ℂ Mat A ∘ₗ ad ℂ Mat B) E) i j = _
    rw [q]
    simp [E, sandwich_single]
  rw [trace_mat_end]
  simp_rw [h]
  have hab := Matrix.trace_mul_comm B A
  simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_three] at hab ⊢
  linear_combination 3 * hab

lemma killing_sl (A B : Sl) :
    killingForm ℂ Sl A B = 6 * ((A : Mat) * (B : Mat)).trace := by
  let f := ad ℂ Mat (A : Mat) ∘ₗ ad ℂ Mat (B : Mat)
  have hf (X : Mat) : f X ∈ (SpecialLinear.sl (Fin 3) ℂ).toSubmodule := by
    change (⁅(A : Mat), ⁅(B : Mat), X⁆⁆ : Mat).trace = 0
    rw [Ring.lie_def, Matrix.trace_sub, Matrix.trace_mul_comm (A : Mat) _, sub_self]
  rw [killingForm_apply_apply]
  change LinearMap.trace ℂ Sl (f.restrict (fun x _ => hf x)) = _
  change LinearMap.trace ℂ ↥(SpecialLinear.sl (Fin 3) ℂ).toSubmodule
    (f.restrict (fun x _ => hf x)) = _
  rw [LinearMap.trace_restrict_eq_of_forall_mem _ f hf]
  change LinearMap.trace ℂ Mat (ad ℂ Mat (A : Mat) ∘ₗ ad ℂ Mat (B : Mat)) = _
  rw [trace_ad_mat]
  have hA : (A : Mat).trace = 0 := A.property
  simp [hA]

lemma killing_real_eq (x y : G.{u}) :
    (↑(killingForm ℝ G.{u} x y) : ℂ) = 6 * ((x : Mat) * (y : Mat)).trace := by
  have h := killingForm_of_equiv_apply slEquiv.{u} ((1 : ℂ) ⊗ₜ[ℝ] x) ((1 : ℂ) ⊗ₜ[ℝ] y)
  rw [killing_sl] at h
  change 6 * (matLinear.{u} ((1 : ℂ) ⊗ₜ[ℝ] x) * matLinear.{u} ((1 : ℂ) ⊗ₜ[ℝ] y)).trace =
    LieModule.traceForm ℂ L.{u} L.{u} ((1 : ℂ) ⊗ₜ[ℝ] x) ((1 : ℂ) ⊗ₜ[ℝ] y) at h
  rw [LieModule.traceForm_baseChange] at h
  simpa [LinearMap.BilinForm.baseChange_tmul] using h.symm

lemma trace_star_pos (A : Mat) (ha : A ≠ 0) : 0 < (A * Aᴴ).trace.re := by
  have h : ∃ i j : Fin 3, A i j ≠ 0 := by
    by_contra! h
    exact ha (Matrix.ext fun i j => h i j)
  obtain ⟨i,j,hij⟩ := h
  have he : (A * Aᴴ).trace.re =
      ∑ k : Fin 3, ∑ l : Fin 3, Complex.normSq (A k l) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Complex.star_def, Complex.mul_conj, Complex.re_sum, Complex.ofReal_re]
  rw [he]
  refine Finset.sum_pos' (fun k _ => Finset.sum_nonneg fun l _ => Complex.normSq_nonneg _) ?_
  exact ⟨i, Finset.mem_univ _, Finset.sum_pos'
    (fun l _ => Complex.normSq_nonneg _) ⟨j, Finset.mem_univ _, Complex.normSq_pos.mpr hij⟩⟩

lemma killing_pos (x : G.{u}) (hx : x ≠ 0) : 0 < -killingForm ℝ G.{u} x (theta.{u} x) := by
  have h := killing_real_eq.{u} x (theta.{u} x)
  rw [theta_adj.{u}, mul_neg, Matrix.trace_neg, mul_neg] at h
  have hr := congrArg Complex.re h
  have hA : (x : Mat) ≠ 0 := fun h => hx (g_inj.{u} h)
  have hp := trace_star_pos (x : Mat) hA
  simp only [Complex.ofReal_re, Complex.neg_re, Complex.mul_re,
    Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero] at hr
  linarith

noncomputable def decomp : CartanDecomposition G.{u} where
  involution := thetaEquiv.{u}
  involutive := theta_invol.{u}
  positive := killing_pos.{u}

local instance : IsKilling ℝ G.{u} where
  killingCompl_top_eq_bot := by
    rw [eq_bot_iff]
    intro x hx
    rw [LieIdeal.mem_killingCompl] at hx
    by_contra h
    have hp := killing_pos.{u} x (by simpa using h)
    have hz := hx (theta.{u} x) (by simp)
    rw [LieModule.traceForm_comm ℝ G.{u} G.{u}] at hz
    rw [hz, neg_zero] at hp
    exact (lt_irrefl _ hp)



def IsDiag (A : Mat) : Prop := ∀ i j, i ≠ j → A i j = 0

lemma isDiag_diagonal (d : Fin 3 → ℂ) : IsDiag (Matrix.diagonal d) :=
  fun i j hij => Matrix.diagonal_apply_ne _ hij

lemma eq_diagonal {A : Mat} (hA : IsDiag A) : A = Matrix.diagonal A.diag := by
  ext i j
  by_cases hij : i = j
  · subst j
    simp
  · rw [hA i j hij, Matrix.diagonal_apply_ne _ hij]

lemma lie_diag (d : Fin 3 → ℂ) (A : Mat) (i j : Fin 3) :
    ⁅Matrix.diagonal d, A⁆ i j = (d i - d j) * A i j := by
  simp only [Ring.lie_def, Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]
  ring

lemma diagonal_lie (A : Mat) (d : Fin 3 → ℂ) (i j : Fin 3) :
    ⁅A, Matrix.diagonal d⁆ i j = (d j - d i) * A i j := by
  simp only [Ring.lie_def, Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]
  ring

lemma lie_isDiag {A B : Mat} (hA : IsDiag A) (hB : IsDiag B) : ⁅A,B⁆ = 0 := by
  rw [eq_diagonal hA, eq_diagonal hB, Ring.lie_def, Matrix.diagonal_mul_diagonal,
    Matrix.diagonal_mul_diagonal]
  apply sub_eq_zero.mpr
  congr 1
  funext i
  exact mul_comm _ _

def diagSub (K : Type*) [Field K] [Algebra K ℂ] : LieSubalgebra K Mat where
  carrier := {A | IsDiag A}
  zero_mem' := fun _ _ _ => rfl
  add_mem' {A B} hA hB i j hij := by
    simp [Matrix.add_apply, hA i j hij, hB i j hij]
  smul_mem' a {A} hA i j hij := by
    simp [Matrix.smul_apply, hA i j hij]
  lie_mem' hA hB := by
    rw [lie_isDiag hA hB]
    exact fun _ _ _ => rfl

lemma diagCartan {K E : Type*} [Field K] [Algebra K ℂ] [LieRing E] [LieAlgebra K E]
    (f : E →ₗ⁅K⁆ Mat) (hf : Function.Injective f)
    (v : E) (hv : IsDiag (f v)) (hv' : Function.Injective (f v).diag) :
    ((diagSub K).comap f).IsCartanSubalgebra := by
  let H := (diagSub K).comap f
  haveI : IsLieAbelian H := by
    constructor
    intro x y
    apply Subtype.ext
    apply hf
    change f ⁅(x : E), (y : E)⁆ = f 0
    rw [f.map_lie, map_zero]
    exact lie_isDiag (A := f (x : E)) (B := f (y : E)) x.property y.property
  refine ⟨inferInstance, le_antisymm ?_ H.le_normalizer⟩
  intro x hx
  rw [LieSubalgebra.mem_normalizer_iff] at hx
  have hz : IsDiag (f ⁅x, v⁆) := hx v hv
  intro i j hij
  have h := hz i j hij
  rw [f.map_lie, eq_diagonal hv, diagonal_lie] at h
  exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr (fun e => hij (hv' e).symm))

lemma th_isDiag {A : Mat} (hA : IsDiag A) : th A = A := by
  ext i j
  rw [th_apply]
  by_cases h : i = j
  · subst j
    rw [mul_right_comm, sig_sq, one_mul]
  · rw [hA i j h, mul_zero, zero_mul]

def d : Fin 3 → ℂ := ![1,0,-1]

lemma d_inj : Function.Injective d := by
  intro i j h
  fin_cases i <;> fin_cases j <;> norm_num [d] at h <;> rfl

def v₀ : G.{u} := ⟨⟨Matrix.diagonal (fun i => Complex.I * d i), by
  change (Matrix.diagonal _ : Mat).trace = 0 ∧ sc (Matrix.diagonal _) = _
  constructor
  · simp [Matrix.trace, Fin.sum_univ_three, d]
  · rw [sc, Matrix.diagonal_conjTranspose, th_isDiag (isDiag_diagonal _)]
    ext i j
    by_cases hij : i = j
    · subst j
      fin_cases i <;> simp [d, Complex.star_def]
    · simp [Matrix.diagonal_apply_ne _ hij]⟩⟩

lemma diag_compact (x : G.{u}) (hx : IsDiag (x : Mat)) : x ∈ (decomp.{u}).compact :=
  g_inj.{u} (th_isDiag hx)

def hCompact : LieSubalgebra ℝ (decomp.{u}).compact :=
  (diagSub ℝ).comap ((realIncl.{u}).comp (decomp.{u}).compact.incl)

abbrev hReal : LieSubalgebra ℝ G.{u} := (hCompact.{u}).map (decomp.{u}).compact.incl

lemma hReal_eq : hReal.{u} = (diagSub ℝ).comap realIncl.{u} := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact hy
  · intro hx
    exact ⟨⟨x, diag_compact.{u} x hx⟩, hx, rfl⟩

lemma v₀_diag : IsDiag (v₀.{u} : Mat) := isDiag_diagonal _

lemma v₀_inj : Function.Injective (v₀.{u} : Mat).diag := by
  intro i j hij
  simp only [v₀, Matrix.diag_diagonal] at hij
  exact d_inj (mul_left_cancel₀ Complex.I_ne_zero hij)

local instance : (hCompact.{u}).IsCartanSubalgebra :=
  diagCartan _ (fun _ _ h => Subtype.ext (g_inj.{u} h))
    ⟨v₀.{u}, diag_compact.{u} v₀.{u} v₀_diag.{u}⟩ v₀_diag.{u} v₀_inj.{u}

local instance : (hReal.{u}).IsCartanSubalgebra := by
  rw [hReal_eq.{u}]
  exact diagCartan _ g_inj.{u} v₀.{u} v₀_diag.{u} v₀_inj.{u}

abbrev H := complexCartan hReal.{u}

lemma v_mem_hReal (x : G.{u}) (hx : IsDiag (x : Mat)) : x ∈ hReal.{u} := by
  rw [hReal_eq.{u}]
  exact hx

lemma pure_mem_H (x : G.{u}) (hx : IsDiag (x : Mat)) : (1 : ℂ) ⊗ₜ[ℝ] x ∈ H.{u} :=
  LieSubalgebra.subset_lieSpan ⟨⟨x, v_mem_hReal.{u} x hx⟩, rfl⟩

lemma matLie_tmul (a : ℂ) (x : G.{u}) :
    matLie.{u} (a ⊗ₜ[ℝ] x) = a • (x : Mat) := rfl

lemma h_mat_diag (u : H.{u}) : IsDiag (matLie.{u} (u : L.{u})) := by
  have hle : H.{u} ≤ (diagSub ℂ).comap matLie.{u} := by
    apply LieSubalgebra.lieSpan_le.mpr
    rintro _ ⟨x, rfl⟩
    change IsDiag (matLie.{u} ((1 : ℂ) ⊗ₜ[ℝ] (x : G.{u})))
    rw [matLie_tmul.{u}, one_smul]
    have hx : (x : G.{u}) ∈ (diagSub ℝ).comap realIncl.{u} := hReal_eq.{u} ▸ x.property
    exact hx
  exact hle u.property

def direction : H.{u} :=
  ⟨-Complex.I • ((1 : ℂ) ⊗ₜ[ℝ] v₀.{u}), (H.{u}).smul_mem _ (pure_mem_H.{u} v₀.{u} v₀_diag.{u})⟩

lemma direction_mat : matLie.{u} (direction.{u} : L.{u}) = Matrix.diagonal d := by
  change matLie.{u} (-Complex.I • ((1 : ℂ) ⊗ₜ[ℝ] v₀.{u})) = _
  rw [map_smul, matLie_tmul.{u}, one_smul]
  change -Complex.I • Matrix.diagonal (fun i => Complex.I * d i) = _
  rw [← Matrix.diagonal_smul]
  congr 1
  funext i
  simp only [Pi.smul_apply, smul_eq_mul, ← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul]

lemma direction_root {α : Module.Dual ℂ H.{u}} {x : L.{u}} (hx : InRootSpace H.{u} α x)
    {i j : Fin 3} (hij : matLie.{u} x i j ≠ 0) :
    α direction.{u} = d i - d j := by
  have h := congrArg (fun z => matLie.{u} z i j) (hx direction.{u})
  simp only [(matLie.{u}).map_lie, map_smul, Matrix.smul_apply, smul_eq_mul,
    direction_mat.{u}, lie_diag] at h
  exact (mul_right_cancel₀ hij h).symm

lemma direction_regular : IsRegular H.{u} direction.{u} := by
  intro α hα ⟨x, hx, hroot⟩
  obtain ⟨i,j,hij⟩ : ∃ i j : Fin 3, matLie.{u} x i j ≠ 0 := by
    by_contra! h
    apply hx
    apply mat_inj.{u}
    rw [map_zero]
    exact Matrix.ext fun i j => h i j
  have hne : i ≠ j := by
    rintro rfl
    apply hα
    ext h
    have hh := congrArg (fun z => matLie.{u} z i i) (hroot h)
    rw [(matLie.{u}).map_lie, eq_diagonal (h_mat_diag.{u} h), lie_diag, sub_self, zero_mul,
      map_smul, Matrix.smul_apply, smul_eq_mul] at hh
    exact (mul_eq_zero.mp hh.symm).resolve_right hij
  rw [direction_root.{u} hroot hij]
  fin_cases i <;> fin_cases j <;> first | contradiction | norm_num [d, Complex.sub_re]


def E (i j : Fin 3) : Mat := Matrix.single i j 1

def root (i j : Fin 3) (hij : i ≠ j) : L.{u} :=
  (slEquiv.{u}).symm ⟨E i j, Matrix.trace_single_eq_of_ne i j 1 hij⟩

lemma root_mat (i j : Fin 3) (hij : i ≠ j) : matLie.{u} (root.{u} i j hij) = E i j := by
  exact congrArg Subtype.val ((slEquiv.{u}).apply_symm_apply ⟨E i j, Matrix.trace_single_eq_of_ne i j 1 hij⟩)

def coord (i j : Fin 3) : L.{u} →ₗ[ℂ] ℂ where
  toFun x := matLie.{u} x i j
  map_add' x y := by rw [map_add]; rfl
  map_smul' a x := by rw [map_smul]; rfl

def wt (i j : Fin 3) : Module.Dual ℂ H.{u} :=
  ((coord.{u} i i) - (coord.{u} j j)).comp (H.{u}).incl.toLinearMap

lemma wt_apply (i j : Fin 3) (h : H.{u}) : wt.{u} i j h = matLie.{u} (h : L.{u}) i i - matLie.{u} (h : L.{u}) j j := rfl

lemma root_space (i j : Fin 3) (hij : i ≠ j) : InRootSpace H.{u} (wt.{u} i j) (root.{u} i j hij) := by
  intro h
  apply mat_inj.{u}
  simp only [(matLie.{u}).map_lie, map_smul, root_mat.{u}, wt_apply.{u}]
  rw [eq_diagonal (h_mat_diag.{u} h)]
  ext k l
  simp only [lie_diag, Matrix.diag_diagonal, Matrix.smul_apply, smul_eq_mul]
  by_cases hk : i = k <;> by_cases hl : j = l <;> simp [E, Matrix.single, hk, hl]

lemma d_re_lt {i j : Fin 3} : (d i - d j).re < 0 ↔ j < i := by
  fin_cases i <;> fin_cases j <;> norm_num [d, Complex.sub_re] <;> decide

lemma pos_entry {x : L.{u}} (hx : x ∈ positiveRootVectors H.{u} direction.{u})
    {i j : Fin 3} (hij : matLie.{u} x i j ≠ 0) : i < j := by
  obtain ⟨α, hα, hx⟩ := hx
  rw [direction_root.{u} hx hij] at hα
  apply d_re_lt.mp
  rw [show d j - d i = -(d i - d j) by abel, Complex.neg_re]
  linarith

lemma neg_entry {x : L.{u}} (hx : x ∈ positiveRootVectors H.{u} (-direction.{u}))
    {i j : Fin 3} (hij : matLie.{u} x i j ≠ 0) : j < i := by
  obtain ⟨α, hα, hx⟩ := hx
  rw [map_neg, direction_root.{u} hx hij, Complex.neg_re] at hα
  exact d_re_lt.mp (by linarith)

lemma root_neg (i j : Fin 3) (hij : j < i) :
    root.{u} i j (ne_of_gt hij) ∈ positiveRootVectors H.{u} (-direction.{u}) := by
  refine ⟨wt.{u} i j, ?_, root_space.{u} i j (ne_of_gt hij)⟩
  rw [map_neg, wt_apply.{u}, direction_mat.{u}, Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq,
    Complex.neg_re]
  exact neg_pos.mpr (d_re_lt.mpr hij)

def e : Fin 3 → L.{u} := ![root.{u} 2 1 (by decide), root.{u} 1 0 (by decide), root.{u} 2 0 (by decide)]

lemma e_mat :
    matLie.{u} (e.{u} 0) = E 2 1 ∧ matLie.{u} (e.{u} 1) = E 1 0 ∧ matLie.{u} (e.{u} 2) = E 2 0 :=
  ⟨root_mat.{u} 2 1 (by decide), root_mat.{u} 1 0 (by decide), root_mat.{u} 2 0 (by decide)⟩

lemma e_neg (i : Fin 3) : e.{u} i ∈ positiveRootVectors H.{u} (-direction.{u}) := by
  fin_cases i
  · exact root_neg.{u} 2 1 (by decide)
  · exact root_neg.{u} 1 0 (by decide)
  · exact root_neg.{u} 2 0 (by decide)

lemma e_lin : LinearIndependent ℂ e.{u} := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have hm := congrArg matLie.{u} hg
  simp only [map_sum, map_smul, map_zero, Fin.sum_univ_three, (e_mat.{u}).1, (e_mat.{u}).2.1, (e_mat.{u}).2.2] at hm
  fin_cases i
  · have z := congrArg (fun A : Mat => A 2 1) hm
    simpa [E, Matrix.single, (e_mat.{u}).1, (e_mat.{u}).2.1, (e_mat.{u}).2.2] using z
  · have z := congrArg (fun A : Mat => A 1 0) hm
    simpa [E, Matrix.single, (e_mat.{u}).1, (e_mat.{u}).2.1, (e_mat.{u}).2.2] using z
  · have z := congrArg (fun A : Mat => A 2 0) hm
    simpa [E, Matrix.single, (e_mat.{u}).1, (e_mat.{u}).2.1, (e_mat.{u}).2.2] using z

lemma e_span : Submodule.span ℂ (Set.range e.{u}) =
    Submodule.span ℂ (positiveRootVectors H.{u} (-direction.{u})) := by
  refine le_antisymm (Submodule.span_mono (Set.range_subset_iff.mpr e_neg.{u})) ?_
  apply Submodule.span_le.mpr
  intro x hx
  have zero_entry (i j : Fin 3) (h : ¬j < i) : matLie.{u} x i j = 0 :=
    by_contra fun hn => h (neg_entry.{u} hx hn)
  have heq : x = matLie.{u} x 2 1 • e.{u} 0 + matLie.{u} x 1 0 • e.{u} 1 + matLie.{u} x 2 0 • e.{u} 2 := by
    apply mat_inj.{u}
    simp only [map_add, map_smul, (e_mat.{u}).1, (e_mat.{u}).2.1, (e_mat.{u}).2.2]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [E, Matrix.single, zero_entry]
  rw [heq]
  exact Submodule.add_mem _ (Submodule.add_mem _
    (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self _)))
    (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self _))))
    (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self _)))

lemma invol_mat (x : L.{u}) :
    matLie.{u} ((decomp.{u}).involution.toLinearEquiv.toLinearMap.baseChange ℂ x) = th (matLie.{u} x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp [th_zero]
  | tmul a x =>
    rw [LinearMap.baseChange_tmul, matLie_tmul.{u}, matLie_tmul.{u}, th_smul]
    rfl
  | add x y hx hy => simp [th_add, hx, hy]

lemma th_E (i j : Fin 3) : th (E i j) = (sig i * sig j) • E i j := by
  ext k l
  rw [th_apply, Matrix.smul_apply, smul_eq_mul]
  by_cases hk : i = k <;> by_cases hl : j = l <;> simp [E, Matrix.single, hk, hl]

lemma e_signed :
    ((decomp.{u}).involution.toLinearEquiv.toLinearMap.baseChange ℂ (e.{u} 0) = -e.{u} 0) ∧
    ((decomp.{u}).involution.toLinearEquiv.toLinearMap.baseChange ℂ (e.{u} 1) = -e.{u} 1) ∧
    ((decomp.{u}).involution.toLinearEquiv.toLinearMap.baseChange ℂ (e.{u} 2) ≠ -e.{u} 2) := by
  refine ⟨mat_inj.{u} ?_, mat_inj.{u} ?_, ?_⟩
  · simp [invol_mat.{u}, map_neg, (e_mat.{u}).1, th_E, sig]
  · simp [invol_mat.{u}, map_neg, (e_mat.{u}).2.1, th_E, sig]
  · intro h
    have q := congrArg (fun x => matLie.{u} x 2 0) h
    simp only [invol_mat.{u}, map_neg, (e_mat.{u}).2.2, th_E] at q
    have hone : (1 : ℂ) = -1 := by
      simpa [sig, Matrix.smul_apply, E, Matrix.single] using q
    norm_num at hone

def weight : Module.Dual ℂ H.{u} := (coord.{u} 0 0).comp (H.{u}).incl.toLinearMap

abbrev U := Enveloping L.{u}
abbrev V := Fin 3 → ℂ
abbrev M := Verma H.{u} direction.{u} weight.{u}

def rep : U.{u} →ₐ[ℂ] Mat := UniversalEnvelopingAlgebra.lift ℂ matLie.{u}

lemma rep_ι (x : L.{u}) : rep.{u} (UniversalEnvelopingAlgebra.ι ℂ x) = matLie.{u} x :=
  UniversalEnvelopingAlgebra.lift_ι_apply ℂ matLie.{u} x

def endRep : U.{u} →ₐ[ℂ] Module.End ℂ V := Matrix.toLinAlgEquiv'.toAlgHom.comp rep.{u}

local instance : Module U.{u} V := Module.compHom V (endRep.{u}).toRingHom

lemma action (u : U.{u}) (v : V) : u • v = endRep.{u} u v := rfl

local instance : IsScalarTower ℂ U.{u} V := IsScalarTower.of_algebraMap_smul fun a v => by
  rw [action.{u}, AlgHom.commutes]
  rfl

lemma rep_surj : Function.Surjective rep.{u} := by
  have h i j : ∃ u : U.{u}, rep.{u} u = E i j := by
    by_cases hij : i = j
    · subst j
      let k : Fin 3 := if i = 0 then 1 else 0
      have hk : i ≠ k := by
        intro hh
        by_cases hi : i = 0
        · simp [k, hi] at hh
        · exact hi (by simpa [k, hi] using hh)
      refine ⟨UniversalEnvelopingAlgebra.ι ℂ (root.{u} i k hk) *
        UniversalEnvelopingAlgebra.ι ℂ (root.{u} k i hk.symm), ?_⟩
      rw [map_mul, rep_ι.{u}, rep_ι.{u}, root_mat.{u}, root_mat.{u}]
      simp [E]
    · exact ⟨UniversalEnvelopingAlgebra.ι ℂ (root.{u} i j hij), (rep_ι.{u} _).trans (root_mat.{u} ..)⟩
  choose u hu using h
  intro A
  refine ⟨∑ i : Fin 3, ∑ j : Fin 3, A i j • u i j, ?_⟩
  simp only [map_sum, map_smul, hu, E, Matrix.smul_single, smul_eq_mul, mul_one]
  exact Matrix.sum_sum_single A

lemma orbit_surj (x : V) (hx : x ≠ 0) :
    Function.Surjective (LinearMap.toSpanSingleton U.{u} V x) := by
  obtain ⟨j,hj⟩ : ∃ j : Fin 3, x j ≠ 0 := by
    by_contra! h
    exact hx (funext h)
  intro y
  let f : Module.End ℂ V := (LinearMap.proj j).smulRight ((x j)⁻¹ • y)
  obtain ⟨u, hu⟩ := rep_surj.{u} (Matrix.toLinAlgEquiv'.symm f)
  refine ⟨u, ?_⟩
  change u • x = y
  rw [action.{u}]
  change Matrix.toLinAlgEquiv' (rep.{u} u) x = y
  rw [hu, AlgEquiv.apply_symm_apply]
  change x j • ((x j)⁻¹ • y) = y
  rw [smul_smul, mul_inv_cancel₀ hj, one_smul]

local instance : IsSimpleModule U.{u} V :=
  isSimpleModule_iff_toSpanSingleton_surjective.mpr ⟨inferInstance, orbit_surj.{u}⟩

def vTop : V := Pi.single 0 1

lemma vTop_ne : vTop ≠ 0 := by
  intro h
  have q := congrArg (fun v : V => v 0) h
  simpa [vTop] using q

def topMap : U.{u} →ₗ[U.{u}] V := LinearMap.toSpanSingleton U.{u} V vTop

lemma topMap_col (u : U.{u}) : topMap.{u} u = (rep.{u} u).col 0 := by
  change u • vTop = _
  rw [action.{u}]
  change Matrix.toLinAlgEquiv' (rep.{u} u) vTop = _
  rw [Matrix.toLinAlgEquiv'_apply, vTop, Matrix.mulVec_single_one]

lemma relations_ker : vermaRelations H.{u} direction.{u} weight.{u} ≤ LinearMap.ker topMap.{u} := by
  apply Submodule.span_le.mpr
  rintro _ (⟨x, hx, rfl⟩ | ⟨h, rfl⟩)
  · change topMap.{u} (UniversalEnvelopingAlgebra.ι ℂ x) = 0
    rw [topMap_col.{u}, rep_ι.{u}]
    ext i
    exact by_contra fun hi => (Fin.not_lt_zero i) (pos_entry.{u} hx hi)
  · change topMap.{u} (UniversalEnvelopingAlgebra.ι ℂ (h : L.{u}) - algebraMap ℂ U.{u} (weight.{u} h)) = 0
    rw [map_sub, topMap_col.{u}, rep_ι.{u}]
    have hscal : topMap.{u} (algebraMap ℂ U.{u} (weight.{u} h)) = (weight.{u} h) • vTop := by
      change algebraMap ℂ U.{u} (weight.{u} h) • vTop = _
      exact algebraMap_smul U.{u} (weight.{u} h) vTop
    rw [hscal, sub_eq_zero]
    ext i
    by_cases hi : i = 0
    · subst i
      simp [vTop, weight, coord]
    · simp [Matrix.col_apply, vTop, Pi.single_eq_of_ne hi, h_mat_diag.{u} h i 0 hi]

def vermaMap : M.{u} →ₗ[U.{u}] V :=
  (vermaRelations H.{u} direction.{u} weight.{u}).liftQ topMap.{u} relations_ker.{u}

lemma vermaMap_mk (u : U.{u}) : vermaMap.{u} (Submodule.Quotient.mk u) = topMap.{u} u := rfl

lemma vermaMap_surj : Function.Surjective vermaMap.{u} := by
  intro v
  obtain ⟨u, hu⟩ := orbit_surj.{u} vTop vTop_ne v
  exact ⟨Submodule.Quotient.mk u, hu⟩

def N : Submodule U.{u} M.{u} := LinearMap.ker vermaMap.{u}

lemma N_maximal : IsCoatom N.{u} := LinearMap.isCoatom_ker_of_surjective vermaMap_surj.{u}

lemma N_finite : FiniteDimensional ℂ (M.{u} ⧸ N.{u}) := by
  let f := (N.{u}).liftQ vermaMap.{u} le_rfl
  have hf : Function.Injective f := LinearMap.ker_eq_bot.mp
    (Submodule.ker_liftQ_eq_bot _ _ _ le_rfl)
  exact FiniteDimensional.of_injective (f.restrictScalars ℂ) hf

def m₁ : Fin 3 → ℕ := ![1,1,0]
def m₂ : Fin 3 → ℕ := ![0,0,1]

def witness : (Fin 3 → ℕ) →₀ ℂ := Finsupp.single m₁ 1 + Finsupp.single m₂ (-1)

lemma witness_sum {W : Type*} [AddCommGroup W] [Module ℂ W] (f : (Fin 3 → ℕ) → W) :
    witness.sum (fun m a => a • f m) = f m₁ - f m₂ := by
  have hz (m : Fin 3 → ℕ) : (0 : ℂ) • f m = 0 := zero_smul _ _
  have ha (m : Fin 3 → ℕ) (a b : ℂ) : (a + b) • f m = a • f m + b • f m := add_smul _ _ _
  rw [witness, Finsupp.sum_add_index' hz ha]
  simp only [Finsupp.sum_single_index, zero_smul, one_smul, neg_smul, sub_eq_add_neg]

lemma pbw_rep₁ : rep.{u} (pbwMonomial e.{u} m₁) = E 2 0 := by
  let ι := UniversalEnvelopingAlgebra.ι ℂ (L := L.{u})
  change rep.{u} (ι (e.{u} 0) ^ 1 * (ι (e.{u} 1) ^ 1 * (ι (e.{u} 2) ^ 0 * 1))) = _
  simp only [ι, pow_one, pow_zero, one_mul, map_mul, rep_ι.{u}, (e_mat.{u}).1, (e_mat.{u}).2.1, E,
    Matrix.single_mul_single_same, mul_one]

lemma pbw_rep₂ : rep.{u} (pbwMonomial e.{u} m₂) = E 2 0 := by
  let ι := UniversalEnvelopingAlgebra.ι ℂ (L := L.{u})
  change rep.{u} (ι (e.{u} 0) ^ 0 * (ι (e.{u} 1) ^ 0 * (ι (e.{u} 2) ^ 1 * 1))) = _
  simp only [ι, pow_one, pow_zero, one_mul, mul_one, rep_ι.{u}, (e_mat.{u}).2.2]

lemma degree₁ : noncompactDegree decomp.{u} e.{u} m₁ = 2 := by
  classical
  simp [noncompactDegree, Fin.sum_univ_three, (e_signed.{u}).1, (e_signed.{u}).2.1, (e_signed.{u}).2.2, m₁]

lemma degree₂ : noncompactDegree decomp.{u} e.{u} m₂ = 0 := by
  classical
  simp [noncompactDegree, Fin.sum_univ_three, (e_signed.{u}).1, (e_signed.{u}).2.1, (e_signed.{u}).2.2, m₂]

lemma witness_mem :
    witness.sum (fun m a => (a • Submodule.Quotient.mk (pbwMonomial e.{u} m) : M.{u})) ∈ N.{u} := by
  rw [witness_sum]
  change vermaMap.{u} _ = 0
  rw [map_sub, vermaMap_mk.{u}, vermaMap_mk.{u}, topMap_col.{u}, topMap_col.{u}, pbw_rep₁.{u}, pbw_rep₂.{u}, sub_self]

lemma witness_scaled :
    witness.sum (fun m a => ((a * (2 : ℂ) ^ noncompactDegree decomp.{u} e.{u} m) •
      Submodule.Quotient.mk (pbwMonomial e.{u} m) : M.{u})) ∉ N.{u} := by
  simp only [mul_smul]
  rw [witness_sum]
  change vermaMap.{u} _ ≠ 0
  rw [map_sub, degree₁.{u}, degree₂.{u}, pow_zero, one_smul]
  change ((vermaMap.{u}).restrictScalars ℂ) ((2 : ℂ)^2 • Submodule.Quotient.mk (pbwMonomial e.{u} m₁)) -
    vermaMap.{u} (Submodule.Quotient.mk (pbwMonomial e.{u} m₂)) ≠ 0
  rw [map_smul]
  change (2 : ℂ)^2 • vermaMap.{u} (Submodule.Quotient.mk (pbwMonomial e.{u} m₁)) -
    vermaMap.{u} (Submodule.Quotient.mk (pbwMonomial e.{u} m₂)) ≠ 0
  rw [vermaMap_mk.{u}, vermaMap_mk.{u}, topMap_col.{u}, topMap_col.{u}, pbw_rep₁.{u}, pbw_rep₂.{u}]
  intro h
  have h2 := congrArg (fun v : V => v 2) h
  norm_num [E, Matrix.col, Matrix.single] at h2

set_option maxHeartbeats 800000 in
theorem counterexample : ¬ (type_of% @OMA.S_mo_204339.main.{u}) := by
  intro h
  apply witness_scaled.{u}
  simpa using (@h G.{u} _ _ _ _ decomp.{u} hCompact.{u} _ _ direction.{u} direction_regular.{u} weight.{u} N.{u} N_maximal.{u}
    N_finite.{u} 3 e.{u} e_lin.{u} e_span.{u} e_neg.{u} 2 (by norm_num) witness witness_mem.{u})

end
end OMA.Counter204339

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_204339.main) :=
  OMA.Counter204339.counterexample
