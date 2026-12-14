import OMAStatements.S_mo_412180
import Mathlib

open OMA.S_mo_412180
open scoped BigOperators

namespace OrbitClosureProof

private theorem poly_zero (p : Polynomial ℂ)
    (h : ∀ t : ℂ, t ≠ 0 → p.eval t = 0) : p = 0 := by
  apply Polynomial.eq_zero_of_infinite_isRoot
  apply (Set.finite_singleton (0 : ℂ)).infinite_compl.mono
  intro t ht
  exact h t (by simpa using ht)

private noncomputable def line {n : ℕ} (u : Fin n → ℂ) :
    MvPolynomial (Fin n) ℂ →+* Polynomial ℂ :=
  MvPolynomial.eval₂Hom Polynomial.C (fun i => Polynomial.C (u i) * Polynomial.X)

private theorem line_eval {n : ℕ} (u : Fin n → ℂ)
    (f : MvPolynomial (Fin n) ℂ) (t : ℂ) :
    (line u f).eval t = MvPolynomial.eval (t • u) f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [line, MvPolynomial.eval₂Hom_C]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    have hx : line u (MvPolynomial.X i) = Polynomial.C (u i) * Polynomial.X := by
      simp [line, MvPolynomial.eval₂Hom_X']
    rw [map_mul, Polynomial.eval_mul, hp, hx]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, map_mul,
      MvPolynomial.eval_X, Pi.smul_apply, smul_eq_mul]
    ring

private theorem diff_add {n : ℕ} (p q : MvPolynomial (Fin n) ℂ) (u : Fin n → ℂ) :
    diffAtZero (p + q) u = diffAtZero p u + diffAtZero q u := by
  simp [diffAtZero, mul_add, Finset.sum_add_distrib]

private theorem line_derivative {n : ℕ} (u : Fin n → ℂ)
    (f : MvPolynomial (Fin n) ℂ) :
    (line u f).derivative.eval 0 = diffAtZero f u := by
  classical
  induction f using MvPolynomial.induction_on with
  | C a => simp [line, MvPolynomial.eval₂Hom_C, diffAtZero]
  | add p q hp hq => simp [hp, hq, diff_add]
  | mul_X p i hp =>
    have hx : line u (MvPolynomial.X i) = Polynomial.C (u i) * Polynomial.X := by
      simp [line, MvPolynomial.eval₂Hom_X']
    rw [map_mul, Polynomial.derivative_mul, hx]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, mul_zero, zero_mul, zero_add, Polynomial.derivative_mul,
      Polynomial.derivative_C, Polynomial.derivative_X, mul_one]
    rw [line_eval]
    simp only [zero_smul, diffAtZero, MvPolynomial.pderiv_mul, map_add, map_mul,
      MvPolynomial.eval_X, Pi.zero_apply, MvPolynomial.pderiv_X]
    simp [Pi.single_apply, apply_ite] <;> ring

private def tangentModule {n : ℕ} (S : Set (Fin n → ℂ)) :
    Submodule ℂ (Fin n → ℂ) where
  carrier := tangentSpaceAtZero S
  zero_mem' := by
    intro f hf
    simp [diffAtZero]
  add_mem' := by
    intro a b ha hb f hf
    simpa [diffAtZero, add_mul, Finset.sum_add_distrib]
      using congrArg₂ (· + ·) (ha f hf) (hb f hf)
  smul_mem' := by
    intro c a ha f hf
    simpa [diffAtZero, Finset.mul_sum, mul_assoc] using congrArg (c * ·) (ha f hf)

private theorem scaled_tangent {n : ℕ} {H : Type}
    (ρ : H → Matrix (Fin n) (Fin n) ℂ) (v : Fin n → ℂ) (h : H)
    (f : MvPolynomial (Fin n) ℂ) (hf : f ∈ vanishingIdeal (scaledOrbit ρ v)) :
    MvPolynomial.eval 0 f = 0 ∧ diffAtZero f ((ρ h).mulVec v) = 0 := by
  let u := (ρ h).mulVec v
  have hp : line u f = 0 := poly_zero _ fun t ht => by
    rw [line_eval]
    exact hf _ ⟨t, h, ht, rfl⟩
  constructor
  · simpa [line_eval] using congrArg (Polynomial.eval (0 : ℂ)) hp
  · simpa [line_derivative] using
      congrArg (fun p : Polynomial ℂ => p.derivative.eval 0) hp

private theorem tangent_full {n : ℕ} {H : Type}
    (ρ : H → Matrix (Fin n) (Fin n) ℂ)
    (he : ∃ e, ρ e = 1)
    (hm : ∀ a b, ∃ c, ρ a * ρ b = ρ c)
    (hi : IsIrrep ρ) (v : Fin n → ℂ) (hv : v ≠ 0) :
    tangentSpaceAtZero (scaledOrbit ρ v) = Set.univ := by
  let W := Submodule.span ℂ (Set.range fun h => (ρ h).mulVec v)
  have hw : ∀ h w, w ∈ W → (ρ h).mulVec w ∈ W := by
    intro h w hw
    induction hw using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨b, rfl⟩ := hx
      obtain ⟨c, hc⟩ := hm h b
      rw [Matrix.mulVec_mulVec, hc]
      exact Submodule.subset_span ⟨c, rfl⟩
    | zero => simp
    | add x y _ _ hx hy => simpa [Matrix.mulVec_add] using W.add_mem hx hy
    | smul a x _ hx => simpa [Matrix.mulVec_smul] using W.smul_mem a hx
  obtain ⟨e, he⟩ := he
  have hvw : v ∈ W := Submodule.subset_span ⟨e, by simp [he]⟩
  have htop : W = ⊤ := (hi W hw).resolve_left fun h => hv (by simpa [h] using hvw)
  have hle : W ≤ tangentModule (scaledOrbit ρ v) :=
    Submodule.span_le.mpr (by rintro _ ⟨h, rfl⟩ f hf; exact (scaled_tangent ρ v h f hf).2)
  exact Set.eq_univ_of_forall fun w => hle (by simp [htop])

private theorem single_sum {n : ℕ} (w : Fin n → ℂ) :
    (∑ i : Fin n, w i • Pi.single i (1 : ℂ)) = w := by
  classical
  funext j
  simp [Pi.single_apply, mul_ite]

private theorem diff_linear {n : ℕ} (l : (Fin n → ℂ) →ₗ[ℂ] ℂ) :
    ∃ f : MvPolynomial (Fin n) ℂ, ∀ w, MvPolynomial.eval w f = l w ∧
      diffAtZero f w = l w := by
  classical
  let f := ∑ i : Fin n, MvPolynomial.C (l (Pi.single i 1)) * MvPolynomial.X i
  have hev (w : Fin n → ℂ) : MvPolynomial.eval w f = l w := by
    conv_rhs => rw [← single_sum w, map_sum]
    simp [f, mul_comm, smul_eq_mul]
  refine ⟨f, fun w => ⟨hev w, ?_⟩⟩
  rw [← line_derivative]
  have hp : line w f = Polynomial.C (l w) * Polynomial.X := by
    apply sub_eq_zero.mp
    apply poly_zero
    intro t ht
    simp [line_eval, hev, smul_eq_mul] <;> ring
  simp [hp, Polynomial.derivative_mul]

private theorem tangent_submodule {n : ℕ} (W : Submodule ℂ (Fin n → ℂ)) :
    tangentSpaceAtZero (W : Set (Fin n → ℂ)) = W := by
  ext w
  constructor
  · intro hw
    by_contra hn
    have hq : W.mkQ w ≠ 0 := by simpa using hn
    obtain ⟨l, hl⟩ := Module.Projective.exists_dual_ne_zero ℂ hq
    obtain ⟨f, hf⟩ := diff_linear (l.comp W.mkQ)
    have hfw : f ∈ vanishingIdeal (W : Set (Fin n → ℂ)) := by
      intro x hx
      rw [(hf x).1]
      simp [show W.mkQ x = 0 by simpa using hx]
    exact hl (by simpa only [(hf w).2, LinearMap.comp_apply] using hw f hfw)
  · intro hw f hf
    have hp : line w f = 0 := poly_zero _ fun t _ => by
      rw [line_eval]
      exact hf _ (W.smul_mem t hw)
    rw [← line_derivative, hp]
    simp

private theorem scale_zero {n : ℕ} {H : Type}
    (ρ : H → Matrix (Fin n) (Fin n) ℂ) (e : H) :
    scaledOrbit ρ 0 = ((⊥ : Submodule ℂ (Fin n → ℂ)) : Set (Fin n → ℂ)) := by
  ext x
  constructor
  · rintro ⟨t, h, ht, rfl⟩
    simp
  · intro hx
    have : x = 0 := by simpa using hx
    exact ⟨1, e, one_ne_zero, by simp [this]⟩

private abbrev V₂ := Fin 2 → ℂ

private theorem q_apply (v : V₂) :
    (q8Mat 0).mulVec v = v ∧
    (q8Mat 2).mulVec v = ![Complex.I * v 0, -(Complex.I * v 1)] ∧
    (q8Mat 4).mulVec v = ![v 1, -v 0] ∧
    (q8Mat 6).mulVec v = ![Complex.I * v 1, Complex.I * v 0] := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> funext i <;>
    fin_cases i <;> simp [q8Mat, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private theorem q_top (W : Submodule ℂ V₂) (v : V₂) (hv : v ≠ 0)
    (h : ∀ k : Fin 8, (q8Mat k).mulVec v ∈ W) : W = ⊤ := by
  obtain ⟨h0, h2, h4, h6⟩ := q_apply v
  have hvw := h 0
  rw [h0] at hvw
  have hvd := h 2
  rw [h2] at hvd
  have hvs := h 4
  rw [h4] at hvs
  have hvsd := h 6
  rw [h6] at hvsd
  have split (a b : ℂ) (ha : ![a,b] ∈ W)
      (hd : ![Complex.I * a, -(Complex.I * b)] ∈ W) :
      ![a,0] ∈ W ∧ ![0,b] ∈ W := by
    have h' : ![a,-b] ∈ W := by
      convert W.smul_mem Complex.I⁻¹ hd using 1
      funext i
      fin_cases i <;> simp [← mul_assoc, Complex.I_ne_zero, mul_neg]
    constructor
    · convert W.smul_mem (2 : ℂ)⁻¹ (W.add_mem ha h') using 1
      funext i
      fin_cases i <;> simp <;> ring
    · convert W.smul_mem (2 : ℂ)⁻¹ (W.sub_mem ha h') using 1
      funext i
      fin_cases i <;> simp <;> ring
  have sv : ![v 0, v 1] = v := by
    funext i
    fin_cases i <;> simp
  obtain ⟨ha, hb⟩ := split _ _ (by rwa [sv]) hvd
  obtain ⟨hc, hd⟩ := split _ _ hvs (by simpa using hvsd)
  have he (a : ℂ) (hne : a ≠ 0) (h₁ : ![a,0] ∈ W) (h₂ : ![0,-a] ∈ W) :
      ![(1 : ℂ),0] ∈ W ∧ ![(0 : ℂ),1] ∈ W := by
    constructor
    · convert W.smul_mem a⁻¹ h₁ using 1
      funext i
      fin_cases i <;> simp [hne]
    · convert W.smul_mem (-a)⁻¹ h₂ using 1
      funext i
      fin_cases i <;> simp [hne]
  have ⟨e0,e1⟩ : ![(1 : ℂ),0] ∈ W ∧ ![(0 : ℂ),1] ∈ W := by
    by_cases hz : v 0 = 0
    · have hne : v 1 ≠ 0 := by
        intro h1
        apply hv
        rw [← sv, hz, h1]
        funext i
        fin_cases i <;> simp
      apply he _ hne hc
      convert W.neg_mem hb using 1
      funext i
      fin_cases i <;> simp
    · exact he _ hz ha hd
  apply top_unique
  intro w _
  convert W.add_mem (W.smul_mem (w 0) e0) (W.smul_mem (w 1) e1) using 1
  funext i
  fin_cases i <;> simp

private theorem submodule_nonzero {n : ℕ} (W : Submodule ℂ (Fin n → ℂ))
    (h : W ≠ ⊥) : ∃ v ∈ W, v ≠ 0 := by
  by_contra! hz
  exact h (le_antisymm (fun v hv => by simpa using hz v hv) bot_le)

private theorem q_irrep : IsIrrep q8Mat := by
  intro W h
  by_cases hw : W = ⊥
  · exact Or.inl hw
  · obtain ⟨v, hvm, hv⟩ := submodule_nonzero W hw
    exact Or.inr (q_top W v hv fun k => h k v hvm)

private theorem q_equation (v : V₂) :
    ∃ f ∈ vanishingIdeal (scaledOrbit q8Mat v), f ≠ 0 := by
  classical
  let L (u : V₂) : MvPolynomial (Fin 2) ℂ :=
    if u 0 = 0 then MvPolynomial.X 0
    else MvPolynomial.C (u 1) * MvPolynomial.X 0 -
      MvPolynomial.C (u 0) * MvPolynomial.X 1
  have hL (u : V₂) : L u ≠ 0 := by
    intro hz
    have hh := congrArg (MvPolynomial.eval ![(0 : ℂ),1]) hz
    by_cases he : u 0 = 0
    · simp [L, he, MvPolynomial.X_ne_zero] at hz
    · simp [L, he] at hh
  refine ⟨∏ k : Fin 8, L ((q8Mat k).mulVec v), ?_, ?_⟩
  · rintro _ ⟨t, k, ht, rfl⟩
    change MvPolynomial.eval _ _ = 0
    rw [map_prod]
    apply Finset.prod_eq_zero (Finset.mem_univ k)
    dsimp [L]
    split <;> simp_all <;> ring
  · exact Finset.prod_ne_zero_iff.mpr fun k _ => hL _
open Matrix

private abbrev V₈ := Fin 8 → ℂ
private abbrev M₃ := Matrix (Fin 3) (Fin 3) ℂ

private def matL : V₈ →ₗ[ℂ] M₃ where
  toFun := sl3Mat
  map_add' x y := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [sl3Mat] <;> ring
  map_smul' c x := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [sl3Mat] <;> ring

private def coordL : M₃ →ₗ[ℂ] V₈ where
  toFun := sl3Coords
  map_add' x y := by
    funext i
    fin_cases i <;> simp [sl3Coords]
  map_smul' c x := by
    funext i
    fin_cases i <;> simp [sl3Coords]

private theorem mat_trace (x : V₈) : (matL x).trace = 0 := by
  simp [matL, sl3Mat, Matrix.trace, Fin.sum_univ_three]

private theorem coord_mat (x : V₈) : coordL (matL x) = x := by
  funext i
  fin_cases i <;> simp [coordL, matL, sl3Coords, sl3Mat]

private theorem mat_coord (A : M₃) (h : A.trace = 0) : matL (coordL A) = A := by
  have hh : A 0 0 + A 1 1 + A 2 2 = 0 := by
    simpa [Matrix.trace, Fin.sum_univ_three, add_assoc] using h
  ext i j
  fin_cases i <;> fin_cases j <;> simp [matL, coordL, sl3Mat, sl3Coords]
  linear_combination -hh

private theorem mat_inj : Function.Injective matL := fun _ _ h => by
  simpa only [coord_mat] using congrArg coordL h

private theorem conj_trace (g : SL3) (A : M₃) :
    (g.1.1 * A * g.1.2).trace = A.trace := by
  rw [Matrix.trace_mul_comm, ← mul_assoc, g.2.2.2, one_mul]

private theorem ad_apply (g : SL3) (x : V₈) :
    (sl3AdMat g).mulVec x = coordL (g.1.1 * matL x * g.1.2) := by
  let L : V₈ →ₗ[ℂ] V₈ := {
    toFun := fun y => coordL (g.1.1 * matL y * g.1.2)
    map_add' := by simp [Matrix.mul_add, Matrix.add_mul]
    map_smul' := by simp [Matrix.mul_smul, Matrix.smul_mul] }
  have hL : L x = ∑ j : Fin 8, x j • L (Pi.single j 1) := by
    conv_lhs => rw [← single_sum x, map_sum]
    simp
  change _ = L x
  rw [hL]
  funext i
  simp [Matrix.mulVec, dotProduct, sl3AdMat, L, coordL, matL, mul_comm]

private theorem adj_mat (g : SL3) (x : V₈) :
    matL ((sl3AdMat g).mulVec x) = g.1.1 * matL x * g.1.2 := by
  rw [ad_apply, mat_coord]
  rw [conj_trace, mat_trace]

private theorem sl_id : ∃ e : SL3, sl3AdMat e = 1 := by
  let e : SL3 := ⟨(1,1), by simp⟩
  refine ⟨e, Matrix.mulVec_injective ?_⟩
  funext x
  rw [Matrix.one_mulVec, ad_apply]
  simpa [e, one_mul, mul_one] using coord_mat x

private theorem sl_mul (g h : SL3) : ∃ k : SL3, sl3AdMat g * sl3AdMat h = sl3AdMat k := by
  let k : SL3 := ⟨(g.1.1 * h.1.1, h.1.2 * g.1.2), by
    refine ⟨by rw [Matrix.det_mul, g.2.1, h.2.1, mul_one], ?_, ?_⟩
    · change (g.1.1 * h.1.1) * (h.1.2 * g.1.2) = 1
      rw [mul_assoc, ← mul_assoc h.1.1, h.2.2.1, one_mul, g.2.2.1]
    · change (h.1.2 * g.1.2) * (g.1.1 * h.1.1) = 1
      rw [mul_assoc, ← mul_assoc g.1.2, g.2.2.2, one_mul, h.2.2.2]⟩
  refine ⟨k, Matrix.mulVec_injective ?_⟩
  funext x
  rw [← Matrix.mulVec_mulVec, ad_apply, adj_mat, ad_apply]
  simp [k, mul_assoc]

private def E (i j : Fin 3) : M₃ := Matrix.single i j 1

private def B (i j : Fin 3) (A : M₃) : M₃ := E i j * A - A * E i j

private def D (i j : Fin 3) : M₃ := E i i - E j j

private theorem comm_trace (A B : M₃) : (A * B - B * A).trace = 0 := by
  rw [Matrix.trace_sub, Matrix.trace_mul_comm A B, sub_self]

private theorem bracket_mem (W : Submodule ℂ V₈)
    (hW : ∀ g w, w ∈ W → (sl3AdMat g).mulVec w ∈ W)
    (x : V₈) (hx : x ∈ W) (i j : Fin 3) (hij : i ≠ j) :
    coordL (B i j (matL x)) ∈ W := by
  let g (c : ℂ) : SL3 :=
    ⟨(Matrix.transvection i j c, Matrix.transvection i j (-c)), by
      refine ⟨Matrix.det_transvection_of_ne i j hij c, ?_, ?_⟩
      · change Matrix.transvection i j c * Matrix.transvection i j (-c) = 1
        rw [Matrix.transvection_mul_transvection_same i j hij, add_neg_cancel, Matrix.transvection_zero]
      · change Matrix.transvection i j (-c) * Matrix.transvection i j c = 1
        rw [Matrix.transvection_mul_transvection_same i j hij, neg_add_cancel, Matrix.transvection_zero]⟩
  have h₁ := hW (g 1) x hx
  have h₂ := hW (g (-1)) x hx
  have h := W.smul_mem (2 : ℂ)⁻¹ (W.sub_mem h₁ h₂)
  rw [ad_apply, ad_apply, ← map_sub, ← map_smul] at h
  convert h using 2
  simp only [B, E, g, Matrix.transvection, neg_neg, ← Matrix.single_neg, Matrix.add_mul,
    Matrix.mul_add, Matrix.neg_mul, Matrix.mul_neg, Matrix.one_mul, Matrix.mul_one]
  ext a b
  simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.neg_apply, smul_eq_mul]
  ring

private theorem B_apply (i j a b : Fin 3) (A : M₃) :
    B i j A a b = (if a = i then A j b else 0) - (if b = j then A a i else 0) := by
  rw [B, E, Matrix.sub_apply]
  congr 1
  · split_ifs with h
    · subst a
      simp [Matrix.single_mul_apply_same]
    · exact Matrix.single_mul_apply_of_ne _ _ _ _ _ h _
  · split_ifs with h
    · subst b
      simp [Matrix.mul_single_apply_same]
    · exact Matrix.mul_single_apply_of_ne _ _ _ _ _ h _

private theorem B_twice (i j : Fin 3) (hij : i ≠ j) (A : M₃) :
    B i j (B i j A) = (-2 * A j i) • E i j := by
  ext a b
  simp only [B_apply, Matrix.smul_apply, smul_eq_mul, E, Matrix.single_apply]
  by_cases ha : a = i <;> by_cases hb : b = j <;>
    simp [ha, hb, eq_comm (a := i) (b := a), eq_comm (a := j) (b := b), hij, Ne.symm hij] <;> ring

private theorem B_reverse (i j : Fin 3) (hij : i ≠ j) :
    B i j (E j i) = D i j := by
  ext a b
  simp only [B_apply, D, E, Matrix.sub_apply, Matrix.single_apply]
  by_cases ha : a = i <;> by_cases hb : b = j <;>
    simp [ha, hb, eq_comm (a := i) (b := a), eq_comm (a := j) (b := b)]

private theorem B_diagonal (i j : Fin 3) (d : Fin 3 → ℂ) :
    B i j (Matrix.diagonal d) = (d j - d i) • E i j := by
  ext a b
  simp only [B_apply, Matrix.diagonal_apply, Matrix.smul_apply, smul_eq_mul,
    E, Matrix.single_apply]
  by_cases ha : a = i <;> by_cases hb : b = j <;>
    simp [ha, hb, eq_comm (a := i) (b := a), eq_comm (a := j) (b := b)]

private theorem d_diag (i j : Fin 3) :
    D i j = Matrix.diagonal
      (fun a => (if a = i then (1 : ℂ) else 0) - if a = j then 1 else 0) := by
  ext a b
  by_cases h : a = b
  · subst b
    simp [D, E, Matrix.single_apply, Matrix.diagonal_apply, eq_comm]
  · have hi : ¬ (i = a ∧ i = b) := fun ⟨h₁,h₂⟩ => h (h₁.symm.trans h₂)
    have hj : ¬ (j = a ∧ j = b) := fun ⟨h₁,h₂⟩ => h (h₁.symm.trans h₂)
    simp [D, E, Matrix.single_apply, Matrix.diagonal_apply, h, hi, hj]

private theorem d_inj (i j : Fin 3) (hij : i ≠ j) :
    Function.Injective
      (fun a : Fin 3 => (if a = i then (1 : ℂ) else 0) - if a = j then 1 else 0) := by
  intro a b h
  dsimp at h
  split_ifs at h <;> norm_num at h
  all_goals omega

private theorem sl_irrep : IsIrrep sl3AdMat := by
  intro W hW
  by_cases hw : W = ⊥
  · exact Or.inl hw
  right
  obtain ⟨v,hv,hv0⟩ := submodule_nonzero W hw
  have closed (A : M₃) (hA : A.trace = 0) (hmem : coordL A ∈ W)
      (i j : Fin 3) (hij : i ≠ j) : coordL (B i j A) ∈ W := by
    have hh := bracket_mem W hW (coordL A) hmem i j hij
    rwa [mat_coord A hA] at hh
  have scale (A : M₃) (c : ℂ) (hc : c ≠ 0)
      (hm : coordL (c • A) ∈ W) : coordL A ∈ W := by
    rw [map_smul] at hm
    simpa [smul_smul, hc] using W.smul_mem c⁻¹ hm
  have first : ∃ i j : Fin 3, i ≠ j ∧ coordL (E i j) ∈ W := by
    let A := matL v
    have ht : A.trace = 0 := mat_trace v
    have hm : coordL A ∈ W := by simpa [A, coord_mat] using hv
    by_cases hoff : ∃ i j : Fin 3, i ≠ j ∧ A j i ≠ 0
    · obtain ⟨i,j,hij,hval⟩ := hoff
      have hh := closed _ (comm_trace (E i j) A) (closed A ht hm i j hij) i j hij
      change coordL (B i j (B i j A)) ∈ W at hh
      rw [B_twice i j hij] at hh
      exact ⟨i,j,hij,scale _ _ (mul_ne_zero (by norm_num) hval) hh⟩
    · push_neg at hoff
      let d : Fin 3 → ℂ := fun i => A i i
      have hd : A = Matrix.diagonal d := by
        ext a b
        by_cases hab : a = b
        · subst b
          simp [d]
        · simpa [Matrix.diagonal_apply, hab] using hoff b a (Ne.symm hab)
      have hdiff : ∃ i j, d j - d i ≠ 0 := by
        by_contra! hh
        have h₁ := sub_eq_zero.mp (hh 0 1)
        have h₂ := sub_eq_zero.mp (hh 0 2)
        have hz : d 0 = 0 := by
          rw [hd] at ht
          simp [Matrix.trace, Fin.sum_univ_three, h₁, h₂] at ht
          linear_combination ht / 3
        apply hv0
        apply mat_inj
        change A = matL 0
        rw [map_zero, hd]
        ext a b
        fin_cases a <;> fin_cases b <;> simp [Matrix.diagonal_apply, hz, h₁, h₂]
      obtain ⟨i,j,hij⟩ := hdiff
      have hij' : i ≠ j := by
        rintro rfl
        simp at hij
      have hh := closed A ht hm i j hij'
      rw [hd, B_diagonal] at hh
      exact ⟨i,j,hij',scale _ _ hij hh⟩
  have diag_mem (i j : Fin 3) (hij : i ≠ j) (h : coordL (E j i) ∈ W) :
      coordL (D i j) ∈ W := by
    have he : (E j i).trace = 0 := by
      simp [E, Matrix.trace, Matrix.single_apply,
        show ∀ a : Fin 3, ¬ (j = a ∧ i = a) from fun a ⟨h₁,h₂⟩ => hij (h₂.trans h₁.symm)]
    simpa [B_reverse i j hij] using closed _ he h i j hij
  obtain ⟨i,j,hij,hijm⟩ := first
  have hD := diag_mem j i hij.symm hijm
  have hDt : (D j i).trace = 0 := by
    rw [← B_reverse j i hij.symm]
    exact comm_trace _ _
  have allE (a b : Fin 3) (hab : a ≠ b) : coordL (E a b) ∈ W := by
    have h := closed _ hDt hD a b hab
    rw [d_diag, B_diagonal] at h
    exact scale _ _ (sub_ne_zero.mpr fun hh => hab (d_inj j i hij.symm hh).symm) h
  have h0 := diag_mem 0 2 (by decide) (allE 2 0 (by decide))
  have h1 := diag_mem 1 2 (by decide) (allE 2 1 (by decide))
  apply top_unique
  intro x _
  have hx : matL x =
      x 0 • D 0 2 + x 1 • D 1 2 +
      x 2 • E 0 1 + x 3 • E 0 2 + x 4 • E 1 0 +
      x 5 • E 1 2 + x 6 • E 2 0 + x 7 • E 2 1 := by
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [matL, sl3Mat, D, E, Matrix.single_apply, Matrix.smul_apply, smul_eq_mul] <;> ring
  have he := congrArg coordL hx
  simp only [coord_mat, map_add, map_smul] at he
  rw [he]
  repeat' apply W.add_mem
  all_goals apply W.smul_mem
  · exact h0
  · exact h1
  all_goals apply allE <;> decide

private abbrev PM₃ := Matrix (Fin 3) (Fin 3) (Polynomial ℂ)

set_option maxHeartbeats 1000000 in
private theorem divided_commuter (A : M₃) (hA : A.trace = 0)
    (r s : Fin 3) :
    ∃ B : M₃, B.trace = 0 ∧ A * B = B * A ∧ B r s = 0 ∧ B ≠ 0 := by
  classical
  let J : M₃ := !![1,1,1;1,1,1;1,1,-2]
  let P : PM₃ := A.map Polynomial.C + (Polynomial.X : Polynomial ℂ) • (J - A).map (Polynomial.C : ℂ →+* Polynomial ℂ)
  let Q : PM₃ := P * P - (Polynomial.C ((3 : ℂ)⁻¹) * (P * P).trace) • (1 : PM₃)
  let Z : PM₃ := P r s • Q - Q r s • P
  have P₀ : P.map (Polynomial.evalRingHom 0) = A := by
    ext a b
    simp [P, Matrix.smul_apply, smul_eq_mul]
  have P₁ : P.map (Polynomial.evalRingHom 1) = J := by
    ext a b
    simp [P, Matrix.smul_apply, smul_eq_mul]
  have traceJ : J.trace = 0 := by
    rw [Matrix.trace, Fin.sum_univ_three]
    change (1 + 1 + (-2) : ℂ) = 0
    norm_num
  have traceP : P.trace = 0 := by
    have h₁ : (J - A).trace = 0 := by rw [Matrix.trace_sub, traceJ, hA, sub_self]
    change (A.map Polynomial.C + (Polynomial.X : Polynomial ℂ) • (J - A).map (Polynomial.C : ℂ →+* Polynomial ℂ)).trace = 0
    rw [Matrix.trace_add, Matrix.trace_smul, ← AddMonoidHom.map_trace Polynomial.C,
      ← AddMonoidHom.map_trace Polynomial.C]
    simp [hA, h₁]
  have traceQ : Q.trace = 0 := by
    dsimp [Q]
    rw [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one]
    change (P * P).trace - (Polynomial.C ((3 : ℂ)⁻¹) * (P * P).trace) * 3 = 0
    have hc : Polynomial.C ((3 : ℂ)⁻¹) * Polynomial.C (3 : ℂ) = 1 := by
      rw [← map_mul]
      norm_num
    have h3 : (3 : Polynomial ℂ) = Polynomial.C (3 : ℂ) := (map_ofNat Polynomial.C 3).symm
    rw [h3, mul_right_comm, hc, one_mul, sub_self]
  have traceZ : Z.trace = 0 := by
    simp [Z, Matrix.trace_sub, Matrix.trace_smul, traceP, traceQ]
  have commZ : P * Z = Z * P := by
    have hq : P * Q = Q * P := by
      simp [Q, Matrix.mul_sub, Matrix.sub_mul, mul_assoc]
    simp [Z, Matrix.mul_sub, Matrix.sub_mul, hq]
  have Zrs : Z r s = 0 := by
    simp [Z, Matrix.smul_apply, smul_eq_mul] <;> ring
  have Zn : Z ≠ 0 := by
    intro hz
    let e : Polynomial ℂ →+* ℂ := Polynomial.evalRingHom 1
    have hpe : P.map e = J := P₁
    have hqe : Q.map e = J * J - ((3 : ℂ)⁻¹ * (J * J).trace) • (1 : M₃) := by
      dsimp [Q]
      rw [Matrix.map_sub e (map_sub e), Matrix.map_mul, Matrix.map_smul' e _ _ (map_mul e), map_mul,
        AddMonoidHom.map_trace e, Matrix.map_mul, hpe]
      simp [e, Matrix.map_one]
    have hz' := congrArg (fun M : PM₃ => M.map e) hz
    change (P r s • Q - Q r s • P).map e = _ at hz'
    rw [Matrix.map_sub e (map_sub e), Matrix.map_smul' e _ _ (map_mul e),
      Matrix.map_smul' e _ _ (map_mul e)] at hz'
    have hentry (M : PM₃) (i j : Fin 3) : e (M i j) = M.map e i j := rfl
    rw [hentry P, hentry Q, hpe, hqe] at hz'
    have he0 : (0 : PM₃).map e = 0 := by
      apply Matrix.ext
      intro i j
      change e 0 = 0
      exact map_zero e
    rw [he0] at hz'
    have h₂ := congrArg (fun M : M₃ => M 0 1 - M 0 2) hz'
    have hj : J r s ≠ 0 := by
      fin_cases r <;> fin_cases s <;> norm_num [J]
    apply hj
    let Q₁ := J * J - ((3 : ℂ)⁻¹ * (J * J).trace) • (1 : M₃)
    have hQ : Q₁ 0 1 - Q₁ 0 2 = 3 := by
      have h01 : (1 : M₃) 0 1 = 0 := by simp
      have h02 : (1 : M₃) 0 2 = 0 := by simp
      simp only [Q₁, Matrix.sub_apply, Matrix.smul_apply, h01, h02, smul_zero, sub_zero,
        Matrix.mul_apply, Fin.sum_univ_three]
      change (1 * 1 + 1 * 1 + 1 * 1 : ℂ) - (1 * 1 + 1 * 1 + 1 * (-2)) = 3
      norm_num
    have hJ : J 0 1 - J 0 2 = 0 := sub_self (1 : ℂ)
    change (J r s • Q₁ - Q₁ r s • J) 0 1 -
      (J r s • Q₁ - Q₁ r s • J) 0 2 = (0 : M₃) 0 1 - (0 : M₃) 0 2 at h₂
    simp only [Matrix.zero_apply, sub_zero] at h₂
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at h₂
    linear_combination (h₂ - J r s * hQ + Q₁ r s * hJ) / 3
  have hex : ∃ k : ℕ, ∃ a b, (Z a b).coeff k ≠ 0 := by
    by_contra! h
    apply Zn
    ext a b
    rename_i k
    simpa using h k a b
  let k := Nat.find hex
  obtain ⟨a,b,hab⟩ := Nat.find_spec hex
  have hd (i j : Fin 3) : Polynomial.X ^ k ∣ Z i j := by
    apply Polynomial.X_pow_dvd_iff.mpr
    intro m hm
    by_contra hb
    exact Nat.find_min hex hm ⟨i,j,hb⟩
  let T : PM₃ := fun i j => Classical.choose (hd i j)
  have hZT : Z = (Polynomial.X : Polynomial ℂ) ^ k • T := by
    apply Matrix.ext
    intro i j
    exact Classical.choose_spec (hd i j)
  have hx : (Polynomial.X : Polynomial ℂ) ^ k ≠ 0 := pow_ne_zero _ Polynomial.X_ne_zero
  have trT : T.trace = 0 := by
    rw [hZT, Matrix.trace_smul, smul_eq_mul] at traceZ
    exact (mul_eq_zero.mp traceZ).resolve_left hx
  have Trs : T r s = 0 := by
    rw [hZT, Matrix.smul_apply, smul_eq_mul] at Zrs
    exact (mul_eq_zero.mp Zrs).resolve_left hx
  have commT : P * T = T * P := by
    rw [hZT, Matrix.mul_smul, Matrix.smul_mul] at commZ
    apply Matrix.ext
    intro i j
    have h := congrArg (fun M : PM₃ => M i j) commZ
    exact mul_left_cancel₀ hx h
  let e : Polynomial ℂ →+* ℂ := Polynomial.evalRingHom 0
  let B : M₃ := T.map e
  have hb : B.trace = 0 := by
    change (T.map e).trace = 0
    rw [← AddMonoidHom.map_trace e, trT, map_zero]
  have hc := congrArg (fun M : PM₃ => M.map e) commT
  change (P * T).map e = (T * P).map e at hc
  rw [Matrix.map_mul, Matrix.map_mul, show P.map e = A from P₀] at hc
  have hbrs : B r s = 0 := by
    change e (T r s) = 0
    rw [Trs, map_zero]
  refine ⟨B,hb,hc,hbrs,?_⟩
  intro hB
  apply hab
  change (Z a b).coeff k = 0
  rw [hZT, Matrix.smul_apply, smul_eq_mul, mul_comm]
  have hcoeff := Polynomial.coeff_mul_X_pow (T a b) k 0
  rw [zero_add] at hcoeff
  rw [hcoeff]
  have h := congrArg (fun M : M₃ => M a b) hB
  change (T a b).eval 0 = 0 at h
  simpa only [Polynomial.coeff_zero_eq_eval_zero] using h

private theorem centralizers (x : V₈) :
    ∃ u v : V₈, u ∈ sl3Centralizer (sl3Mat x) ∧ v ∈ sl3Centralizer (sl3Mat x) ∧
      ∀ a b : ℂ, a • u + b • v = 0 → a = 0 ∧ b = 0 := by
  classical
  by_cases hx : x = 0
  · subst x
    have h0 : sl3Mat (0 : V₈) = 0 := matL.map_zero
    refine ⟨Pi.single 0 1, Pi.single 1 1, ?_, ?_, ?_⟩
    · change sl3Mat (0 : V₈) * _ = _ * sl3Mat (0 : V₈)
      simp [h0]
    · change sl3Mat (0 : V₈) * _ = _ * sl3Mat (0 : V₈)
      simp [h0]
    · intro a b h
      exact ⟨by simpa [Pi.single_apply] using congrFun h 0,
        by simpa [Pi.single_apply] using congrFun h 1⟩
  have he : ∃ r s, matL x r s ≠ 0 := by
    by_contra! h
    apply hx
    apply mat_inj
    rw [map_zero]
    apply Matrix.ext
    exact h
  obtain ⟨r,s,hrs⟩ := he
  obtain ⟨B,htr,hB,hz,hn⟩ := divided_commuter (matL x) (mat_trace x) r s
  refine ⟨x,coordL B,rfl,?_,?_⟩
  · change matL x * matL (coordL B) = matL (coordL B) * matL x
    simpa [mat_coord B htr] using hB
  · intro a b h
    have h' := congrArg matL h
    change matL (a • x + b • coordL B) = matL 0 at h'
    rw [map_add, map_smul, map_smul, map_zero, mat_coord B htr] at h'
    have ha := congrArg (fun M : M₃ => M r s) h'
    have hac : a = 0 := by
      have hh : a * matL x r s = 0 := by
        simpa [Matrix.smul_apply, hz, smul_eq_mul] using ha
      exact (mul_eq_zero.mp hh).resolve_right hrs
    subst a
    have hb : b • B = 0 := by simpa using h'
    exact ⟨rfl,(smul_eq_zero.mp hb).resolve_right hn⟩

private noncomputable def polyMat :
    Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin 8) ℂ) :=
  !![MvPolynomial.X 0, MvPolynomial.X 2, MvPolynomial.X 3;
     MvPolynomial.X 4, MvPolynomial.X 1, MvPolynomial.X 5;
     MvPolynomial.X 6, MvPolynomial.X 7, -(MvPolynomial.X 0 + MvPolynomial.X 1)]

private noncomputable def polyQ : MvPolynomial (Fin 8) ℂ := (polyMat * polyMat).trace

private noncomputable def polyD : MvPolynomial (Fin 8) ℂ := polyMat.det

private def qval (A : M₃) : ℂ := (A * A).trace

private theorem eqn_eval (x : V₈) :
    MvPolynomial.eval x polyQ = qval (matL x) ∧
    MvPolynomial.eval x polyD = (matL x).det := by
  let e := MvPolynomial.eval x
  have he : polyMat.map e = matL x := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp [e, polyMat, matL, sl3Mat]
  constructor
  · change e (polyMat * polyMat).trace = _
    rw [AddMonoidHom.map_trace e, Matrix.map_mul, he]
    rfl
  · change e polyMat.det = _
    rw [RingHom.map_det]
    exact congrArg Matrix.det he

private theorem eqn_scaled (g : SL3) (c : ℂ) (x : V₈) :
    MvPolynomial.eval (c • (sl3AdMat g).mulVec x) polyQ = c ^ 2 * qval (matL x) ∧
    MvPolynomial.eval (c • (sl3AdMat g).mulVec x) polyD = c ^ 3 * (matL x).det := by
  obtain ⟨hq, hd⟩ := eqn_eval (c • (sl3AdMat g).mulVec x)
  rw [map_smul, adj_mat] at hq hd
  constructor
  · rw [hq]
    unfold qval
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul, smul_eq_mul, pow_two]
    have he (A : M₃) :
        (g.1.1 * A * g.1.2) * (g.1.1 * A * g.1.2) = g.1.1 * (A * A) * g.1.2 := by
      rw [mul_assoc, ← mul_assoc g.1.2, ← mul_assoc g.1.2, g.2.2.2]
      simp [mul_assoc]
    rw [he, conj_trace]
  · rw [hd, Matrix.det_smul, Fintype.card_fin, Matrix.det_mul, Matrix.det_mul, g.2.1, one_mul]
    have hg : g.1.2.det = 1 := by
      have hh := congrArg Matrix.det g.2.2.1
      simpa [Matrix.det_mul, g.2.1] using hh
    rw [hg, mul_one]

private theorem sl_equation (x : V₈) :
    ∃ f ∈ vanishingIdeal (scaledOrbit sl3AdMat x), f ≠ 0 := by
  let u : V₈ := ![1,-1,0,0,0,0,0,0]
  let v : V₈ := ![1,1,0,0,0,0,0,0]
  let a : Fin 3 → ℂ := ![1,-1,0]
  let b : Fin 3 → ℂ := ![1,1,-2]
  have um : matL u = Matrix.diagonal a := by
    ext i j
    fin_cases i <;> fin_cases j <;> first | rfl | norm_num [matL, sl3Mat, u, a, Matrix.diagonal_apply]
  have vm : matL v = Matrix.diagonal b := by
    ext i j
    fin_cases i <;> fin_cases j <;> first | rfl | norm_num [matL, sl3Mat, v, b, Matrix.diagonal_apply]
  have hu : MvPolynomial.eval u polyQ = 2 ∧ MvPolynomial.eval u polyD = 0 := by
    rw [(eqn_eval u).1, (eqn_eval u).2, um]
    constructor
    · rw [qval, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, Fin.sum_univ_three]
      change (1 * 1 + (-1) * (-1) + 0 * 0 : ℂ) = 2
      norm_num
    · rw [Matrix.det_diagonal, Fin.prod_univ_three]
      change (1 * (-1) * 0 : ℂ) = 0
      norm_num
  have hv : MvPolynomial.eval v polyD = -2 := by
    rw [(eqn_eval v).2, vm, Matrix.det_diagonal, Fin.prod_univ_three]
    change (1 * 1 * (-2) : ℂ) = -2
    norm_num
  let q := qval (matL x)
  let d := (matL x).det
  by_cases hq : q = 0
  · refine ⟨polyQ, ?_, ?_⟩
    · rintro _ ⟨c,g,hc,rfl⟩
      change MvPolynomial.eval _ polyQ = 0
      rw [(eqn_scaled g c x).1, ← show q = qval (matL x) from rfl, hq, mul_zero]
    · intro hz
      rw [hz, map_zero] at hu
      norm_num at hu
  by_cases hd : d = 0
  · refine ⟨polyD, ?_, ?_⟩
    · rintro _ ⟨c,g,hc,rfl⟩
      change MvPolynomial.eval _ polyD = 0
      rw [(eqn_scaled g c x).2, ← show d = (matL x).det from rfl, hd, mul_zero]
    · intro hz
      rw [hz, map_zero] at hv
      norm_num at hv
  let f := MvPolynomial.C (q ^ 3) * polyD ^ 2 - MvPolynomial.C (d ^ 2) * polyQ ^ 3
  refine ⟨f, ?_, ?_⟩
  · rintro _ ⟨c,g,hc,rfl⟩
    change MvPolynomial.eval _ f = 0
    simp [f, (eqn_scaled g c x).1, (eqn_scaled g c x).2, q, d]
    ring
  · intro hz
    have hh := congrArg (MvPolynomial.eval u) hz
    simp [f, hu.1, hu.2, hd] at hh

end OrbitClosureProof

open OrbitClosureProof

theorem OMA.solution : type_of% @OMA.S_mo_412180.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n H ρ he hm _ hir v
    obtain ⟨e, heq⟩ := he
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro f hf
      exact (scaled_tangent ρ v e f hf).1
    · intro h f hf
      exact (scaled_tangent ρ v h f hf).2
    · rintro rfl
      rw [scale_zero ρ e, tangent_submodule]
      rfl
    · intro hv
      have ht := tangent_full ρ ⟨e, heq⟩ hm hir v hv
      exact ⟨ht, fun f hf w => (show w ∈ tangentSpaceAtZero (scaledOrbit ρ v) by
        rw [ht]; exact Set.mem_univ w) f hf⟩
  · refine ⟨q_irrep, fun v hv => ⟨?_, q_equation v⟩⟩
    have ht := q_top (tangentModule (scaledOrbit q8Mat v)) v hv
      (fun h f hf => (scaled_tangent q8Mat v h f hf).2)
    exact Set.eq_univ_of_forall (fun w => show w ∈ tangentModule _ from by simp [ht])
  · exact ⟨sl_irrep, centralizers, fun x hx =>
      ⟨tangent_full sl3AdMat sl_id sl_mul sl_irrep x hx, sl_equation x⟩⟩
  · intro n H ρ W v hs hd
    have hi : vanishingIdeal (scaledOrbit ρ v) = vanishingIdeal (W : Set (Fin n → ℂ)) :=
      Set.Subset.antisymm hd (fun _ hf x hx => hf x (hs hx))
    refine ⟨hi, ?_⟩
    simpa only [tangentSpaceAtZero, hi] using tangent_submodule W
