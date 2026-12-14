/-
SPDX-License-Identifier: Apache-2.0
Formal statement by Aryan-Poonacha (upstream commit 2ad369ab530330e1759632d28e0bdae6d1534343).
Proof from @julianibarz (PR #158023, commit ef724bcab8853a7e0a8e42f63324288f35bd8bec).
Source: https://github.com/julianibarz/open-math-agents/blob/ef724bcab8853a7e0a8e42f63324288f35bd8bec/proofs/mo-434760.lean
Changes: added source attribution and normalized line endings.
-/

import OMAStatements.S_mo_434760

/- References:
Lex E. Renner, Linear Algebraic Monoids, Theorem 3.8 (2005), https://u.cs.biu.ac.il/~margolis/Linear%20Algebraic%20Monoids/Renner-%20Lin.%20Alg.%20Monoids.pdf
Michel Brion, On Algebraic Semigroups and Monoids, Theorem 1 (2014), https://doi.org/10.1007/978-1-4939-0938-4_1
-/

namespace OMA.Mo434760

open MvPolynomial

private lemma eval_split {k σ τ : Type*} [Field k] (p : MvPolynomial (σ ⊕ τ) k)
    (x : σ → k) (y : τ → k) :
    eval (Sum.elim x y) p = eval₂ (eval y) x (sumRingEquiv k σ τ p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [sumRingEquiv_C]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    cases i <;> simp [hp, sumRingEquiv_X_inl, sumRingEquiv_X_inr]

/- The monomials in the first block bound the span of all right translates. -/
private lemma finite_translate_span {k σ G : Type*} [Field k] [Mul G]
    (v : G → σ → k) (f : G → k) (p : MvPolynomial (σ ⊕ σ) k)
    (hp : ∀ x y, eval (Sum.elim (v x) (v y)) p = f (x * y)) :
    FiniteDimensional k (Submodule.span k (Set.range fun y x : G => f (x * y))) := by
  classical
  let q := sumRingEquiv k σ σ p
  let term (d : σ →₀ ℕ) (x : G) := d.prod fun i e => v x i ^ e
  let U := Submodule.span k (Set.range fun d : q.support => term d.val)
  let : FiniteDimensional k U := FiniteDimensional.span_of_finite k (Set.finite_range _)
  have hle : Submodule.span k (Set.range fun y x : G => f (x * y)) ≤ U := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨y, rfl⟩
    have hsum : (fun x => f (x * y)) = ∑ d ∈ q.support.attach, eval (v y) (q.coeff d.val) • term d.val := by
      funext x
      rw [← hp, eval_split]
      change eval₂ (eval (v y)) (v x) q = _
      conv_lhs => rw [q.as_sum]
      simp only [eval₂_sum, eval₂_monomial, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, term]
      exact (Finset.sum_attach q.support (fun d => eval (v y) (q.coeff d) * term d x)).symm
    change (fun x => f (x * y)) ∈ U
    rw [hsum]
    exact Submodule.sum_mem _ fun d _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨d, rfl⟩)
  exact FiniteDimensional.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)

/- Point evaluations separate functions, so they span the dual of a finite-dimensional function space. -/
private lemma point_evals_span {k G : Type*} [Field k]
    (W : Submodule k (G → k)) [FiniteDimensional k W] :
    Submodule.span k (Set.range fun t : G => (LinearMap.proj t).comp W.subtype) = ⊤ := by
  let E : G → Module.Dual k W := fun t => (LinearMap.proj t).comp W.subtype
  let S := Submodule.span k (Set.range E)
  change S = ⊤
  have hS : S.dualCoannihilator = ⊥ := by
    refine le_antisymm (fun f hf => ?_) bot_le
    rw [Submodule.mem_bot]
    apply Subtype.ext
    funext t
    exact ((Submodule.mem_dualCoannihilator f).mp hf) _ (Submodule.subset_span ⟨t, rfl⟩)
  rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := S), hS, Submodule.dualAnnihilator_bot]

private lemma reciprocal {k σ : Type*} [Field k] [IsAlgClosed k] [Finite σ]
    (I : Ideal (MvPolynomial σ k)) (d : MvPolynomial σ k)
    (hd : ∀ x ∈ zeroLocus k I, eval x d ≠ 0) :
    ∃ r : MvPolynomial σ k, ∀ x ∈ zeroLocus k I, eval x r * eval x d = 1 := by
  -- A polynomial with no zero on the locus is a unit modulo its defining ideal.
  let J := I ⊔ Ideal.span {d}
  have hEmpty : zeroLocus k J = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro x hx
    exact hd x (zeroLocus_anti_mono le_sup_left hx)
      (hx d (Ideal.mem_sup_right (Ideal.subset_span (Set.mem_singleton d))))
  have hRad : J.radical = ⊤ := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := k), hEmpty, vanishingIdeal_empty]
  have hOne : (1 : MvPolynomial σ k) ∈ J := by
    rw [Ideal.radical_eq_top.mp hRad]
    exact Submodule.mem_top
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp hOne
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp hb
  refine ⟨r, fun x hx => ?_⟩
  have he := congrArg (eval x) hab
  rw [map_add, show eval x a = 0 from hx a ha, zero_add, hr, map_mul, map_one] at he
  rwa [mul_comm]


private noncomputable def polynomialFunctions {k σ G : Type*} [Field k]
    (v : G → σ → k) : MvPolynomial σ k →ₐ[k] (G → k) :=
  AlgHom.pi fun x => aeval (v x)

private lemma polynomialFunctions_apply {k σ G : Type*} [Field k]
    (v : G → σ → k) (p : MvPolynomial σ k) (x : G) :
    polynomialFunctions v p x = eval (v x) p := rfl

private lemma inverse_coordinate {k σ G : Type*} [Field k] [Group G]
    (v : G → σ → k) (m : σ → MvPolynomial (σ ⊕ σ) k)
    (hm : ∀ j x y, eval (Sum.elim (v x) (v y)) (m j) = v (x * y) j)
    (hunit : ∀ d : MvPolynomial σ k, (∀ x : G, eval (v x) d ≠ 0) →
      ∃ r : MvPolynomial σ k, ∀ x : G, eval (v x) r * eval (v x) d = 1)
    (i : σ) : ∃ p : MvPolynomial σ k, ∀ x : G, eval (v x) p = v x⁻¹ i := by
  classical
  let f : G → k := fun x => v x i
  let u (y x : G) := f (x * y)
  let W := Submodule.span k (Set.range u)
  let : FiniteDimensional k W := finite_translate_span v f (m i) (hm i)
  let fW : W := ⟨f, Submodule.subset_span ⟨1, funext fun x => by simp [u]⟩⟩
  let translate (x : G) : (G → k) →ₗ[k] (G → k) :=
    LinearMap.pi fun t => LinearMap.proj (t * x)
  have hstable (x : G) : ∀ g ∈ W, translate x g ∈ W := by
    intro g hg
    induction hg using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨y, rfl⟩ := hg
      exact Submodule.subset_span ⟨x * y, funext fun t => by simp [translate, u, mul_assoc]⟩
    | zero => rw [map_zero]; exact W.zero_mem
    | add g h _ _ hg hh => rw [map_add]; exact W.add_mem hg hh
    | smul a g _ hg => rw [map_smul]; exact W.smul_mem a hg
  let T (x : G) : W →ₗ[k] W := (translate x).restrict (hstable x)
  have hT (x t : G) (g : W) : (T x g).val t = g.val (t * x) := rfl
  have hmul (x y : G) : T x * T y = T (x * y) := by
    ext g : 1
    apply Subtype.ext
    funext t
    change (T x (T y g)).val t = (T (x * y) g).val t
    simp only [hT, mul_assoc]
  have hone : T 1 = 1 := by
    ext g : 1
    apply Subtype.ext
    funext t
    change (T 1 g).val t = g.val t
    simp [hT]
  let b := Module.finBasis k W
  let A (x : G) := LinearMap.toMatrix b b (T x)
  have hA (x : G) : A x⁻¹ * A x = 1 := by
    change LinearMap.toMatrix b b (T x⁻¹) * LinearMap.toMatrix b b (T x) = 1
    rw [← LinearMap.toMatrix_mul, hmul, inv_mul_cancel, hone, LinearMap.toMatrix_one]
  -- Substituting the multiplication polynomials keeps the translated functions polynomial.
  let E := (polynomialFunctions v).toLinearMap.range
  have hpoly : ∀ g ∈ W, ∀ t : G, (fun x => g (t * x)) ∈ E := by
    intro g hg
    induction hg using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨y, rfl⟩ := hg
      intro t
      let L (j : σ) := eval₂ C (Sum.elim (C ∘ v t) X) (m j)
      let Q := Sum.elim L (C ∘ v y)
      refine ⟨eval₂ C Q (m i), ?_⟩
      funext x
      change polynomialFunctions v _ x = u y (t * x)
      rw [polynomialFunctions_apply, ← eval_assoc]
      have hQ : eval (v x) ∘ Q = Sum.elim (v (t * x)) (v y) := by
        funext a
        cases a with
        | inl j =>
          change eval (v x) (L j) = v (t * x) j
          rw [show L j = eval₂ C (Sum.elim (C ∘ v t) X) (m j) from rfl, ← eval_assoc]
          have hL : eval (v x) ∘ Sum.elim (C ∘ v t) X = Sum.elim (v t) (v x) := by
            funext a
            cases a <;> simp
          rw [hL]
          exact hm j t x
        | inr j => simp [Q]
      rw [hQ]
      exact hm i (t * x) y
    | zero => intro t; exact E.zero_mem
    | add g h _ _ hg hh => intro t; exact E.add_mem (hg t) (hh t)
    | smul a g _ hg => intro t; exact E.smul_mem a (hg t)
  have hentry (a c : Fin (Module.finrank k W)) : (fun x => A x a c) ∈ E := by
    let point (t : G) : Module.Dual k W := (LinearMap.proj t).comp W.subtype
    have hcoord : b.coord a ∈ Submodule.span k (Set.range point) := by
      rw [point_evals_span W]
      exact Submodule.mem_top
    obtain ⟨l, hl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hcoord
    have he : (fun x => A x a c) = l.sum (fun t r => r • (fun x => (b c).val (t * x))) := by
      funext x
      have he := congrArg (fun φ : Module.Dual k W => φ (T x (b c))) hl
      simpa [A, LinearMap.toMatrix_apply, Module.Basis.coord_apply, Finsupp.sum, point, hT] using he.symm
    rw [he]
    exact Submodule.sum_mem _ fun t _ => E.smul_mem _ (hpoly (b c).val (b c).property t)
  have hentry' (a c : Fin (Module.finrank k W)) :
      ∃ p : MvPolynomial σ k, ∀ x : G, eval (v x) p = A x a c := by
    obtain ⟨p, hp⟩ := hentry a c
    exact ⟨p, fun x => (polynomialFunctions_apply v p x).symm.trans (congrFun hp x)⟩
  choose B hB using hentry'
  let Bmat : Matrix (Fin (Module.finrank k W)) (Fin (Module.finrank k W)) (MvPolynomial σ k) := B
  have hmap (x : G) : (eval (v x)).mapMatrix Bmat = A x := by
    ext a c
    exact hB a c x
  have hdet (x : G) : eval (v x) Bmat.det ≠ 0 := by
    rw [RingHom.map_det, hmap]
    have h := congrArg Matrix.det (hA x)
    rw [Matrix.det_mul, Matrix.det_one] at h
    exact right_ne_zero_of_mul_eq_one h
  obtain ⟨r, hr⟩ := hunit Bmat.det hdet
  -- The polynomial reciprocal of the determinant clears the denominator in matrix inversion.
  let D := r • Bmat.adjugate
  have hD (x : G) : D.map (eval (v x)) = A x⁻¹ := by
    have ha : (A x).adjugate = (A x).det • A x⁻¹ := by
      calc
        (A x).adjugate = (A x⁻¹ * A x) * (A x).adjugate := by rw [hA, one_mul]
        _ = A x⁻¹ * ((A x).det • 1) := by rw [mul_assoc, Matrix.mul_adjugate]
        _ = (A x).det • A x⁻¹ := by rw [Matrix.mul_smul, mul_one]
    have h := hr x
    rw [RingHom.map_det, hmap] at h
    have hAdj := (eval (v x)).map_adjugate Bmat
    rw [hmap] at hAdj
    calc
      D.map (eval (v x)) = eval (v x) r • (A x).adjugate := by
        ext a c
        change eval (v x) (r * Bmat.adjugate a c) = eval (v x) r * (A x).adjugate a c
        rw [map_mul]
        congr 1
        exact congrFun (congrFun hAdj a) c
      _ = A x⁻¹ := by rw [ha, smul_smul, h, one_smul]
  let w (a : Fin (Module.finrank k W)) : MvPolynomial σ k := C (b.repr fW a)
  refine ⟨∑ a, (D.mulVec w) a * C ((b a).val 1), ?_⟩
  intro x
  rw [map_sum]
  calc
    _ = ∑ a, b.repr (T x⁻¹ fW) a * (b a).val 1 := by
      apply Finset.sum_congr rfl
      intro a _
      rw [map_mul, eval_C, RingHom.map_mulVec, hD]
      simp only [w, Function.comp_def, eval_C]
      rw [show (A x⁻¹).mulVec (⇑(b.repr fW)) = ⇑(b.repr (T x⁻¹ fW)) from
        LinearMap.toMatrix_mulVec_repr b b (T x⁻¹) fW]
    _ = v x⁻¹ i := by
      let e : W →ₗ[k] k := (LinearMap.proj (1 : G)).comp W.subtype
      have he := congrArg e (b.sum_repr (T x⁻¹ fW))
      rw [map_sum] at he
      simp only [show ∀ g : W, e g = g.val 1 from fun _ => rfl, hT, one_mul] at he
      exact he

end OMA.Mo434760

open MvPolynomial

theorem OMA.solution : type_of% @OMA.S_mo_434760.main := by
  classical
  intro k _ _ n I V h
  obtain ⟨g, hmul, hninv⟩ := h
  let : Group V := g
  choose m hm using hmul
  apply hninv
  intro i
  refine Mo434760.inverse_coordinate (fun x : V => x.val) m hm ?_ i
  intro d hd
  obtain ⟨r, hr⟩ := Mo434760.reciprocal I d (fun x hx => hd ⟨x, hx⟩)
  exact ⟨r, fun x => hr x.val x.property⟩
