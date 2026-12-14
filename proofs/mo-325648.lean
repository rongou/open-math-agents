import OMAStatements.S_mo_325648
import Mathlib

-- Problem: mo-325648
-- Upstream: https://mathoverflow.net/questions/325648
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_325648

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial
open CommRingCat

private theorem ringPushout {R A B P : Type u}
    [CommRing R] [CommRing A] [CommRing B] [CommRing P]
    (f : R →+* A) (g : R →+* B) (i : A →+* P) (j : B →+* P)
    (w : i.comp f = j.comp g)
    (desc : ∀ (T : CommRingCat.{u}) (a : A →+* T) (b : B →+* T),
      a.comp f = b.comp g → P →+* T)
    (hi : ∀ T a b h, (desc T a b h).comp i = a)
    (hj : ∀ T a b h, (desc T a b h).comp j = b)
    (ext : ∀ (T : CommRingCat.{u}) (m n : P →+* T),
      m.comp i = n.comp i → m.comp j = n.comp j → m = n) :
    IsPushout (ofHom f) (ofHom g) (ofHom i) (ofHom j) := by
  let compat (s : PushoutCocone (ofHom f) (ofHom g)) :
      s.inl.hom.comp f = s.inr.hom.comp g := congrArg Hom.hom s.condition
  refine IsPushout.of_isColimit' ⟨hom_ext w⟩
    (PushoutCocone.IsColimit.mk (hom_ext w)
      (fun s => ofHom (desc s.pt s.inl.hom s.inr.hom (compat s))) ?_ ?_ ?_)
  · intro s
    exact hom_ext (hi _ _ _ _)
  · intro s
    exact hom_ext (hj _ _ _ _)
  · intro s m hm hn
    apply hom_ext
    exact ext _ _ _ ((congrArg Hom.hom hm).trans (hi _ _ _ _).symm)
      ((congrArg Hom.hom hn).trans (hj _ _ _ _).symm)

private theorem polynomialPushout {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S) :
    IsPushout (ofHom (C : R →+* R[X])) (ofHom f)
      (ofHom (mapRingHom f)) (ofHom (C : S →+* S[X])) := by
  refine ringPushout _ _ _ _ (mapRingHom_comp_C f)
    (fun _ a b _ => eval₂RingHom b (a X)) ?_ ?_ ?_
  · intro T a b h
    apply Polynomial.ringHom_ext
    · intro r
      simpa using (RingHom.congr_fun h r).symm
    · simp
  · intro T a b h
    exact eval₂RingHom_comp_C _ _
  · intro T a b h₁ h₂
    apply Polynomial.ringHom_ext'
    · exact h₂
    · simpa using RingHom.congr_fun h₁ (X : R[X])

private theorem adjoinRootPushout {R S : Type u} [CommRing R] [CommRing S]
    (f : R →+* S) (p : R[X]) :
    IsPushout (ofHom (AdjoinRoot.of p)) (ofHom f)
      (ofHom (AdjoinRoot.map f p (p.map f) dvd_rfl)) (ofHom (AdjoinRoot.of (p.map f))) := by
  refine ringPushout _ _ _ _ (by ext r; simp)
    (fun _ a b h => AdjoinRoot.lift b (a (AdjoinRoot.root p)) (by
      rw [eval₂_map, ← h, ← hom_eval₂, AdjoinRoot.eval₂_root, map_zero])) ?_ ?_ ?_
  · intro T a b h
    apply AdjoinRoot.ringHom_ext
    · ext r
      simpa only [RingHom.comp_apply, AdjoinRoot.map_of, AdjoinRoot.lift_of]
        using RingHom.congr_fun h.symm r
    · simp
  · intro T a b h
    exact AdjoinRoot.lift_comp_of _
  · intro T a b h₁ h₂
    apply AdjoinRoot.ringHom_ext h₂
    simpa using RingHom.congr_fun h₁ (AdjoinRoot.root p)

private noncomputable def quad (R : Type u) [CommRing R] : R[X][X] :=
  X ^ 2 + C ((X : R[X]) ^ 2)

private theorem quad_root_sq (R : Type u) [CommRing R] :
    AdjoinRoot.root (quad R) ^ 2 = -AdjoinRoot.of (quad R) ((X : R[X]) ^ 2) := by
  have h : (X ^ 2 + C ((X : R[X]) ^ 2)).eval₂
      (AdjoinRoot.of (quad R)) (AdjoinRoot.root (quad R)) = 0 :=
    AdjoinRoot.eval₂_root (quad R)
  apply eq_neg_of_add_eq_zero_left
  simpa only [eval₂_add, eval₂_pow, eval₂_X, eval₂_C] using h

private noncomputable def plusSq (R : Type u) [CommRing R] : R[X] →+* R[X] :=
  eval₂RingHom C (X ^ 2)

private noncomputable def minusSq (R : Type u) [CommRing R] : R[X] →+* R[X] :=
  eval₂RingHom C (-(X ^ 2))

private noncomputable def rightVar (R : Type u) [CommRing R] : R[X] →+* AdjoinRoot (quad R) :=
  eval₂RingHom ((AdjoinRoot.of (quad R)).comp C) (AdjoinRoot.root (quad R))

-- The relation imposed by the two maps from the base is the quadratic above.
private theorem quadPushout (R : Type u) [CommRing R] :
    IsPushout (ofHom (plusSq R)) (ofHom (minusSq R))
      (ofHom (AdjoinRoot.of (quad R))) (ofHom (rightVar R)) := by
  refine ringPushout _ _ _ _ ?_ (fun _ a b h => AdjoinRoot.lift a (b X) (by
    have hX := RingHom.congr_fun h (X : R[X])
    change a ((plusSq R) X) = b ((minusSq R) X) at hX
    simp [plusSq, minusSq] at hX
    simp only [quad, eval₂_add, eval₂_pow, eval₂_X, eval₂_C]
    rw [map_pow, hX, add_neg_cancel])) ?_ ?_ ?_
  · apply Polynomial.ringHom_ext
    · intro r
      simp [plusSq, minusSq, rightVar]
    · simp [plusSq, minusSq, rightVar, quad_root_sq]
  · intro T a b h
    exact AdjoinRoot.lift_comp_of _
  · intro T a b h
    apply Polynomial.ringHom_ext
    · intro r
      have hr := RingHom.congr_fun h (C r)
      simpa [plusSq, minusSq, rightVar] using hr
    · simp [rightVar]
  · intro T a b h₁ h₂
    apply AdjoinRoot.ringHom_ext h₁
    simpa [rightVar] using RingHom.congr_fun h₂ (X : R[X])

private noncomputable def complexVar : ℂ[X] := C Complex.I * X

private theorem complexVar_sq : complexVar ^ 2 = -((X : ℂ[X]) ^ 2) := by
  rw [complexVar, mul_pow, ← map_pow, Complex.I_sq, map_neg, map_one, neg_one_mul]

private theorem complexVar_ne_zero : complexVar ≠ 0 :=
  mul_ne_zero (C_ne_zero.mpr Complex.I_ne_zero) X_ne_zero

private noncomputable def realEmbedding : AdjoinRoot (quad ℝ) →+* ℂ[X] :=
  AdjoinRoot.lift (mapRingHom Complex.ofRealHom) complexVar (by
    simp only [quad, eval₂_add, eval₂_pow, eval₂_X, eval₂_C, complexVar_sq,
      coe_mapRingHom, Polynomial.map_pow, map_X, neg_add_cancel])

private theorem realDomain : IsDomain (AdjoinRoot (quad ℝ)) := by
  apply Function.Injective.isDomain realEmbedding
  apply (injective_iff_map_eq_zero _).mpr
  intro z hz
  obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective z
  -- Reduce to degree at most one in the adjoined variable.
  let r := p %ₘ quad ℝ
  have hm : (quad ℝ).Monic := monic_X_pow_add_C _ (by decide)
  have he : AdjoinRoot.mk (quad ℝ) r = AdjoinRoot.mk (quad ℝ) p := by
    exact AdjoinRoot.mk_eq_mk.mpr (dvd_modByMonic_sub _ _)
  rw [← he] at hz ⊢
  have hd : r.natDegree ≤ 1 := by
    have h := natDegree_modByMonic_lt p hm (by
      change (X ^ 2 + C ((X : ℝ[X]) ^ 2) : ℝ[X][X]) ≠ 1
      exact X_pow_add_C_ne_one (n := 2) (by decide) _)
    change (p %ₘ quad ℝ).natDegree < (X ^ 2 + C ((X : ℝ[X]) ^ 2)).natDegree at h
    rw [natDegree_X_pow_add_C] at h
    exact Nat.le_of_lt_succ h
  obtain ⟨a, b, hr⟩ := exists_eq_X_add_C_of_natDegree_le_one hd
  rw [hr] at hz ⊢
  have h : a.map Complex.ofRealHom * complexVar + b.map Complex.ofRealHom = 0 := by
    simpa [realEmbedding] using hz
  -- The imaginary coefficients of the image determine the linear term.
  have ha : a = 0 := by
    ext n
    have hn := congrArg (fun q : ℂ[X] => (q.coeff (n + 1)).im) h
    change ((a.map Complex.ofRealHom * complexVar + b.map Complex.ofRealHom).coeff
      (n + 1)).im = ((0 : ℂ[X]).coeff (n + 1)).im at hn
    rw [complexVar, mul_left_comm, coeff_add, coeff_C_mul, coeff_mul_X,
      coeff_map, coeff_map, Complex.add_im, Complex.mul_im] at hn
    simpa using hn
  have hb : b = 0 := by
    apply (Polynomial.map_eq_zero_iff (f := Complex.ofRealHom) Complex.ofReal_injective).mp
    simpa [ha] using h
  simp [ha, hb]

private noncomputable def complexEval (s : ℂ[X])
    (hs : s ^ 2 = -((X : ℂ[X]) ^ 2)) : AdjoinRoot (quad ℂ) →+* ℂ[X] :=
  AdjoinRoot.lift (RingHom.id _) s (by simp [quad, hs])

private theorem complexNotIrreducible :
    ¬ IrreducibleSpace (Spec (CommRingCat.of (AdjoinRoot (quad ℂ)))) := by
  change ¬ IrreducibleSpace (PrimeSpectrum (AdjoinRoot (quad ℂ)))
  rw [PrimeSpectrum.irreducibleSpace_iff_isPrime_nilradical]
  intro hp
  let x := AdjoinRoot.of (quad ℂ) complexVar
  let y := AdjoinRoot.root (quad ℂ)
  have hx : x ^ 2 = -AdjoinRoot.of (quad ℂ) ((X : ℂ[X]) ^ 2) := by
    dsimp [x]
    rw [← map_pow, complexVar_sq, map_neg]
  have hy : y ^ 2 = x ^ 2 := (quad_root_sq ℂ).trans hx.symm
  have hprod : (y - x) * (y + x) = 0 := by
    rw [show (y - x) * (y + x) = y ^ 2 - x ^ 2 by ring, hy, sub_self]
  have h := hp.mem_or_mem (hprod ▸ (nilradical (AdjoinRoot (quad ℂ))).zero_mem)
  have hem : (-complexVar) ^ 2 = -((X : ℂ[X]) ^ 2) := by
    rw [neg_sq, complexVar_sq]
  have hne : complexVar + complexVar ≠ 0 := by
    rw [← two_mul]
    exact mul_ne_zero (by norm_num) complexVar_ne_zero
  rcases h with h | h
  · have hh := (mem_nilradical.mp h).map (complexEval (-complexVar) hem)
    apply hne
    have hzero := isNilpotent_iff_eq_zero.mp hh
    have hs : -complexVar - complexVar = 0 := by
      simpa only [x, y, complexEval, map_sub, AdjoinRoot.lift_root, AdjoinRoot.lift_of,
        RingHom.id_apply] using hzero
    linear_combination -hs
  · have hh := (mem_nilradical.mp h).map (complexEval complexVar complexVar_sq)
    apply hne
    simpa [x, y, complexEval] using isNilpotent_iff_eq_zero.mp hh

open OMA.S_mo_325648

private theorem str_eq : str = Spec.map (ofHom (C : ℝ →+* ℝ[X])) := rfl

private theorem str_irreducible : GeometricallyIrreducible str := by
  rw [str_eq, geometricallyIrreducible_iff,
    geometrically_iff_of_commRing_of_isClosedUnderIsomorphisms]
  intro K _ _
  let h := isPullback_SpecMap_of_isPushout _ _ _ _
    (polynomialPushout (algebraMap ℝ K))
  exact h.isoPullback.hom.homeomorph.irreducibleSpace_iff.mp
    (inferInstance : IrreducibleSpace (Spec (CommRingCat.of K[X])))

private theorem sq_over (c : ℝ) : sqMap c ≫ str = str := by
  rw [str_eq, sqMap, ← Spec.map_comp]
  congr 1
  apply hom_ext
  exact eval₂RingHom_comp_C _ _

private theorem positiveMap : sqMap 1 = Spec.map (ofHom (plusSq ℝ)) := by
  rw [sqMap]
  congr 1
  apply hom_ext
  apply RingHom.ext
  intro p
  simp [plusSq, aeval_def, Polynomial.algebraMap_eq]

private theorem negativeMap : sqMap (-1) = Spec.map (ofHom (minusSq ℝ)) := by
  rw [sqMap]
  congr 1
  apply hom_ext
  apply RingHom.ext
  intro p
  simp [minusSq, aeval_def, Polynomial.algebraMap_eq]

private theorem curvePullback :
    IsPullback (Spec.map (ofHom (AdjoinRoot.of (quad ℝ)))) (Spec.map (ofHom (rightVar ℝ)))
      (sqMap 1) (sqMap (-1)) := by
  rw [positiveMap, negativeMap]
  exact isPullback_SpecMap_of_isPushout _ _ _ _ (quadPushout ℝ)

private theorem curve_not_geometric :
    ¬ GeometricallyIrreducible (pullback.fst (sqMap 1) (sqMap (-1)) ≫ str) := by
  intro h
  have he : curvePullback.isoPullback.hom ≫ (pullback.fst (sqMap 1) (sqMap (-1)) ≫ str) =
      Spec.map (ofHom ((AdjoinRoot.of (quad ℝ)).comp (C : ℝ →+* ℝ[X]))) := by
    rw [← Category.assoc, curvePullback.isoPullback_hom_fst, str_eq, ofHom_comp, Spec.map_comp]
  have hg : GeometricallyIrreducible
      (Spec.map (ofHom ((AdjoinRoot.of (quad ℝ)).comp (C : ℝ →+* ℝ[X])))) := by
    rw [← he]
    rw [geometricallyIrreducible_iff] at h ⊢
    let P : MorphismProperty Scheme := geometrically (IrreducibleSpace ·)
    let : P.RespectsIso := MorphismProperty.IsStableUnderBaseChange.respectsIso
    exact (P.cancel_left_of_respectsIso _ _).mpr h
  let f := algebraMap ℝ ℂ
  let q := (quad ℝ).map (mapRingHom f)
  have hq : q = quad ℂ := by simp [q, quad, Polynomial.map_pow]
  have hbad : ¬ IrreducibleSpace (Spec (CommRingCat.of (AdjoinRoot q))) := by
    rw [hq]
    exact complexNotIrreducible
  -- Extend coefficients first in the polynomial ring, then in the quotient.
  have hb := (polynomialPushout f).paste_horiz (adjoinRootPushout (mapRingHom f) (quad ℝ))
  have hs := isPullback_SpecMap_of_isPushout _ _ _ _ hb
  apply hbad
  apply hg.geometrically_irreducibleSpace (Spec.map (ofHom f)) _ _
  simpa only [ofHom_comp] using hs

theorem result :
    GeometricallyIrreducible str ∧ sqMap 1 ≫ str = str ∧ sqMap (-1) ≫ str = str ∧
    IrreducibleSpace ↥(pullback (sqMap 1) (sqMap (-1))) ∧
    ¬ GeometricallyIrreducible (pullback.fst (sqMap 1) (sqMap (-1)) ≫ str) := by
  refine ⟨str_irreducible, sq_over 1, sq_over (-1), ?_, curve_not_geometric⟩
  let : IsDomain (AdjoinRoot (quad ℝ)) := realDomain
  exact curvePullback.isoPullback.hom.homeomorph.irreducibleSpace_iff.mp
    (inferInstance : IrreducibleSpace (Spec (CommRingCat.of (AdjoinRoot (quad ℝ)))))

end OMA.Aux_mo_325648

theorem OMA.solution : type_of% @OMA.S_mo_325648.main := by
  exact OMA.Aux_mo_325648.result
