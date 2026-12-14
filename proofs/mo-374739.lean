import OMAStatements.S_mo_374739

-- Problem: mo-374739: Galois groups of the pencils det(A - x A^T)
-- Upstream: formal-conjectures statements/mo-374739.lean:0 (declaration OMA.S_mo_374739.main)
-- Credit: @yyymess (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-
For every p there is a rational 2p x 2p matrix A whose pencil det(A - x A^T) has Galois group of order 2^p p!.
1. s = X^p - X - 1 (X - 1 for p = 1), L its splitting field, rho_i its roots. Gal(L/Q) = S_p: modulo every prime s has
   at most one double root (and no worse collision), inertia groups generate Gal(L/Q) (Minkowski), and Mathlib has
   the Morse-polynomial criterion (Serre).
2. Choose an integer a and a prime l not dividing disc(L) with l | s(a), l^2 not | s(a): a is a large multiple of disc(L)
   times the resultant of s, s' (so s(a) = -1 modulo every bad prime), shifted by l if l^2 | s(a). If a product of
   rho_i - a over a nonempty S were a square w^2 in L, then for a prime P over l and a suitable Galois conjugate w' we
   get w' in P and w'^2 | s(a), so s(a) in P^2; but P is unramified and l exactly divides s(a).
3. So [L(sqrt(rho_1 - a), ..., sqrt(rho_p - a)) : L] = 2^p.
4. g(z) = s(z + a), C = multiplication by the root on Q[z]/(g), T = trace form. T and Q = TC are symmetric and invertible.
   With P = -T^(-1) and A = [[P, I], [-I, Q]] we get det(A - x A^T) = det((1+x)^2 - (1-x)^2 C), so its roots are
   x = (y-1)/(y+1) with y^2 = rho_i - a, and the splitting field is the field in 3, of degree 2^p p!.
-/

namespace Pen
open Polynomial Matrix

/-! ### The matrix -/

section Mat

variable {n : Type} [Fintype n] [DecidableEq n]

lemma det_block {K : Type*} [Field K] (P Q : Matrix n n K) (α β : K) (hα : α ≠ 0) (hQ : Q.det ≠ 0) :
    (fromBlocks (α • P) (β • (1 : Matrix n n K)) (-(β • (1 : Matrix n n K))) (α • Q)).det =
      (α ^ 2 • (P * Q) + β ^ 2 • (1 : Matrix n n K)).det := by
  have h1 : fromBlocks (α • P) (β • (1 : Matrix n n K)) (-(β • (1 : Matrix n n K))) (α • Q) *
      fromBlocks (α • Q) 0 (β • (1 : Matrix n n K)) 1 =
      fromBlocks (α ^ 2 • (P * Q) + β ^ 2 • (1 : Matrix n n K)) (β • (1 : Matrix n n K)) 0 (α • Q) := by
    rw [fromBlocks_multiply]
    congr 1
    · simp [smul_smul, pow_two]
    · simp
    · simp [smul_smul, mul_comm]
    · simp
  have h2 := congrArg Matrix.det h1
  rw [det_mul, det_fromBlocks_zero₁₂, det_fromBlocks_zero₂₁, det_one, mul_one] at h2
  have h3 : (α • Q).det ≠ 0 := by
    rw [det_smul]; exact mul_ne_zero (pow_ne_zero _ hα) hQ
  exact mul_right_cancel₀ h3 h2

lemma det_block0 {K : Type*} [Field K] (β : K) :
    (fromBlocks (0 : Matrix n n K) (β • (1 : Matrix n n K)) (-(β • (1 : Matrix n n K))) 0).det = β ^ (2 * Fintype.card n) := by
  have h1 : fromBlocks (0 : Matrix n n K) (β • (1 : Matrix n n K)) (-(β • (1 : Matrix n n K))) 0 *
      fromBlocks (0 : Matrix n n K) (-1) 1 0 = fromBlocks (β • (1 : Matrix n n K)) 0 0 (β • (1 : Matrix n n K)) := by
    rw [fromBlocks_multiply]
    congr 1 <;> simp
  have h2 := congrArg Matrix.det h1
  rw [det_mul, det_fromBlocks_zero₂₁, det_smul, det_one, mul_one] at h2
  have e : (fromBlocks (0 : Matrix n n K) (-1) 1 (0 : Matrix n n K)).det = 1 := by
    have hJ : fromBlocks (0 : Matrix n n K) (-1) 1 (0 : Matrix n n K) =
        fromBlocks (1 : Matrix n n K) (-1) 0 1 * fromBlocks (1 : Matrix n n K) 0 1 1 * fromBlocks (1 : Matrix n n K) (-1) 0 1 := by
      rw [fromBlocks_multiply, fromBlocks_multiply]
      congr 1 <;> simp
    rw [hJ, det_mul, det_mul, det_fromBlocks_zero₂₁, det_fromBlocks_zero₁₂]
    simp
  rw [e, mul_one] at h2
  rw [h2, ← pow_add, two_mul]

end Mat

lemma exists_TC {F : Type} [Field F] [CharZero F] (g : F[X]) (hm : g.Monic) (hi : Irreducible g) (h0 : g.coeff 0 ≠ 0) :
    ∃ T C : Matrix (Fin g.natDegree) (Fin g.natDegree) F, Tᵀ = T ∧ T.det ≠ 0 ∧ (T * C)ᵀ = T * C ∧ (T * C).det ≠ 0 ∧ C.charpoly = g := by
  haveI : Fact (Irreducible g) := ⟨hi⟩
  have hg0 : g ≠ 0 := hm.ne_zero
  set pb := AdjoinRoot.powerBasis hg0 with hpb
  have hdim : pb.dim = g.natDegree := AdjoinRoot.powerBasis_dim hg0
  set b : Module.Basis (Fin g.natDegree) F (AdjoinRoot g) := pb.basis.reindex (finCongr hdim) with hb
  set θ : AdjoinRoot g := AdjoinRoot.root g with hθ
  haveI : FiniteDimensional F (AdjoinRoot g) := pb.finite
  haveI : Algebra.IsSeparable F (AdjoinRoot g) := inferInstance
  set C := Algebra.leftMulMatrix b θ with hC
  set T := Algebra.traceMatrix F b with hT
  have hTs : Tᵀ = T := by
    ext i j
    simp only [hT, transpose_apply, Algebra.traceMatrix_apply, Algebra.traceForm_apply, mul_comm]
  have hTd : T.det ≠ 0 := by
    have := Algebra.discr_not_zero_of_basis F b
    rwa [Algebra.discr_def] at this
  have hTC : ∀ i j, (T * C) i j = Algebra.trace F (AdjoinRoot g) (b i * (θ * b j)) := by
    intro i j
    rw [mul_apply]
    have h1 : θ * b j = ∑ k, C k j • b k := by
      conv_lhs => rw [← b.sum_repr (θ * b j)]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hC, Algebra.leftMulMatrix_eq_repr_mul]
    rw [h1, Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hT, Algebra.traceMatrix_apply, Algebra.traceForm_apply, mul_smul_comm, map_smul, smul_eq_mul, mul_comm]
  have hQs : (T * C)ᵀ = T * C := by
    ext i j
    rw [transpose_apply, hTC, hTC]
    congr 1; ring
  have hθ0 : θ ≠ 0 := by
    intro h
    have h1 : aeval θ g = 0 := by rw [hθ, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
    rw [h, ← coeff_zero_eq_aeval_zero'] at h1
    exact h0 ((algebraMap F (AdjoinRoot g)).injective (by rw [h1, map_zero]))
  have hCd : C.det ≠ 0 := by
    rw [hC, ← Algebra.norm_eq_matrix_det b]
    exact Algebra.norm_ne_zero_iff.2 hθ0
  have hQd : (T * C).det ≠ 0 := by rw [det_mul]; exact mul_ne_zero hTd hCd
  have hchar : C.charpoly = g := by
    have h1 : C.charpoly = (Algebra.leftMulMatrix pb.basis pb.gen).charpoly := by
      have hgen : pb.gen = θ := AdjoinRoot.powerBasis_gen hg0
      rw [hgen, hC, hb]
      have : Algebra.leftMulMatrix (pb.basis.reindex (finCongr hdim)) θ =
          (Algebra.leftMulMatrix pb.basis θ).reindex (finCongr hdim) (finCongr hdim) := by
        ext i j
        simp [Algebra.leftMulMatrix_eq_repr_mul]
      rw [this, charpoly_reindex]
    rw [h1, charpoly_leftMulMatrix]
    have : minpoly F pb.gen = g := by
      rw [AdjoinRoot.powerBasis_gen hg0, AdjoinRoot.minpoly_root hg0, hm.leadingCoeff]
      simp
    exact this
  exact ⟨T, C, hTs, hTd, hQs, hQd, hchar⟩

lemma exists_matrix (p : ℕ) (g : ℚ[X]) (hm : g.Monic) (hi : Irreducible g) (hd : g.natDegree = p) (h0 : g.coeff 0 ≠ 0) :
    ∃ A : Matrix (Fin (2 * p)) (Fin (2 * p)) ℚ, ∀ (M : Type) [Field M] [Algebra ℚ M] (x : M),
      (x ≠ 1 → aeval x (OMA.S_mo_374739.pencilPoly A) = (1 - x) ^ (2 * p) * aeval (((1 + x) / (1 - x)) ^ 2) g) ∧
      (x = 1 → aeval x (OMA.S_mo_374739.pencilPoly A) = 2 ^ (2 * p)) := by
  subst hd
  obtain ⟨T, C, hTs, hTd, hQs, hQd, hchar⟩ := exists_TC g hm hi h0
  have hPs : (-T⁻¹)ᵀ = -T⁻¹ := by rw [transpose_neg, transpose_nonsing_inv, hTs]
  have hTu : IsUnit T.det := isUnit_iff_ne_zero.2 hTd
  have hPQ : -T⁻¹ * (T * C) = -C := by
    rw [neg_mul, ← mul_assoc, nonsing_inv_mul _ hTu, one_mul]
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = T * C := ⟨_, rfl⟩
  rw [← hQ] at hQs hQd hPQ
  have hQi : ∀ i j, Q i j = Q j i := fun i j => by
    conv_lhs => rw [← hQs, transpose_apply]
  set e : Fin g.natDegree ⊕ Fin g.natDegree ≃ Fin (2 * g.natDegree) :=
    finSumFinEquiv.trans (finCongr (two_mul _).symm) with he
  set A0 : Matrix (Fin g.natDegree ⊕ Fin g.natDegree) (Fin g.natDegree ⊕ Fin g.natDegree) ℚ :=
    fromBlocks (-T⁻¹) 1 (-1) Q with hA0
  refine ⟨A0.reindex e e, fun M _ _ x => ?_⟩
  set φ := algebraMap ℚ M with hφ
  have hdet : aeval x (OMA.S_mo_374739.pencilPoly (A0.reindex e e)) =
      (fromBlocks ((1 - x) • (-T⁻¹).map φ) ((1 + x) • (1 : Matrix (Fin g.natDegree) (Fin g.natDegree) M))
        (-((1 + x) • (1 : Matrix (Fin g.natDegree) (Fin g.natDegree) M))) ((1 - x) • Q.map φ)).det := by
    unfold OMA.S_mo_374739.pencilPoly
    rw [AlgHom.map_det, ← det_reindex_self e.symm]
    congr 1
    have hAT : A0ᵀ = fromBlocks (-T⁻¹) (-1) 1 Q := by
      rw [hA0, fromBlocks_transpose, hPs, hQs]; simp
    have hsub : ∀ i j, A0 j i = (fromBlocks (-T⁻¹) (-1) 1 Q : Matrix _ _ ℚ) i j := by
      intro i j; rw [← hAT, transpose_apply]
    ext i j
    simp only [reindex_apply, submatrix_apply, AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      transpose_apply, map_sub, map_mul, aeval_X, aeval_C, Equiv.symm_symm, Equiv.symm_apply_apply, hsub]
    have hTi : ∀ i j, T⁻¹ i j = T⁻¹ j i := fun i j => by
      conv_lhs => rw [← transpose_apply T⁻¹, transpose_nonsing_inv, hTs]
    rcases i with i | i <;> rcases j with j | j
    · rw [fromBlocks_apply₁₁, fromBlocks_apply₁₁, fromBlocks_apply₁₁, neg_apply, neg_apply, hTi j i]
      simp; ring
    · by_cases h : i = j
      · subst h; simp [fromBlocks_apply₁₂, fromBlocks_apply₂₁]
      · simp [fromBlocks_apply₁₂, fromBlocks_apply₂₁, one_apply, h, Ne.symm h]
    · by_cases h : i = j
      · subst h; simp [fromBlocks_apply₁₂, fromBlocks_apply₂₁]; ring
      · simp [fromBlocks_apply₁₂, fromBlocks_apply₂₁, one_apply, h, Ne.symm h]
    · rw [fromBlocks_apply₂₂, fromBlocks_apply₂₂, fromBlocks_apply₂₂, hQi j i]
      simp; ring
  have hQd' : (Q.map φ).det ≠ 0 := by
    have : (Q.map φ).det = φ Q.det := (RingHom.map_det φ Q).symm
    rw [this]
    exact (map_ne_zero φ).2 hQd
  constructor
  · intro hx
    have hα : 1 - x ≠ 0 := sub_ne_zero.2 (Ne.symm hx)
    rw [hdet, det_block _ _ _ _ hα hQd']
    have h1 : (-T⁻¹).map φ * Q.map φ = -(C.map φ) := by
      rw [← Matrix.map_mul, hPQ]
      ext i j; simp
    rw [h1]
    have h2 : (1 - x) ^ 2 • -(C.map φ) + (1 + x) ^ 2 • (1 : Matrix (Fin g.natDegree) (Fin g.natDegree) M) =
        (1 - x) ^ 2 • (scalar (Fin g.natDegree) (((1 + x) / (1 - x)) ^ 2) - C.map φ) := by
      ext i j
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul, Matrix.sub_apply, scalar_apply, diagonal_apply, Matrix.one_apply, Matrix.map_apply]
      split_ifs <;> field_simp <;> ring
    rw [h2, det_smul, Fintype.card_fin, ← pow_mul, ← eval_charpoly, charpoly_map, hchar, eval_map_algebraMap]
  · intro hx
    rw [hdet, hx, sub_self, zero_smul, zero_smul, det_block0, Fintype.card_fin]
    norm_num

end Pen

namespace Pen
open IntermediateField

lemma multiquad (n : ℕ) : ∀ (F E : Type) [Field F] [Field E] [Algebra F E] (h2 : (2 : F) ≠ 0) (r : Fin n → F) (y : Fin n → E),
    (∀ i, y i ^ 2 = algebraMap F E (r i)) →
    (∀ S : Finset (Fin n), S.Nonempty → ¬ IsSquare (∏ i ∈ S, r i)) →
    Module.finrank F (adjoin F (Set.range y)) = 2 ^ n := by
  induction n with
  | zero =>
    intro F E _ _ _ _ r y _ _
    have : Set.range y = ∅ := Set.range_eq_empty y
    rw [this, adjoin_empty]
    simp
  | succ n ih =>
    intro F E _ _ _ h2 r y hy hS
    have hr0 : ¬ IsSquare (r 0) := by simpa using hS {0} (Finset.singleton_nonempty _)
    set K := adjoin F {y 0} with hK
    have hint : IsIntegral F (y 0) := ⟨Polynomial.X ^ 2 - Polynomial.C (r 0), Polynomial.monic_X_pow_sub_C _ two_ne_zero, by simp [hy]⟩
    have hmem : y 0 ∈ K := mem_adjoin_simple_self F (y 0)
    set θ : K := ⟨y 0, hmem⟩ with hθ
    have hθ2 : θ ^ 2 = algebraMap F K (r 0) := by
      apply Subtype.ext
      exact hy 0
    have hmin : minpoly F (y 0) = Polynomial.X ^ 2 - Polynomial.C (r 0) := by
      symm
      apply minpoly.eq_of_irreducible_of_monic
      · exact X_pow_sub_C_irreducible_of_prime Nat.prime_two (fun b hb => hr0 ⟨b, by rw [← hb, pow_two]⟩)
      · simp [hy]
      · exact Polynomial.monic_X_pow_sub_C _ two_ne_zero
    have hfin : Module.finrank F K = 2 := by
      rw [hK, adjoin.finrank hint, hmin, Polynomial.natDegree_X_pow_sub_C]
    have hrep : ∀ z : K, ∃ u v : F, z = algebraMap F K u + algebraMap F K v * θ := by
      intro z
      have hz : (z : E) ∈ Algebra.adjoin F {y 0} := by
        rw [← adjoin_simple_toSubalgebra_of_isAlgebraic hint.isAlgebraic]
        exact z.2
      have : ∀ x ∈ Algebra.adjoin F {y 0}, ∃ u v : F, x = algebraMap F E u + algebraMap F E v * y 0 := by
        intro x hx
        induction hx using Algebra.adjoin_induction with
        | mem x hx => exact ⟨0, 1, by simp [Set.mem_singleton_iff.1 hx]⟩
        | algebraMap c => exact ⟨c, 0, by simp⟩
        | add a b _ _ ha hb =>
          obtain ⟨u, v, rfl⟩ := ha
          obtain ⟨u', v', rfl⟩ := hb
          exact ⟨u + u', v + v', by simp only [map_add]; ring⟩
        | mul a b _ _ ha hb =>
          obtain ⟨u, v, rfl⟩ := ha
          obtain ⟨u', v', rfl⟩ := hb
          refine ⟨u * u' + v * v' * r 0, u * v' + v * u', ?_⟩
          simp only [map_add, map_mul, ← hy 0]; ring
      obtain ⟨u, v, h⟩ := this _ hz
      exact ⟨u, v, Subtype.ext h⟩
    have hindep : ∀ u v : F, algebraMap F K u + algebraMap F K v * θ = 0 → u = 0 ∧ v = 0 := by
      intro u v h
      have hv : v = 0 := by
        by_contra hv
        apply hr0
        refine ⟨u / v, ?_⟩
        apply (algebraMap F K).injective
        rw [← hθ2]
        have hv' : algebraMap F K v ≠ 0 := by simpa using hv
        have : θ = -(algebraMap F K u / algebraMap F K v) := by
          field_simp
          linear_combination h
        rw [this, map_mul, map_div₀]; ring
      subst hv
      refine ⟨?_, rfl⟩
      simpa using h
    have key := ih K E (by
        intro h
        apply h2
        apply (algebraMap F K).injective
        rw [map_ofNat, map_zero]; exact h) (fun i => algebraMap F K (r i.succ)) (fun i => y i.succ)
      (fun i => by rw [hy, ← IsScalarTower.algebraMap_apply]) (by
        intro S hSn hsq
        obtain ⟨w, hw⟩ := hsq
        obtain ⟨u, v, rfl⟩ := hrep w
        set c := ∏ i ∈ S, r i.succ with hc
        have e1 : algebraMap F K (u * u + v * v * r 0 - c) + algebraMap F K (2 * u * v) * θ = 0 := by
          rw [← map_prod] at hw
          simp only [map_add, map_sub, map_mul, map_ofNat, ← hθ2]
          rw [hw]; ring
        obtain ⟨a1, a2⟩ := hindep _ _ e1
        have hmap : ∏ i ∈ S.map (Fin.succEmb n), r i = c := by rw [Finset.prod_map]; rfl
        rcases mul_eq_zero.1 a2 with h | h
        · have hu : u = 0 := by
            rcases mul_eq_zero.1 h with h | h
            · exact absurd h h2
            · exact h
          apply hS (insert 0 (S.map (Fin.succEmb n))) (Finset.insert_nonempty _ _)
          rw [Finset.prod_insert (by simp), hmap]
          refine ⟨v * r 0, ?_⟩
          subst hu
          linear_combination - r 0 * a1
        · apply hS (S.map (Fin.succEmb n)) (by simpa using hSn)
          rw [hmap]
          refine ⟨u, ?_⟩
          subst h
          linear_combination - a1)
    have hadj : (adjoin K (Set.range fun i => y (Fin.succ i))).restrictScalars F = adjoin F (Set.range y) := by
      rw [hK, adjoin_adjoin_left]
      congr 1
      ext x
      constructor
      · rintro (h | ⟨i, rfl⟩)
        · exact ⟨0, (Set.mem_singleton_iff.1 h).symm⟩
        · exact ⟨_, rfl⟩
      · rintro ⟨i, rfl⟩
        rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨j, rfl⟩
    rw [← hadj]
    have := Module.finrank_mul_finrank F K (adjoin K (Set.range fun i => y (Fin.succ i)))
    rw [hfin, key] at this
    rw [pow_succ', this]
    rfl

end Pen

namespace Pen
open Polynomial

lemma exists_shift (s : ℤ[X]) (hm : s.Monic) (hd : 0 < s.natDegree) (hsep : (s.map (Int.castRingHom ℚ)).Separable)
    (h0 : s.eval 0 = -1) (hbig : ∀ t : ℤ, 3 ≤ t → 2 ≤ s.eval t) (M : ℤ) (hM : M ≠ 0) :
    ∃ a ℓ : ℤ, Prime ℓ ∧ ¬ ℓ ∣ M ∧ ℓ ∣ s.eval a ∧ ¬ ℓ ^ 2 ∣ s.eval a ∧ ∃ u v : ℤ[X], ∃ D : ℤ, ¬ ℓ ∣ D ∧ s * u + derivative s * v = C D := by
  obtain ⟨u, v, -, -, huv⟩ := exists_mul_add_mul_eq_C_resultant s (derivative s) le_rfl le_rfl (Or.inl hd.ne')
  set D := resultant s (derivative s) with hD
  have hD0 : D ≠ 0 := by
    intro h
    have h1 := resultant_map_map s (derivative s) s.natDegree (derivative s).natDegree (Int.castRingHom ℚ)
    rw [← hD, h, map_zero] at h1
    have h2 := resultant_ne_zero (s.map (Int.castRingHom ℚ)) ((derivative s).map (Int.castRingHom ℚ)) (by
      rw [← derivative_map]; exact hsep)
    rw [natDegree_map_eq_of_injective Int.cast_injective, natDegree_map_eq_of_injective Int.cast_injective] at h2
    exact h2 h1
  set t := 3 * |D| * |M| with ht
  have ht3 : 3 ≤ t := by
    have := Int.one_le_abs hD0
    have := Int.one_le_abs hM
    nlinarith
  have hb := hbig t ht3
  obtain ⟨ℓ, hℓ, hdvd⟩ := Int.exists_prime_and_dvd (n := s.eval t) (by omega)
  have hnt : ¬ ℓ ∣ t := by
    intro h
    have h1 : ℓ ∣ s.eval t - s.eval 0 := (by simpa using h : ℓ ∣ t - 0).trans (sub_dvd_eval_sub t 0 s)
    have h2 : ℓ ∣ 1 := by
      have := (dvd_sub h1 hdvd)
      rw [h0] at this
      simpa using this
    exact hℓ.not_unit (isUnit_of_dvd_one h2)
  have hnD : ¬ ℓ ∣ D := fun h => hnt ((((dvd_abs _ _).2 h).mul_left 3).mul_right _)
  have hnM : ¬ ℓ ∣ M := fun h => hnt (((dvd_abs _ _).2 h).mul_left _)
  have hder : ¬ ℓ ∣ (derivative s).eval t := by
    intro h
    apply hnD
    have := congrArg (eval t) huv
    simp only [eval_add, eval_mul, eval_C] at this
    rw [← this]
    exact dvd_add (hdvd.mul_right _) (h.mul_right _)
  by_cases h2 : ℓ ^ 2 ∣ s.eval t
  · refine ⟨t + ℓ, ℓ, hℓ, hnM, ?_, ?_, u, v, D, hnD, huv⟩
    · have := (by simp : ℓ ∣ (t + ℓ) - t).trans (sub_dvd_eval_sub (t + ℓ) t s)
      simpa using dvd_add this hdvd
    · intro h3
      obtain ⟨k, hk⟩ := s.binomExpansion t ℓ
      rw [hk] at h3
      have h4 : ℓ ^ 2 ∣ (derivative s).eval t * ℓ := by
        have := dvd_sub (dvd_sub h3 h2) (Dvd.intro_left k rfl : ℓ ^ 2 ∣ k * ℓ ^ 2)
        have e : eval t (derivative s) * ℓ = eval t s + eval t (derivative s) * ℓ + k * ℓ ^ 2 - eval t s - k * ℓ ^ 2 := by ring
        rw [e]; exact this
      rw [pow_two] at h4
      exact hder (Int.dvd_of_mul_dvd_mul_right hℓ.ne_zero h4)
  · exact ⟨t, ℓ, hℓ, hnM, hdvd, h2, u, v, D, hnD, huv⟩

open NumberField in
lemma not_mem_sq (L : Type) [Field L] [NumberField L] (ℓ : ℤ) (hℓ : Prime ℓ) (hd : ¬ ℓ ∣ discr L) :
    ∃ P : Ideal (𝓞 L), P.IsPrime ∧ P ≠ ⊥ ∧ (algebraMap ℤ (𝓞 L) ℓ) ∈ P ∧ (algebraMap ℤ (𝓞 L) ℓ) ∉ P ^ 2 := by
  have hun := (not_dvd_discr_iff_isUnramifiedIn L (𝓞 L) hℓ).1 hd
  have hp : (Ideal.span {ℓ}).IsPrime := (Ideal.span_singleton_prime hℓ.ne_zero).2 hℓ
  have hp0 : (Ideal.span {ℓ}) ≠ ⊥ := by simpa using hℓ.ne_zero
  obtain ⟨⟨P, hP1, hP2⟩⟩ := (inferInstance : Nonempty (Ideal.primesOver (Ideal.span {ℓ}) (𝓞 L)))
  have hu := hun P hP1 hP2
  have hmap : (Ideal.span {ℓ}).map (algebraMap ℤ (𝓞 L)) = Ideal.span {algebraMap ℤ (𝓞 L) ℓ} := by
    rw [Ideal.map_span, Set.image_singleton]
  have hle : (Ideal.span {ℓ}).map (algebraMap ℤ (𝓞 L)) ≤ P := Ideal.map_le_of_le_comap (P.over_def (Ideal.span {ℓ})).le
  have hmem : algebraMap ℤ (𝓞 L) ℓ ∈ P := hle (by rw [hmap]; exact Ideal.mem_span_singleton_self _)
  have hP0 : P ≠ ⊥ := by
    rintro rfl
    rw [Ideal.mem_bot, map_eq_zero_iff _ (FaithfulSMul.algebraMap_injective ℤ (𝓞 L))] at hmem
    exact hℓ.ne_zero hmem
  refine ⟨P, hP1, hP0, hmem, fun h => ?_⟩
  have he : P.ramificationIdx ℤ = 1 := Ideal.ramificationIdx_eq_one P ℤ
  rw [← Ideal.ramificationIdx'_eq_ramificationIdx (Ideal.span {ℓ}) P hp0] at he
  refine (Ideal.ramificationIdx'_ne_one_iff hle).2 ?_ he
  rw [hmap, Ideal.span_le, Set.singleton_subset_iff]
  exact h

end Pen

namespace Pen
open NumberField Ideal

lemma iSup_inertia (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] :
    ⨆ m : MaximalSpectrum (𝓞 L), m.asIdeal.inertia Gal(L/ℚ) = ⊤ := by
  set H : Subgroup Gal(L/ℚ) := ⨆ m : MaximalSpectrum (𝓞 L), m.asIdeal.inertia Gal(L/ℚ) with hH
  set F : IntermediateField ℚ L := FixedPoints.intermediateField H with hF
  have hGF : IsGaloisGroup H F L := IsGaloisGroup.subgroup Gal(L/ℚ) ℚ L H
  have hGO : IsGaloisGroup H (𝓞 F) (𝓞 L) := IsGaloisGroup.of_isFractionRing H (𝓞 F) (𝓞 L) F L
  by_contra hne
  have hfr : Module.finrank ℚ F ≠ 1 := by
    intro h
    apply hne
    have h1 : Module.finrank F L = Nat.card H := IsGaloisGroup.finrank_fixedPoints_eq_card_subgroup (G := Gal(L/ℚ)) (K := ℚ) (L := L) H
    have h2 := Module.finrank_mul_finrank ℚ F L
    rw [h, one_mul, h1] at h2
    apply Subgroup.eq_top_of_card_eq
    rw [h2, IsGalois.card_aut_eq_finrank]
  obtain ⟨P, hP, hram⟩ := NumberField.exists_not_isUnramifiedAt_int (K := F) (𝒪 := 𝓞 F) hfr
  apply hram
  obtain ⟨⟨Q, hQ1, hQ2⟩⟩ := (inferInstance : Nonempty (Ideal.primesOver P (𝓞 L)))
  have hP0 : P ≠ ⊥ := Ring.ne_bot_of_isMaximal_of_not_isField hP (RingOfIntegers.not_isField F)
  have hQ0 : Q ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot hP0 Q
  have hQm : Q.IsMaximal := hQ1.isMaximal hQ0
  have hp : (P.under ℤ).IsPrime := inferInstance
  have : Q.LiesOver (P.under ℤ) := Ideal.LiesOver.trans Q P (P.under ℤ)
  have hp0 : P.under ℤ ≠ ⊥ := Ideal.IsMaximal.ne_bot_of_isIntegral_int _
  have e1 : Nat.card (Q.inertia Gal(L/ℚ)) = Q.ramificationIdx ℤ := by
    rw [Ideal.card_inertia_eq_ramificationIdxIn (P.under ℤ) Q, Ideal.ramificationIdxIn_eq_ramificationIdx (P.under ℤ) Q Gal(L/ℚ)]
  have e2 : Nat.card (Q.inertia H) = Q.ramificationIdx (𝓞 F) := by
    rw [Ideal.card_inertia_eq_ramificationIdxIn P Q, Ideal.ramificationIdxIn_eq_ramificationIdx P Q H]
  have hle : Q.inertia Gal(L/ℚ) ≤ H := le_iSup (fun m : MaximalSpectrum (𝓞 L) => m.asIdeal.inertia Gal(L/ℚ)) ⟨Q, hQm⟩
  have e3 : Nat.card (Q.inertia H) = Nat.card (Q.inertia Gal(L/ℚ)) := by
    rw [← Nat.card_congr (Subgroup.subgroupOfEquivOfLe hle).toEquiv]
    rfl
  have e4 := Ideal.ramificationIdx_tower (R := ℤ) P Q
  rw [← e1, ← e3, e2] at e4
  have hpos : 0 < Q.ramificationIdx (𝓞 F) := Ideal.ramificationIdx_pos Q (𝓞 F)
  rw [← Ideal.ramificationIdx_eq_one_iff]
  exact (right_eq_mul₀ hpos.ne').1 e4

end Pen

namespace Pen
open Polynomial

/-- Reductions of the Selmer polynomial have at most one collision. -/
lemma selmer_roots {k : Type*} [Field k] (n : ℕ) (hn : 2 ≤ n)
    (hs : ((X ^ n - X - 1 : ℤ[X]).map (algebraMap ℤ k)).Splits) :
    n ≤ ((X ^ n - X - 1 : ℤ[X]).rootSet k).ncard + 1 := by
  classical
  set f : k[X] := (X ^ n - X - 1 : ℤ[X]).map (algebraMap ℤ k) with hf
  have hfe : f = X ^ n - X - 1 := by simp [hf]
  have hdeg : f.natDegree = n := by
    rw [hfe, show (X ^ n - X - 1 : k[X]) = X ^ n - (X + C 1) by rw [C_1]; ring]
    rw [natDegree_sub_eq_left_of_natDegree_lt, natDegree_X_pow]
    rw [natDegree_X_pow, natDegree_X_add_C]; omega
  have hf0 : f ≠ 0 := by
    intro h; rw [h, natDegree_zero] at hdeg; omega
  have hcard : f.roots.card = n := by
    rw [← hdeg]; exact (splits_iff_card_roots.1 hs)
  have hd : derivative f = C (n : k) * X ^ (n - 1) - 1 := by
    rw [hfe, derivative_sub, derivative_sub, derivative_X_pow, derivative_X, derivative_one, sub_zero]
  have hd2 : derivative (derivative f) = C ((n : k) * ((n - 1 : ℕ) : k)) * X ^ (n - 2) := by
    rw [hd]
    simp only [derivative_sub, derivative_mul, derivative_C, zero_mul, zero_add, derivative_X_pow, derivative_one, sub_zero]
    rw [C_mul, show n - 1 - 1 = n - 2 by omega]; simp [mul_assoc]
  have hrel : ∀ x ∈ f.roots, 2 ≤ f.roots.count x → (n : k) * x ^ (n - 1) = 1 ∧ x ^ n = x + 1 := by
    intro x hx h
    rw [count_roots] at h
    have h1 : f.IsRoot x := (mem_roots hf0).1 hx
    have h2 : (derivative f).IsRoot x := by
      have := (one_lt_rootMultiplicity_iff_isRoot hf0).1 (by omega : 1 < rootMultiplicity x f)
      exact this.2
    rw [IsRoot.def, hd] at h2
    rw [IsRoot.def, hfe] at h1
    simp only [eval_sub, eval_mul, eval_C, eval_pow, eval_X, eval_one] at h1 h2
    exact ⟨by linear_combination h2, by linear_combination h1⟩
  have hpow : ∀ x : k, x ^ n = x ^ (n - 1) * x := fun x => by rw [← pow_succ]; congr 1; omega
  have hn1 : ((n - 1 : ℕ) : k) = (n : k) - 1 := by rw [Nat.cast_sub (by omega)]; simp
  have hlin : ∀ x ∈ f.roots, 2 ≤ f.roots.count x → ((n : k) - 1) * x = -n ∧ (n : k) - 1 ≠ 0 ∧ (n : k) ≠ 0 ∧ x ≠ 0 := by
    intro x hx h
    obtain ⟨h1, h2⟩ := hrel x hx h
    rw [hpow] at h2
    have h3 : ((n : k) - 1) * x = -n := by linear_combination x * h1 - n * h2
    have hnn : (n : k) ≠ 0 := by rintro h; rw [h, zero_mul] at h1; exact zero_ne_one h1
    have h4 : (n : k) - 1 ≠ 0 := by
      intro h; rw [h, zero_mul] at h3; exact hnn (by linear_combination h3)
    refine ⟨h3, h4, hnn, ?_⟩
    rintro rfl
    rw [mul_zero] at h3; exact hnn (by linear_combination h3)
  have hcnt : ∀ x ∈ f.roots, f.roots.count x ≤ 2 := by
    intro x hx
    by_contra! h
    obtain ⟨h1, h2, h3, h4⟩ := hlin x hx (by omega)
    rw [count_roots] at h
    have h5 : (X - C x) ^ 3 ∣ f := (le_rootMultiplicity_iff hf0).1 h
    obtain ⟨q, hq⟩ := h5
    have h6 : (derivative (derivative f)).eval x = 0 := by
      rw [hq]; simp [derivative_mul, derivative_pow]
    rw [hd2, eval_mul, eval_C, eval_pow, eval_X, hn1] at h6
    exact mul_ne_zero (mul_ne_zero h3 h2) (pow_ne_zero _ h4) h6
  have hset : (X ^ n - X - 1 : ℤ[X]).rootSet k = (f.roots.toFinset : Set k) := rfl
  rw [hset, Set.ncard_coe_finset]
  by_cases hex : ∃ x ∈ f.roots.toFinset, 2 ≤ f.roots.count x
  · obtain ⟨x0, hx0, h0⟩ := hex
    have hother : ∀ y ∈ f.roots.toFinset.erase x0, f.roots.count y ≤ 1 := by
      intro y hy
      rw [Finset.mem_erase, Multiset.mem_toFinset] at hy
      rw [Multiset.mem_toFinset] at hx0
      by_contra! h
      obtain ⟨a1, a2, -, -⟩ := hlin x0 hx0 h0
      obtain ⟨b1, -, -, -⟩ := hlin y hy.2 h
      exact hy.1 (mul_left_cancel₀ a2 (by rw [a1, b1]))
    have h1 := Multiset.toFinset_sum_count_eq f.roots
    rw [hcard, ← Finset.add_sum_erase _ _ hx0] at h1
    have h2 := Finset.sum_le_card_nsmul _ _ 1 hother
    rw [Finset.card_erase_of_mem hx0, smul_eq_mul, mul_one] at h2
    have h3 := hcnt x0 (Multiset.mem_toFinset.1 hx0)
    have h4 : 0 < f.roots.toFinset.card := Finset.card_pos.2 ⟨x0, hx0⟩
    omega
  · push Not at hex
    have h1 := Multiset.toFinset_sum_count_eq f.roots
    have h2 := Finset.sum_le_card_nsmul f.roots.toFinset (fun x => f.roots.count x) 1 (fun x hx => by have := hex x hx; omega)
    rw [smul_eq_mul, mul_one] at h2
    omega

end Pen

namespace Pen
open Polynomial NumberField

lemma sel_eq (R : Type*) [CommRing R] (n : ℕ) : (X ^ n - X - 1 : R[X]) = X ^ n - (X + C 1) := by rw [C_1]; ring

lemma sel_monic (R : Type*) [CommRing R] [Nontrivial R] (n : ℕ) (hn : 2 ≤ n) : (X ^ n - X - 1 : R[X]).Monic := by
  rw [sel_eq]
  apply monic_X_pow_sub
  rw [degree_X_add_C]; exact_mod_cast hn

lemma sel_deg (R : Type*) [CommRing R] [Nontrivial R] (n : ℕ) (hn : 2 ≤ n) : (X ^ n - X - 1 : R[X]).natDegree = n := by
  rw [sel_eq]
  rw [natDegree_sub_eq_left_of_natDegree_lt, natDegree_X_pow]
  rw [natDegree_X_pow, natDegree_X_add_C]; omega

/-- The Selmer polynomial has full Galois group. -/
lemma selmer_finrank (n : ℕ) (hn : 2 ≤ n) (L : Type) [Field L] [NumberField L] [IsGalois ℚ L]
    [IsSplittingField ℚ L (X ^ n - X - 1)] :
    Module.finrank ℚ L = n.factorial := by
  classical
  set f : ℚ[X] := X ^ n - X - 1 with hf
  set s : ℤ[X] := X ^ n - X - 1 with hs
  have hsf : s.map (algebraMap ℤ ℚ) = f := by simp [hs, hf]
  have hirr : Irreducible f := X_pow_sub_X_sub_one_irreducible_rat (by omega)
  have hmon : s.Monic := sel_monic ℤ n hn
  have hfm : f.Monic := sel_monic ℚ n hn
  have hfdeg : f.natDegree = n := sel_deg ℚ n hn
  have hLf : (f.map (algebraMap ℚ L)).Splits := IsSplittingField.splits L f
  have hLs : (s.map (algebraMap ℤ L)).Splits := by
    rw [IsScalarTower.algebraMap_eq ℤ ℚ L, ← Polynomial.map_map, hsf]
    exact hLf
  have hinj : Function.Injective (algebraMap (𝓞 L) L) := FaithfulSMul.algebraMap_injective _ _
  have hmap : (s.map (algebraMap ℤ (𝓞 L))).map (algebraMap (𝓞 L) L) = s.map (algebraMap ℤ L) := by
    rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq]
  have hOs : (s.map (algebraMap ℤ (𝓞 L))).Splits := by
    apply Splits.of_splits_map_of_injective (i := algebraMap (𝓞 L) L) hinj
    · rw [hmap]; exact hLs
    · intro a ha
      rw [hmap, mem_roots (hmon.map _).ne_zero, IsRoot.def, eval_map_algebraMap] at ha
      exact ⟨⟨a, s, hmon, by rwa [aeval_def] at ha⟩, rfl⟩
  have hrs : s.rootSet L = f.rootSet L := by
    unfold rootSet aroots
    rw [← hsf, Polynomial.map_map, ← IsScalarTower.algebraMap_eq]
  have hcardL : (f.rootSet L).ncard = n := by
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, card_rootSet_eq_natDegree hirr.separable hLf, hfdeg]
  have hcardO : (s.rootSet (𝓞 L)).ncard = n := by
    rw [← hcardL, ← hrs]
    have h1 := hOs.image_rootSet_of_map_ne_zero (IsScalarTower.toAlgHom ℤ (𝓞 L) L) (hmon.map _).ne_zero
    rw [← h1]
    exact (Set.ncard_image_of_injective _ hinj).symm
  have : MulAction.IsPretransitive Gal(L/ℚ) (s.rootSet (𝓞 L)) := by
    have hmin : ∀ x : s.rootSet (𝓞 L), minpoly ℚ ((x : 𝓞 L) : L) = f := by
      intro x
      symm
      apply minpoly.eq_of_irreducible_of_monic hirr _ hfm
      have h1 := (mem_rootSet.1 x.2).2
      have h2 := congrArg (algebraMap (𝓞 L) L) h1
      rw [map_zero, ← aeval_algebraMap_apply] at h2
      rw [← hsf, aeval_map_algebraMap]
      exact h2
    refine ⟨fun x y => ?_⟩
    obtain ⟨σ, hσ⟩ := (Normal.minpoly_eq_iff_mem_orbit L).1 ((hmin y).trans (hmin x).symm)
    refine ⟨σ, Subtype.ext (hinj ?_)⟩
    exact hσ
  have hsurj := hOs.surjective_toPermHom_of_iSup_inertia_eq_top (G := Gal(L/ℚ)) (by
    intro m
    rw [hcardO]
    letI := Ideal.Quotient.field m.asIdeal
    have hsp : (s.map (algebraMap ℤ (𝓞 L ⧸ m.asIdeal))).Splits := by
      rw [IsScalarTower.algebraMap_eq ℤ (𝓞 L) (𝓞 L ⧸ m.asIdeal), ← Polynomial.map_map]
      exact hOs.map _
    exact selmer_roots n hn hsp) (iSup_inertia L)
  apply le_antisymm
  · have e : Module.finrank ℚ L = Module.finrank ℚ f.SplittingField := (IsSplittingField.algEquiv L f).toLinearEquiv.finrank_eq
    haveI : Fact ((f.map (algebraMap ℚ L)).Splits) := ⟨hLf⟩
    rw [e, ← Gal.card_of_separable hirr.separable]
    have h1 := Nat.card_le_card_of_injective _ (Gal.galActionHom_injective f L)
    rw [Nat.card_perm, Nat.card_coe_set_eq, hcardL] at h1
    exact h1
  · rw [← IsGalois.card_aut_eq_finrank]
    have h1 := Nat.card_le_card_of_surjective _ hsurj
    rw [Nat.card_perm, Nat.card_coe_set_eq, hcardO] at h1
    exact h1

end Pen

namespace Pen
open Polynomial NumberField

lemma not_square (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (s : ℤ[X]) (hmon : s.Monic) (n : ℕ)
    (hirr : Irreducible (s.map (algebraMap ℤ ℚ))) (ρ : Fin n → L)
    (hρ : s.map (algebraMap ℤ L) = ∏ i, (X - C (ρ i))) (a ℓ : ℤ) (hℓ : Prime ℓ) (hd : ¬ ℓ ∣ discr L)
    (h1 : ℓ ∣ s.eval a) (h2 : ¬ ℓ ^ 2 ∣ s.eval a) (S : Finset (Fin n)) (hS : S.Nonempty) :
    ¬ IsSquare (∏ i ∈ S, (ρ i - (a : L))) := by
  classical
  rintro ⟨w, hw⟩
  obtain ⟨P, hP, hP0, hm, hm2⟩ := not_mem_sq L ℓ hℓ hd
  have hinj : Function.Injective (algebraMap (𝓞 L) L) := FaithfulSMul.algebraMap_injective _ _
  have hroot : ∀ i, aeval (ρ i) s = 0 := by
    intro i
    rw [aeval_def, ← eval_map, hρ, eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  have hint : ∀ i, IsIntegral ℤ (ρ i) := fun i => ⟨s, hmon, hroot i⟩
  set r : Fin n → 𝓞 L := fun i => ⟨ρ i, hint i⟩ with hr
  have hrρ : ∀ i, algebraMap (𝓞 L) L (r i) = ρ i := fun i => rfl
  have hwint : IsIntegral ℤ w := by
    have : IsIntegral ℤ (w ^ 2) := by
      rw [pow_two, ← hw]
      exact IsIntegral.prod _ fun i _ => (hint i).sub isIntegral_algebraMap
    exact IsIntegral.of_pow two_pos this
  set W : 𝓞 L := ⟨w, hwint⟩ with hW
  have hWw : algebraMap (𝓞 L) L W = w := rfl
  have hprod : ∏ i ∈ S, (r i - (a : 𝓞 L)) = W * W := by
    apply hinj
    rw [map_prod, map_mul, hWw, ← hw]
    exact Finset.prod_congr rfl fun i _ => by rw [map_sub, hrρ, map_intCast]
  have hsa : ((s.eval a : ℤ) : 𝓞 L) = ∏ i, ((a : 𝓞 L) - r i) := by
    apply hinj
    rw [map_prod, map_intCast]
    have this : ((s.eval a : ℤ) : L) = ∏ i, ((a : L) - ρ i) := by
      have h := eval₂_at_apply (algebraMap ℤ L) a (p := s)
      rw [← eval_map, hρ, eval_prod] at h
      simp only [eval_sub, eval_X, eval_C, eq_intCast] at h
      exact h.symm
    rw [this]
    exact Finset.prod_congr rfl fun i _ => by rw [map_sub, hrρ, map_intCast]
  have hsP : ((s.eval a : ℤ) : 𝓞 L) ∈ P := by
    obtain ⟨m, hm'⟩ := h1
    rw [hm', Int.cast_mul]
    exact P.mul_mem_right _ (by simpa using hm)
  have hsP2 : ((s.eval a : ℤ) : 𝓞 L) ∉ P ^ 2 := by
    intro h
    obtain ⟨m, hm'⟩ := h1
    have hcop : IsCoprime (ℓ ^ 2) (s.eval a) ∨ ∃ u v : ℤ, u * ℓ ^ 2 + v * s.eval a = ℓ := by
      right
      have hlm : ¬ ℓ ∣ m := by
        rintro ⟨k, rfl⟩
        exact h2 ⟨k, by rw [hm']; ring⟩
      obtain ⟨u, v, huv⟩ := (hℓ.irreducible.coprime_iff_not_dvd.2 hlm)
      exact ⟨u, v, by rw [hm']; linear_combination ℓ * huv⟩
    rcases hcop with ⟨u, v, huv⟩ | ⟨u, v, huv⟩
    · apply hm2
      have : (algebraMap ℤ (𝓞 L)) ℓ = ((ℓ * u : ℤ) : 𝓞 L) * ((ℓ : ℤ) : 𝓞 L) ^ 2 + ((ℓ * v : ℤ) : 𝓞 L) * ((s.eval a : ℤ) : 𝓞 L) := by
        have h3 := congrArg (fun z : ℤ => ((ℓ * z : ℤ) : 𝓞 L)) huv
        push_cast at h3 ⊢
        rw [eq_intCast]
        linear_combination - h3
      rw [this]
      exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.pow_mem_pow (by simpa using hm) 2)) (Ideal.mul_mem_left _ _ h)
    · apply hm2
      have : (algebraMap ℤ (𝓞 L)) ℓ = ((u : ℤ) : 𝓞 L) * ((ℓ : ℤ) : 𝓞 L) ^ 2 + ((v : ℤ) : 𝓞 L) * ((s.eval a : ℤ) : 𝓞 L) := by
        have h3 := congrArg (fun z : ℤ => ((z : ℤ) : 𝓞 L)) huv
        push_cast at h3 ⊢
        rw [eq_intCast]
        linear_combination - h3
      rw [this]
      exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.pow_mem_pow (by simpa using hm) 2)) (Ideal.mul_mem_left _ _ h)
  obtain ⟨j, -, hj⟩ := (hP.prod_mem_iff).1 (hsa ▸ hsP)
  obtain ⟨i, hi⟩ := hS
  have hmin : ∀ k, minpoly ℚ (ρ k) = s.map (algebraMap ℤ ℚ) := by
    intro k
    symm
    apply minpoly.eq_of_irreducible_of_monic hirr _ (hmon.map _)
    rw [aeval_map_algebraMap]; exact hroot k
  obtain ⟨σ, hσ⟩ := (Normal.minpoly_eq_iff_mem_orbit L).1 ((hmin j).trans (hmin i).symm)
  set φ : 𝓞 L →+* 𝓞 L := MulSemiringAction.toRingHom Gal(L/ℚ) (𝓞 L) σ with hφ
  have hφi : φ (r i) = r j := by
    apply hinj
    exact hσ
  have hφa : ∀ z : ℤ, φ (z : 𝓞 L) = z := fun z => map_intCast φ z
  have hW2 : φ W * φ W = φ (∏ k ∈ S, (r k - (a : 𝓞 L))) := by rw [hprod, map_mul]
  have hWP : φ W ∈ P := by
    have : φ W * φ W ∈ P := by
      rw [hW2, map_prod, ← Finset.mul_prod_erase _ _ hi, map_sub, hφi, hφa]
      apply Ideal.mul_mem_right
      rw [← neg_sub]
      exact P.neg_mem_iff.2 hj
    exact (hP.mem_or_mem this).elim id id
  apply hsP2
  have e : ((s.eval a : ℤ) : 𝓞 L) = φ W ^ 2 * ((-1) ^ n * ∏ k ∈ Finset.univ \ S, φ (r k - (a : 𝓞 L))) := by
    rw [← hφa, hsa, pow_two, hW2, map_prod, map_prod]
    have e1 : ∏ k, φ ((a : 𝓞 L) - r k) = (-1) ^ n * ∏ k, φ (r k - (a : 𝓞 L)) := by
      have : ((-1 : 𝓞 L)) ^ n = ∏ _k : Fin n, (-1 : 𝓞 L) := by simp
      rw [this, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun k _ => by rw [← neg_sub, map_neg]; ring
    rw [e1, ← Finset.prod_sdiff (Finset.subset_univ S)]
    ring
  rw [e]
  exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hWP 2)

end Pen

namespace Pen
open Polynomial NumberField IntermediateField

lemma gal_card (K E : Type) [Field K] [CharZero K] [Field E] [Algebra K E] [IsAlgClosed E] (F : K[X]) :
    Nat.card F.Gal = Module.finrank K (adjoin K (F.rootSet E)) := by
  have hsplE : (F.map (algebraMap K E)).Splits := IsAlgClosed.splits _
  have := adjoin_rootSet_isSplittingField hsplE
  have hG : IsGalois K F.SplittingField := { to_normal := Normal.of_isSplittingField F }
  have e3 : Nat.card F.Gal = Module.finrank K F.SplittingField := IsGalois.card_aut_eq_finrank K F.SplittingField
  rw [e3]
  exact (IsSplittingField.algEquiv (adjoin K (F.rootSet E)) F).toLinearEquiv.finrank_eq.symm

lemma core (p : ℕ) (hp : 1 ≤ p) (s : ℤ[X]) (hmon : s.Monic) (hdeg : s.natDegree = p)
    (hirr : Irreducible (s.map (algebraMap ℤ ℚ)))
    (h0 : s.eval 0 = -1) (hbig : ∀ t : ℤ, 3 ≤ t → 2 ≤ s.eval t)
    (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] [IsSplittingField ℚ L (s.map (algebraMap ℤ ℚ))]
    (hL : Module.finrank ℚ L = p.factorial) :
    ∃ A : Matrix (Fin (2 * p)) (Fin (2 * p)) ℚ, Nat.card (OMA.S_mo_374739.pencilPoly A).Gal = 2 ^ p * p.factorial := by
  classical
  set f : ℚ[X] := s.map (algebraMap ℤ ℚ) with hf
  have hfm : f.Monic := hmon.map _
  have hfdeg : f.natDegree = p := by rw [hf, hmon.natDegree_map, hdeg]
  have hLf : (f.map (algebraMap ℚ L)).Splits := IsSplittingField.splits L f
  obtain ⟨a, ℓ, hℓ, hℓd, h1, h2, -⟩ := exists_shift s hmon (by omega) hirr.separable h0 hbig (discr L) (discr_ne_zero L)
  -- enumerate the roots
  set q : L[X] := f.map (algebraMap ℚ L) with hq
  have hqm : q.Monic := hfm.map _
  have hqd : q.natDegree = p := by rw [hq, hfm.natDegree_map, hfdeg]
  have hqc : q.roots.card = p := by
    rw [← hLf.natDegree_eq_card_roots, hqd]
  have hnd : q.roots.Nodup := nodup_roots hirr.separable.map
  have hRc : q.roots.toFinset.card = p := by rw [Multiset.toFinset_card_of_nodup hnd, hqc]
  set e : Fin p ≃ q.roots.toFinset := (q.roots.toFinset.equivFinOfCardEq hRc).symm with he
  set ρ : Fin p → L := fun i => (e i : L) with hρ
  have hqp : q = ∏ i, (X - C (ρ i)) := by
    have e1 : (q.roots.map fun x => X - C x).prod = q :=
      prod_multiset_X_sub_C_of_monic_of_roots_card_eq hqm (by rw [hqc, hqd])
    have e2 : ∏ x ∈ q.roots.toFinset, (X - C x) = q := by
      conv_rhs => rw [← e1]
      rw [Finset.prod, Multiset.toFinset_val, Multiset.dedup_eq_self.2 hnd]
    conv_lhs => rw [← e2, ← Finset.prod_coe_sort]
    exact (Equiv.prod_comp e (fun x : q.roots.toFinset => (X - C (x : L)))).symm
  have hsq : s.map (algebraMap ℤ L) = q := by
    rw [hq, hf, Polynomial.map_map, ← IsScalarTower.algebraMap_eq]
  have hns := not_square L s hmon p hirr ρ (hsq.trans hqp) a ℓ hℓ hℓd h1 h2
  have hroot : ∀ x : L, q.IsRoot x ↔ ∃ i, ρ i = x := by
    intro x
    rw [← mem_roots hqm.ne_zero, ← Multiset.mem_toFinset]
    constructor
    · intro h
      exact ⟨e.symm ⟨x, h⟩, by simp [hρ]⟩
    · rintro ⟨i, rfl⟩
      exact (e i).2
  -- the tower
  let E := AlgebraicClosure L
  have hex : ∀ i, ∃ y : E, y ^ 2 = algebraMap L E (ρ i - a) := fun i => IsAlgClosed.exists_pow_nat_eq _ two_pos
  choose y hy using hex
  have hN := multiquad p L E two_ne_zero (fun i => ρ i - a) y hy hns
  -- the matrix
  set g : ℚ[X] := taylor (a : ℚ) f with hg
  have hgm : g.Monic := by
    rw [Monic, hg, leadingCoeff_taylor]; exact hfm
  have hgi : Irreducible g := by
    have := (MulEquiv.irreducible_iff (taylorEquiv (a : ℚ))).2 hirr
    exact this
  have hgd : g.natDegree = p := by rw [hg, natDegree_taylor, hfdeg]
  have hg0 : g.coeff 0 ≠ 0 := by
    rw [hg, taylor_coeff_zero, hf]
    intro h
    have h3 : ((s.eval a : ℤ) : ℚ) = 0 := by
      have := eval_intCast_map (algebraMap ℤ ℚ) s a
      rw [this] at h
      simpa using h
    have h4 : s.eval a = 0 := by exact_mod_cast h3
    exact h2 (h4 ▸ dvd_zero _)
  obtain ⟨A, hA⟩ := exists_matrix p g hgm hgi hgd hg0
  refine ⟨A, ?_⟩
  set F := OMA.S_mo_374739.pencilPoly A with hF
  have hF0 : F ≠ 0 := by
    intro h
    have := (hA ℚ 1).2 rfl
    rw [h, map_zero] at this
    exact pow_ne_zero _ two_ne_zero this.symm
  have hgE : ∀ z : E, aeval z g = 0 ↔ ∃ i, z = algebraMap L E (ρ i - a) := by
    intro z
    have e1 : aeval z g = aeval (z + algebraMap L E a) f := by
      rw [hg, taylor_apply, aeval_comp]
      simp
    have e2 : aeval (z + algebraMap L E a) f = ∏ i, (z + algebraMap L E a - algebraMap L E (ρ i)) := by
      rw [← aeval_map_algebraMap L, ← hq, hqp, map_prod]
      simp
    rw [e1, e2, Finset.prod_eq_zero_iff]
    constructor
    · rintro ⟨i, -, hi⟩
      exact ⟨i, by rw [map_sub]; linear_combination hi⟩
    · rintro ⟨i, rfl⟩
      exact ⟨i, Finset.mem_univ i, by rw [map_sub]; ring⟩
  have hFE : ∀ x : E, aeval x F = 0 ↔ x ≠ 1 ∧ ∃ i, ((1 + x) / (1 - x)) ^ 2 = algebraMap L E (ρ i - a) := by
    intro x
    by_cases hx : x = 1
    · rw [(hA E x).2 hx]
      simp [hx]
    · rw [(hA E x).1 hx, mul_eq_zero, hgE]
      have : (1 - x) ^ (2 * p) ≠ 0 := pow_ne_zero _ (sub_ne_zero.2 (Ne.symm hx))
      simp [this, hx]
  set N := adjoin L (Set.range y) with hNd
  have hmain : adjoin ℚ (F.rootSet E) = N.restrictScalars ℚ := by
    apply le_antisymm
    · rw [adjoin_le_iff]
      intro x hx
      obtain ⟨hx1, i, hi⟩ := (hFE x).1 (mem_rootSet.1 hx).2
      have hyN : y i ∈ N := subset_adjoin _ _ ⟨i, rfl⟩
      have hzN : (1 + x) / (1 - x) ∈ N := by
        rw [← hy i] at hi
        rcases sq_eq_sq_iff_eq_or_eq_neg.1 hi with h | h
        · rw [h]; exact hyN
        · rw [h]; exact N.neg_mem hyN
      have h1x : 1 - x ≠ 0 := sub_ne_zero.2 (Ne.symm hx1)
      obtain ⟨z, hz⟩ : ∃ z, z = (1 + x) / (1 - x) := ⟨_, rfl⟩
      rw [← hz] at hzN
      have hz1 : z * (1 - x) = 1 + x := by rw [hz, div_mul_cancel₀ _ h1x]
      have hz2 : z + 1 ≠ 0 := by
        intro h
        have : (2 : E) = 0 := by linear_combination (1 - x) * h - hz1
        exact two_ne_zero this
      have hxz : x = (z - 1) / (z + 1) := by
        rw [eq_div_iff hz2]; linear_combination - hz1
      change x ∈ N
      rw [hxz]
      exact N.div_mem (N.sub_mem hzN N.one_mem) (N.add_mem hzN N.one_mem)
    · set M := adjoin ℚ (F.rootSet E) with hM
      have hyM : ∀ i, y i ∈ M := by
        intro i
        by_cases hy1 : y i + 1 = 0
        · have : y i = -1 := by linear_combination hy1
          rw [this]; exact M.neg_mem M.one_mem
        · obtain ⟨x, hx⟩ : ∃ x, x = (y i - 1) / (y i + 1) := ⟨_, rfl⟩
          have hx0 : x * (y i + 1) = y i - 1 := by rw [hx, div_mul_cancel₀ _ hy1]
          have hxne : 1 - x ≠ 0 := by
            intro h
            have : (2 : E) = 0 := by linear_combination (y i + 1) * h + hx0
            exact two_ne_zero this
          have hxz : (1 + x) / (1 - x) = y i := by
            rw [div_eq_iff hxne]; linear_combination hx0
          have hxM : x ∈ M := by
            apply subset_adjoin
            rw [mem_rootSet]
            refine ⟨hF0, (hFE x).2 ⟨fun h => hxne (by rw [h, sub_self]), i, ?_⟩⟩
            rw [hxz, hy]
          rw [← hxz]
          exact M.div_mem (M.add_mem M.one_mem hxM) (M.sub_mem M.one_mem hxM)
      have hρM : ∀ i, algebraMap L E (ρ i) ∈ M := by
        intro i
        have : algebraMap L E (ρ i) = y i ^ 2 + ((a : ℤ) : E) := by
          rw [hy, map_sub, map_intCast]; ring
        rw [this]
        exact add_mem (pow_mem (hyM i) 2) (intCast_mem M a)
      have hLM : ∀ x : L, algebraMap L E x ∈ M := by
        intro x
        have htop : adjoin ℚ (f.rootSet L) = ⊤ := (isSplittingField_iff_intermediateField.1 ‹IsSplittingField ℚ L f›).2
        have hx : x ∈ adjoin ℚ (f.rootSet L) := by rw [htop]; trivial
        have hle : adjoin ℚ (f.rootSet L) ≤ M.comap (IsScalarTower.toAlgHom ℚ L E) := by
          rw [adjoin_le_iff]
          intro z hz
          have hz2 := (mem_rootSet.1 hz).2
          rw [aeval_def, ← eval_map, ← hq] at hz2
          obtain ⟨i, rfl⟩ := (hroot z).1 hz2
          exact hρM i
        exact hle hx
      have hNM : N ≤ M.toSubfield.toIntermediateField hLM := by
        rw [hNd, adjoin_le_iff]
        rintro _ ⟨i, rfl⟩
        exact hyM i
      exact fun x hx => hNM hx
  have hfin : Module.finrank ℚ (adjoin ℚ (F.rootSet E)) = 2 ^ p * p.factorial := by
    rw [hmain]
    have := Module.finrank_mul_finrank ℚ L N
    rw [hL, hN] at this
    rw [mul_comm, this]
    rfl
  rw [gal_card ℚ E F, hfin]

lemma exists_L (f : ℚ[X]) : ∃ (L : Type) (_ : Field L) (_ : CharZero L), IsSplittingField ℚ L f :=
  ⟨f.SplittingField, inferInstance, inferInstance, by
    convert! IsSplittingField.splittingField f⟩

lemma final (p : ℕ) (hp : 1 ≤ p) :
    ∃ A : Matrix (Fin (2 * p)) (Fin (2 * p)) ℚ, Nat.card (OMA.S_mo_374739.pencilPoly A).Gal = 2 ^ p * p.factorial := by
  rcases Nat.lt_or_ge 1 p with h2 | h1
  · have hsf : (X ^ p - X - 1 : ℤ[X]).map (algebraMap ℤ ℚ) = X ^ p - X - 1 := by simp
    have hirr : Irreducible ((X ^ p - X - 1 : ℤ[X]).map (algebraMap ℤ ℚ)) := by
      rw [hsf]; exact X_pow_sub_X_sub_one_irreducible_rat (by omega)
    obtain ⟨L, _, _, hL⟩ := exists_L (X ^ p - X - 1)
    have h3 : NumberField L := { to_charZero := inferInstance, to_finiteDimensional := IsSplittingField.finiteDimensional L (X ^ p - X - 1) }
    have h4 : IsGalois ℚ L := { to_normal := Normal.of_isSplittingField (X ^ p - X - 1) }
    have h5 : IsSplittingField ℚ L ((X ^ p - X - 1 : ℤ[X]).map (algebraMap ℤ ℚ)) := by rw [hsf]; exact hL
    refine core p hp (X ^ p - X - 1) (sel_monic ℤ p h2) (sel_deg ℤ p h2) hirr ?_ ?_ L (selmer_finrank p h2 L)
    · simp [show p ≠ 0 by omega]
    · intro t ht
      simp only [eval_sub, eval_pow, eval_X, eval_one]
      have : t ^ 2 ≤ t ^ p := pow_le_pow_right₀ (by omega) h2
      nlinarith
  · have h : p = 1 := by omega
    subst h
    have hsf : (X - C 1 : ℤ[X]).map (algebraMap ℤ ℚ) = X - C 1 := by
      rw [Polynomial.map_sub, map_X, map_C, map_one]
    obtain ⟨L, _, _, hL⟩ := exists_L (X - C 1)
    have h3 : NumberField L := { to_charZero := inferInstance, to_finiteDimensional := IsSplittingField.finiteDimensional L (X - C 1) }
    have h4 : IsGalois ℚ L := { to_normal := Normal.of_isSplittingField (X - C 1) }
    have h5 : IsSplittingField ℚ L ((X - C 1 : ℤ[X]).map (algebraMap ℤ ℚ)) := by rw [hsf]; exact hL
    have h6 : Module.finrank ℚ L = 1 := by
      have := (IsSplittingField.splits_iff L (X - C 1 : ℚ[X])).1 (Splits.X_sub_C 1)
      exact Subalgebra.bot_eq_top_iff_finrank_eq_one.1 this.symm
    refine core 1 hp (X - C 1) (monic_X_sub_C 1) (natDegree_X_sub_C 1) ?_ ?_ ?_ L (by rw [h6]; rfl)
    · rw [hsf]; exact irreducible_X_sub_C 1
    · simp
    · intro t ht
      simp only [eval_sub, eval_X, eval_C]; omega

end Pen

theorem OMA.solution : type_of% @OMA.S_mo_374739.main := by
  intro p hp
  exact Pen.final p hp
