import OMAStatements.S_mo_330161
import Mathlib
-- Credit: @pankajarm

open scoped BigOperators

namespace OMA.S_mo_330161

theorem x173_sqd_norm (u v : Fin 3 → ℝ) :
    squaredDistance u v = ‖WithLp.toLp 2 (u - v)‖ ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg (fun i _ => by positivity))]
  simp [squaredDistance, Real.norm_eq_abs, sq_abs]

theorem x173_rot {n : ℕ} (p : Vertex n → Fin 3 → ℝ) :
    ∃ x : Parameter n → ℝ, ∀ i j,
      squaredDistance (p i) (p j) = squaredDistance (placement x i) (placement x j) := by
  let p0 := p (.inl 0)
  let f : Fin 3 → EuclideanSpace ℝ (Fin 3) :=
    ![WithLp.toLp 2 (p (.inl 1) - p0), WithLp.toLp 2 (p (.inl 2) - p0), 0]
  have hd : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = Fintype.card (Fin 3) := by simp
  let b := InnerProductSpace.gramSchmidtOrthonormalBasis hd f
  let O : (Fin 3 → ℝ) → Fin 3 → ℝ := fun w k => b.repr (WithLp.toLp 2 (w - p0)) k
  have hO : ∀ w w', squaredDistance (O w) (O w') = squaredDistance w w' := by
    intro w w'
    have : O w - O w' = WithLp.ofLp (b.repr (WithLp.toLp 2 (w - w'))) := by
      funext k
      have e : w - w' = (w - p0) - (w' - p0) := by abel
      simp only [O, Pi.sub_apply]
      rw [e]
      generalize w - p0 = a
      generalize w' - p0 = a'
      rw [WithLp.toLp_sub, map_sub]
      rfl
    rw [x173_sqd_norm, x173_sqd_norm, this, WithLp.toLp_ofLp, LinearIsometryEquiv.norm_map]
  have h10 : O (p (.inl 1)) 1 = 0 := InnerProductSpace.gramSchmidtOrthonormalBasis_inv_triangular' hd f
    (i := 0) (j := 1) (by decide)
  have h20 : O (p (.inl 1)) 2 = 0 := InnerProductSpace.gramSchmidtOrthonormalBasis_inv_triangular' hd f
    (i := 0) (j := 2) (by decide)
  have h21 : O (p (.inl 2)) 2 = 0 := InnerProductSpace.gramSchmidtOrthonormalBasis_inv_triangular' hd f
    (i := 1) (j := 2) (by decide)
  have h0 : O p0 = 0 := by
    funext k
    simp [O]
  let x : Parameter n → ℝ := fun q => match q with
    | .inl () => O (p (.inl 1)) 0
    | .inr (.inl k) => O (p (.inl 2)) (Fin.castSucc k)
    | .inr (.inr (i, j)) => O (p (.inr i)) j
  have hx : ∀ i, placement x i = O (p i) := by
    intro i
    rcases i with i | i
    · fin_cases i
      · simp only [placement]
        rw [show p (Sum.inl ((fun i => i) ⟨0, by omega⟩)) = p0 from rfl, h0]
        funext k; fin_cases k <;> rfl
      · funext k
        fin_cases k
        · rfl
        · simpa [placement] using h10.symm
        · simpa [placement] using h20.symm
      · funext k
        fin_cases k
        · rfl
        · rfl
        · simpa [placement] using h21.symm
    · rfl
  refine ⟨x, fun i j => ?_⟩
  rw [hx, hx, hO]

end OMA.S_mo_330161

namespace OMA.S_mo_330161

open MvPolynomial

theorem x173_map_sqd {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (u v : Fin 3 → R) :
    φ (squaredDistance u v) = squaredDistance (fun j => φ (u j)) (fun j => φ (v j)) := by
  simp [squaredDistance, map_sum, map_pow, map_sub]

theorem x173_map_place {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) {n : ℕ}
    (y : Parameter n → R) (i : Vertex n) :
    (fun j => φ (placement y i j)) = placement (fun q => φ (y q)) i := by
  funext j
  rcases i with i | i
  · fin_cases i <;> fin_cases j <;> simp [placement]
  · rfl

theorem x173_eval_edge {R : Type*} [CommRing R] [Algebra R ℝ] {n : ℕ} {E : Type*}
    (a b : E → Vertex n) (x : Parameter n → ℝ) (e : E) :
    aeval x (edgePolynomial (R := R) a b e) =
      squaredDistance (placement x (a e)) (placement x (b e)) := by
  unfold edgePolynomial
  have h := x173_map_sqd (aeval x : MvPolynomial (Parameter n) R →ₐ[R] ℝ).toRingHom
    (placement MvPolynomial.X (a e)) (placement MvPolynomial.X (b e))
  rw [x173_map_place, x173_map_place] at h
  simpa using h

theorem x173_vanish {R : Type*} [CommRing R] [Algebra R ℝ] {n : ℕ} {E : Type*}
    (a b : E → Vertex n) (Q : MvPolynomial E R)
    (h : aeval (edgePolynomial (R := R) a b) Q = 0) (p : Vertex n → Fin 3 → ℝ) :
    aeval (fun e => squaredDistance (p (a e)) (p (b e))) Q = 0 := by
  obtain ⟨x, hx⟩ := x173_rot p
  have e1 : (fun e => squaredDistance (p (a e)) (p (b e))) =
      fun e => aeval x (edgePolynomial (R := R) a b e) := by
    funext e
    rw [x173_eval_edge, hx]
  rw [e1, ← aeval_bind₁]
  have e2 : bind₁ (edgePolynomial (R := R) a b) Q = 0 := h
  rw [e2, map_zero]

theorem x173_coeffMat {E A : Type*} [Fintype E] (F : E → MvPolynomial A ℚ) (D : ℕ)
    (c : Columns E D → ℚ) :
    Matrix.mulVec (coefficientMatrix F D) c = 0 ↔ aeval F (squaredEquation c) = 0 := by
  have key : ∀ r, coeff r (aeval F (squaredEquation c)) =
      ∑ a, coeff r (aeval F (monomial (columnExponent a) (1 : ℚ))) * c a := by
    intro r
    unfold squaredEquation polynomialFromColumns
    rw [map_sum, coeff_sum]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [show (monomial (columnExponent a) (c a) : MvPolynomial E ℚ) =
      c a • monomial (columnExponent a) 1 by rw [smul_monomial, smul_eq_mul, mul_one],
      map_smul, coeff_smul, smul_eq_mul, mul_comm]
  constructor
  · intro h
    ext r
    rw [key, coeff_zero]
    by_cases hr : r ∈ coefficientRows F D
    · have := congrFun h ⟨r, hr⟩
      simpa [Matrix.mulVec, dotProduct, coefficientMatrix] using this
    · apply Finset.sum_eq_zero
      intro a _
      have : r ∉ (aeval F (monomial (columnExponent a) (1 : ℚ))).support := by
        intro h'
        apply hr
        unfold coefficientRows
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
        exact ⟨a, h'⟩
      rw [notMem_support_iff.mp this, zero_mul]
  · intro h
    funext r
    have := key r.val
    rw [h, coeff_zero] at this
    simp only [Matrix.mulVec, dotProduct, coefficientMatrix, Pi.zero_apply]
    exact this.symm

theorem x173_coeff_pfc {E I : Type*} [Fintype I] (exponent : I → E →₀ ℕ)
    (hinj : Function.Injective exponent) (c : I → ℚ) (a : I) :
    coeff (exponent a) (polynomialFromColumns exponent c) = c a := by
  classical
  unfold polynomialFromColumns
  rw [coeff_sum, Finset.sum_eq_single a]
  · rw [coeff_monomial, if_pos rfl]
  · intro b _ hb
    rw [coeff_monomial, if_neg (fun h => hb (hinj h))]
  · intro h
    exact absurd (Finset.mem_univ a) h

theorem x173_exp_apply {E : Type*} [Fintype E] {D : ℕ} (a : Columns E D) (i : E) :
    columnExponent a i = (a i).val := by
  simp [columnExponent]

theorem x173_exp_inj {E : Type*} [Fintype E] {D : ℕ} :
    Function.Injective (columnExponent (E := E) (D := D)) := by
  intro a b h
  funext i
  apply Fin.ext
  have := DFunLike.congr_fun h i
  rwa [x173_exp_apply, x173_exp_apply] at this

theorem x173_exp2_inj {E : Type*} [Fintype E] {D : ℕ} :
    Function.Injective (fun a : Columns E D => columnExponent a + columnExponent a) := by
  intro a b h
  funext i
  apply Fin.ext
  have := DFunLike.congr_fun h i
  simp only [Finsupp.coe_add, Pi.add_apply, x173_exp_apply] at this
  omega

theorem x173_len_ne {E : Type*} [Fintype E] {D : ℕ} (c : Columns E D → ℚ) (hc : c ≠ 0) :
    lengthEquation c ≠ 0 := by
  obtain ⟨a, ha⟩ := Function.ne_iff.mp hc
  intro h
  have := x173_coeff_pfc _ x173_exp2_inj c a
  unfold lengthEquation at h
  rw [h, coeff_zero] at this
  exact ha this.symm

theorem x173_len_eval {E : Type*} [Fintype E] {D : ℕ} (L : E → ℝ) (c : Columns E D → ℚ) :
    aeval L (lengthEquation c) = aeval (fun e => L e * L e) (squaredEquation c) := by
  unfold lengthEquation squaredEquation polynomialFromColumns
  simp only [map_sum, aeval_monomial]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  congr 1
  rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
    ← Finsupp.prod_mul]
  congr
  funext i k
  rw [mul_pow]

theorem x173_len_vanish {n : ℕ} {E : Type*} [Fintype E] {D : ℕ} (a b : E → Vertex n)
    (c : Columns E D → ℚ)
    (h : aeval (edgePolynomial (R := ℚ) a b) (squaredEquation c) = 0)
    (p : Vertex n → Fin 3 → ℝ) :
    aeval (edgeLength a b p) (lengthEquation c) = 0 := by
  rw [x173_len_eval]
  have e1 : (fun e => edgeLength a b p e * edgeLength a b p e) =
      fun e => squaredDistance (p (a e)) (p (b e)) := by
    funext e
    unfold edgeLength
    exact Real.mul_self_sqrt (Finset.sum_nonneg (fun i _ => sq_nonneg _))
  rw [e1]
  exact x173_vanish a b _ h p

end OMA.S_mo_330161

namespace OMA.S_mo_330161

open MvPolynomial

theorem x173_partA {n m : ℕ} (u v : Fin m → Vertex n) (P : MvPolynomial (Fin m) ℝ) :
    MvPolynomial.aeval (edgePolynomial (R := ℝ) u v) P = 0 ↔
      ∀ p : Vertex n → Fin 3 → ℝ,
        MvPolynomial.eval (fun e => squaredDistance (p (u e)) (p (v e))) P = 0 := by
  constructor
  · intro h p
    exact x173_vanish (R := ℝ) u v P h p
  · intro h
    apply MvPolynomial.funext
    intro x
    rw [map_zero]
    change aeval x (bind₁ (edgePolynomial (R := ℝ) u v) P) = 0
    rw [aeval_bind₁]
    have e1 : (fun e => aeval x (edgePolynomial (R := ℝ) u v e)) =
        fun e => squaredDistance (placement x (u e)) (placement x (v e)) := by
      funext e
      rw [x173_eval_edge]
    rw [e1]
    exact h (placement x)

theorem x173_card {n : ℕ} {ι : Type} [Fintype ι] {x : ι → MvPolynomial (Parameter n) ℚ}
    (hx : AlgebraicIndependent ℚ x) : Fintype.card ι ≤ 3 * n + 3 := by
  have h := hx.cardinalMk_le_trdeg
  rw [MvPolynomial.trdeg_of_isDomain] at h
  simp only [Cardinal.mk_fintype, Cardinal.lift_natCast, Nat.cast_le] at h
  simp at h
  omega

theorem x173_select {n m : ℕ} (F : Fin m → MvPolynomial (Parameter n) ℚ) :
    ∃ s : Finset (Fin m), AlgebraicIndependent ℚ (fun i : ↥s => F i.val) ∧
      s.card ≤ 3 * n + 3 ∧ ∀ e ∉ s, ¬ AlgebraicIndependent ℚ (withEdge (s := s) F e) := by
  classical
  let S := (Finset.univ : Finset (Finset (Fin m))).filter
    (fun s : Finset (Fin m) => AlgebraicIndependent ℚ (fun i : ↥s => F i.val))
  have hne : S.Nonempty := ⟨∅, by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    exact algebraicIndependent_empty_type⟩
  obtain ⟨s, hs, hmax⟩ := S.exists_max_image Finset.card hne
  simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hs
  refine ⟨s, hs, ?_, ?_⟩
  · have := x173_card hs
    simpa using this
  · intro e he hind
    let τ : ↥(insert e s) → Option ↥s := fun i => if h : i.val ∈ s then some ⟨i.val, h⟩ else none
    have hτ : Function.Injective τ := by
      intro i j hij
      apply Subtype.ext
      by_cases h1 : i.val ∈ s <;> by_cases h2 : j.val ∈ s
      · simp only [τ, h1, h2, dif_pos, Option.some.injEq, Subtype.mk.injEq] at hij
        exact hij
      · simp [τ, h1, h2] at hij
      · simp [τ, h1, h2] at hij
      · have hi := i.2
        have hj := j.2
        rw [Finset.mem_insert] at hi hj
        rw [hi.resolve_right h1, hj.resolve_right h2]
    have hins : AlgebraicIndependent ℚ (fun i : ↥(insert e s) => F i.val) := by
      have := hind.comp τ hτ
      convert this using 1
      funext i
      simp only [Function.comp_apply, τ]
      split_ifs with h1
      · rfl
      · have hi := i.2
        rw [Finset.mem_insert] at hi
        rcases hi with hi | hi
        · rw [hi]; rfl
        · exact absurd hi h1
    have hmem : insert e s ∈ S := by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hins
    have := hmax _ hmem
    rw [Finset.card_insert_of_notMem he] at this
    omega

theorem x173_dep {ι A : Type*} [CommRing A] [Algebra ℚ A] (x : Option ι → A)
    (hs : AlgebraicIndependent ℚ (fun i => x (some i)))
    (hnot : ¬ AlgebraicIndependent ℚ x) :
    ∃ Q : MvPolynomial (Option ι) ℚ, Q ≠ 0 ∧ aeval x Q = 0 ∧ ∃ d ∈ Q.support, d none ≠ 0 := by
  rw [algebraicIndependent_iff] at hnot
  push Not at hnot
  obtain ⟨Q, hQ, hQ0⟩ := hnot
  refine ⟨Q, hQ0, hQ, ?_⟩
  by_contra hcon
  push Not at hcon
  have hv : (↑Q.vars : Set (Option ι)) ⊆ Set.range some := by
    intro y hy
    rw [Finset.mem_coe, mem_vars_iff_mem_support] at hy
    obtain ⟨d, hd, hy⟩ := hy
    cases y with
    | none =>
      exfalso
      rw [Finsupp.mem_support_iff] at hy
      exact hy (hcon d hd)
    | some y => exact ⟨y, rfl⟩
  obtain ⟨q, rfl⟩ := exists_rename_eq_of_vars_subset_range Q some (Option.some_injective _) hv
  rw [aeval_rename] at hQ
  have := (algebraicIndependent_iff.mp hs) q hQ
  apply hQ0
  rw [this, map_zero]

theorem x173_exp_of_support {ι : Type*} [Fintype ι] (Q : MvPolynomial ι ℚ) (D : ℕ)
    (hD : Q.totalDegree ≤ D) (d : ι →₀ ℕ) (hd : d ∈ Q.support) :
    ∃ a : Columns ι D, columnExponent a = d := by
  have hle := le_totalDegree hd
  have hi : ∀ i, d i ≤ D := by
    intro i
    by_cases hi : i ∈ d.support
    · have : d i ≤ d.sum (fun _ e => e) := by
        unfold Finsupp.sum
        exact Finset.single_le_sum (f := fun i => d i) (fun _ _ => Nat.zero_le _) hi
      omega
    · rw [Finsupp.notMem_support_iff] at hi
      omega
  let a : Columns ι D := fun i => ⟨d i, by have := hi i; omega⟩
  refine ⟨a, ?_⟩
  ext i
  exact x173_exp_apply a i

theorem x173_cols {ι : Type*} [Fintype ι] (Q : MvPolynomial ι ℚ) (D : ℕ)
    (hD : Q.totalDegree ≤ D) :
    squaredEquation (D := D) (fun a => coeff (columnExponent a) Q) = Q := by
  classical
  ext d
  by_cases hd : ∃ a : Columns ι D, columnExponent a = d
  · obtain ⟨a, rfl⟩ := hd
    unfold squaredEquation
    rw [x173_coeff_pfc _ x173_exp_inj]
  · have h1 : coeff d Q = 0 := by
      by_contra h
      exact hd (x173_exp_of_support Q D hD d (mem_support_iff.mpr h))
    rw [h1]
    unfold squaredEquation polynomialFromColumns
    rw [coeff_sum]
    apply Finset.sum_eq_zero
    intro a _
    rw [coeff_monomial, if_neg (fun h => hd ⟨a, h⟩)]

end OMA.S_mo_330161

namespace OMA.S_mo_330161

open MvPolynomial

theorem x173_sol :
    ∀ (n g m t : ℕ) (u v : Fin m → Vertex n),
      3 * t = 2 * m →
      ((n : ℤ) + 3 - m + t = 2 - 2 * (g : ℤ)) →
      (∀ P : MvPolynomial (Fin m) ℝ,
        MvPolynomial.aeval (edgePolynomial (R := ℝ) u v) P = 0 ↔
          ∀ p : Vertex n → Fin 3 → ℝ,
            MvPolynomial.eval (fun e => squaredDistance (p (u e)) (p (v e))) P = 0) ∧
      (∀ (E : Type) [Fintype E] (a b : E → Vertex n) (D : ℕ) (c : Columns E D → ℚ),
        let F := edgePolynomial (R := ℚ) a b
        (Matrix.mulVec (coefficientMatrix F D) c = 0 ↔
          MvPolynomial.aeval F (squaredEquation c) = 0) ∧
        (Matrix.mulVec (coefficientMatrix F D) c = 0 → c ≠ 0 →
          lengthEquation c ≠ 0 ∧
          ∀ p : Vertex n → Fin 3 → ℝ,
            MvPolynomial.aeval (edgeLength a b p) (lengthEquation c) = 0)) ∧
      ∃ s : Finset (Fin m), 6 * g ≤ (Finset.univ \ s).card ∧
        AlgebraicIndependent ℚ (fun i : ↥s => edgePolynomial (R := ℚ) u v i.val) ∧
        ∃ D : ℕ, ∀ e ∉ s, ∃ c : Columns (Option ↥s) D → ℚ,
          Matrix.mulVec (coefficientMatrix (withEdge (edgePolynomial (R := ℚ) u v) e) D) c = 0 ∧
          lengthEquation c ≠ 0 ∧
          (∃ a : Option ↥s →₀ ℕ, a none ≠ 0 ∧
            MvPolynomial.coeff a (lengthEquation c) ≠ 0) ∧
          ∀ p : Vertex n → Fin 3 → ℝ,
            MvPolynomial.aeval (withEdge (edgeLength u v p) e) (lengthEquation c) = 0 := by
  intro n g m t u v h1 h2
  have hm : m = 3 * n + 3 + 6 * g := by omega
  refine ⟨x173_partA u v, ?_, ?_⟩
  · intro E _ a b D c
    refine ⟨x173_coeffMat _ D c, ?_⟩
    intro hM hc
    have h := (x173_coeffMat _ D c).mp hM
    exact ⟨x173_len_ne c hc, x173_len_vanish a b c h⟩
  · classical
    obtain ⟨s, hs, hcard, hmax⟩ := x173_select (edgePolynomial (R := ℚ) u v)
    have hdep : ∀ e ∉ s, ∃ Q : MvPolynomial (Option ↥s) ℚ, Q ≠ 0 ∧
        aeval (withEdge (s := s) (edgePolynomial (R := ℚ) u v) e) Q = 0 ∧
        ∃ d ∈ Q.support, d none ≠ 0 :=
      fun e he => x173_dep _ hs (hmax e he)
    choose Q hQ using hdep
    let D : ℕ := Finset.univ.sup (fun e => if h : e ∈ s then 0 else (Q e h).totalDegree)
    refine ⟨s, ?_, hs, D, fun e he => ?_⟩
    · rw [Finset.card_sdiff_of_subset (Finset.subset_univ s), Finset.card_univ,
        Fintype.card_fin]
      omega
    obtain ⟨hQ0, hQe, d, hd, hdn⟩ := hQ e he
    have hDe : (Q e he).totalDegree ≤ D := by
      have := Finset.le_sup (f := fun e => if h : e ∈ s then 0 else (Q e h).totalDegree)
        (Finset.mem_univ e)
      simpa [he] using this
    let c : Columns (Option ↥s) D → ℚ := fun a => coeff (columnExponent a) (Q e he)
    have hsq : squaredEquation c = Q e he := x173_cols _ D hDe
    have hF : withEdge (s := s) (edgePolynomial (R := ℚ) u v) e =
        edgePolynomial (R := ℚ) (withEdge (s := s) u e) (withEdge (s := s) v e) := by
      funext o
      cases o <;> rfl
    have hL : ∀ p : Vertex n → Fin 3 → ℝ, withEdge (s := s) (edgeLength u v p) e =
        edgeLength (withEdge (s := s) u e) (withEdge (s := s) v e) p := by
      intro p
      funext o
      cases o <;> rfl
    have hc : c ≠ 0 := by
      intro h0
      apply hQ0
      rw [← hsq, h0]
      unfold squaredEquation polynomialFromColumns
      simp
    have hM : Matrix.mulVec
        (coefficientMatrix (withEdge (s := s) (edgePolynomial (R := ℚ) u v) e) D) c = 0 :=
      (x173_coeffMat _ D c).mpr (by rw [hsq]; exact hQe)
    obtain ⟨a0, ha0⟩ := x173_exp_of_support (Q e he) D hDe d hd
    refine ⟨c, hM, x173_len_ne c hc, ⟨d + d, ?_, ?_⟩, ?_⟩
    · simp only [Finsupp.coe_add, Pi.add_apply]
      omega
    · rw [← ha0]
      unfold lengthEquation
      rw [x173_coeff_pfc (fun a => columnExponent a + columnExponent a) x173_exp2_inj c a0]
      simp only [c, ha0]
      exact mem_support_iff.mp hd
    · intro p
      rw [hL p]
      apply x173_len_vanish
      rw [← hF, hsq]
      exact hQe

end OMA.S_mo_330161

theorem OMA.solution : type_of% @OMA.S_mo_330161.main := OMA.S_mo_330161.x173_sol
