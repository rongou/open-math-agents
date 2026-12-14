import OMAStatements.S_mo_330161

-- Credit: @bigdegenenergy.

open scoped BigOperators

namespace OMA.R_mo_330161_R1

open OMA.S_mo_330161

/-- A distance-preserving pinning, with no noncollinearity assumption. -/
def H1 : Prop :=
  ∀ (n : ℕ) (p : Vertex n → Fin 3 → ℝ), ∃ x : Parameter n → ℝ,
    ∀ i j : Vertex n,
      squaredDistance (placement x i) (placement x j) = squaredDistance (p i) (p j)

/-- The rows that occur in the column expansions suffice to detect vanishing. -/
def H2 : Prop :=
  ∀ (E A : Type) [Fintype E] (F : E → MvPolynomial A ℚ) (D : ℕ)
    (c : Columns E D → ℚ),
    Matrix.mulVec (coefficientMatrix F D) c = 0 ↔
      MvPolynomial.aeval F (squaredEquation c) = 0

/-- A maximal independent subfamily uses at most as many elements as there are variables. -/
def H3 : Prop :=
  ∀ (E A : Type) [Fintype A] (F : E → MvPolynomial A ℚ) (t : Finset E),
    ∃ s : Finset E, s ⊆ t ∧ s.card ≤ Fintype.card A ∧
      AlgebraicIndependent ℚ (fun i : ↥s => F i.val) ∧
      ∀ e ∈ t, e ∉ s → ¬ AlgebraicIndependent ℚ (withEdge (s := s) F e)

/-- Every polynomial is represented by a column vector at all sufficiently large bounds. -/
def H4 : Prop :=
  ∀ (E : Type) [Fintype E] (P : MvPolynomial E ℚ),
    ∃ d : ℕ, ∀ D ≥ d, ∃ c : Columns E D → ℚ, squaredEquation c = P

theorem placement_map {R S : Type} [CommRing R] [CommRing S]
    (f : R →+* S) {n : ℕ} (x : Parameter n → R) (i : Vertex n) (j : Fin 3) :
    f (placement x i j) = placement (f ∘ x) i j := by
  cases i with
  | inl i => fin_cases i <;> fin_cases j <;> simp [placement, Function.comp_def]
  | inr i => rfl

private theorem edge_map {n : ℕ} {R S E : Type} [CommRing R] [CommRing S]
    (f : MvPolynomial (Parameter n) R →+* S) (a b : E → Vertex n) (e : E) :
    f (edgePolynomial a b e) =
      squaredDistance (placement (fun i => f (MvPolynomial.X i)) (a e))
        (placement (fun i => f (MvPolynomial.X i)) (b e)) := by
  simp only [edgePolynomial, squaredDistance, map_sum, map_pow, map_sub, placement_map]
  rfl

private theorem real_eval {n : ℕ} {E : Type} (a b : E → Vertex n) (x : Parameter n → ℝ)
    (P : MvPolynomial E ℝ) :
    MvPolynomial.eval x (MvPolynomial.aeval (edgePolynomial (R := ℝ) a b) P) =
      MvPolynomial.eval
        (fun e => squaredDistance (placement x (a e)) (placement x (b e))) P := by
  have h : (MvPolynomial.aeval x).comp (MvPolynomial.aeval (edgePolynomial (R := ℝ) a b)) =
      MvPolynomial.aeval
        (fun e => squaredDistance (placement x (a e)) (placement x (b e))) := by
    ext e
    simp only [AlgHom.comp_apply, MvPolynomial.aeval_X]
    calc
      _ = squaredDistance
          (placement (fun i => MvPolynomial.aeval (R := ℝ) x (MvPolynomial.X i)) (a e))
          (placement (fun i => MvPolynomial.aeval (R := ℝ) x (MvPolynomial.X i)) (b e)) :=
        edge_map ((MvPolynomial.aeval (R := ℝ) x).toRingHom) a b e
      _ = _ := by simp
  simpa only [AlgHom.comp_apply, MvPolynomial.aeval_eq_eval] using
    congrArg (fun f : MvPolynomial E ℝ →ₐ[ℝ] ℝ => f P) h

private theorem rat_eval {n : ℕ} {E : Type} (a b : E → Vertex n) (x : Parameter n → ℝ)
    (P : MvPolynomial E ℚ) :
    MvPolynomial.aeval x (MvPolynomial.aeval (edgePolynomial (R := ℚ) a b) P) =
      MvPolynomial.aeval
        (fun e => squaredDistance (placement x (a e)) (placement x (b e))) P := by
  have h : (MvPolynomial.aeval x).comp (MvPolynomial.aeval (edgePolynomial (R := ℚ) a b)) =
      MvPolynomial.aeval
        (fun e => squaredDistance (placement x (a e)) (placement x (b e))) := by
    ext e
    simp only [AlgHom.comp_apply, MvPolynomial.aeval_X]
    calc
      _ = squaredDistance
          (placement (fun i => MvPolynomial.aeval (R := ℚ) x (MvPolynomial.X i)) (a e))
          (placement (fun i => MvPolynomial.aeval (R := ℚ) x (MvPolynomial.X i)) (b e)) :=
        edge_map ((MvPolynomial.aeval (R := ℚ) x).toRingHom) a b e
      _ = _ := by simp
  exact congrArg (fun f : MvPolynomial E ℚ →ₐ[ℚ] ℝ => f P) h

private theorem length_eval {n : ℕ} {E : Type} [Fintype E] {D : ℕ}
    (a b : E → Vertex n) (p : Vertex n → Fin 3 → ℝ) (c : Columns E D → ℚ) :
    MvPolynomial.aeval (edgeLength a b p) (lengthEquation c) =
      MvPolynomial.aeval (fun e => squaredDistance (p (a e)) (p (b e))) (squaredEquation c) := by
  classical
  simp only [lengthEquation, squaredEquation, polynomialFromColumns, map_sum,
    MvPolynomial.aeval_monomial]
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  rw [Finsupp.prod_add_index]
  · rw [← Finsupp.prod_mul]
    apply Finset.prod_congr rfl
    intro e _
    dsimp only
    rw [← mul_pow, ← pow_two, edgeLength, Real.sq_sqrt]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  · intro e _
    exact pow_zero _
  · intro e _ k l
    exact pow_add _ _ _

private theorem column_apply {E : Type} [Fintype E] {D : ℕ} (i : Columns E D) (e : E) :
    columnExponent i e = (i e).val := by
  simp [columnExponent]

private theorem column_injective {E : Type} [Fintype E] {D : ℕ} :
    Function.Injective (columnExponent (E := E) (D := D)) := by
  intro i j h
  funext e
  apply Fin.ext
  simpa only [column_apply] using congrArg (fun a : E →₀ ℕ => a e) h

private theorem coeff_columns {E I : Type} [Fintype I] (f : I → E →₀ ℕ)
    (hf : Function.Injective f) (c : I → ℚ) (i : I) :
    MvPolynomial.coeff (f i) (polynomialFromColumns f c) = c i := by
  classical
  simp only [polynomialFromColumns, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [show f j ≠ f i from fun h => hj (hf h), show f i ≠ f j from fun h => hj (hf h.symm)]
  · simp

private theorem coeff_length {E : Type} [Fintype E] {D : ℕ}
    (c : Columns E D → ℚ) (a : E →₀ ℕ) :
    MvPolynomial.coeff (a + a) (lengthEquation c) = MvPolynomial.coeff a (squaredEquation c) := by
  classical
  have hinj : Function.Injective (fun b : E →₀ ℕ => b + b) := by
    intro b d h
    ext e
    have he := congrArg (fun f : E →₀ ℕ => f e) h
    simp only [Finsupp.add_apply] at he
    omega
  by_cases h : ∃ i : Columns E D, columnExponent i = a
  · obtain ⟨i, rfl⟩ := h
    exact (coeff_columns _ (hinj.comp column_injective) c i).trans
      (coeff_columns _ column_injective c i).symm
  · simp only [lengthEquation, squaredEquation, polynomialFromColumns, MvPolynomial.coeff_sum,
      MvPolynomial.coeff_monomial]
    have hn (i : Columns E D) : columnExponent i ≠ a := fun he => h ⟨i, he⟩
    have hn' (i : Columns E D) : columnExponent i + columnExponent i ≠ a + a :=
      fun he => hn i (hinj he)
    simp [hn, hn']

private theorem length_ne_zero {E : Type} [Fintype E] {D : ℕ}
    (c : Columns E D → ℚ) (hc : c ≠ 0) : lengthEquation c ≠ 0 := by
  intro hz
  apply hc
  funext i
  have h := coeff_length c (columnExponent i)
  rw [hz, MvPolynomial.coeff_zero, squaredEquation,
    coeff_columns _ column_injective] at h
  exact h.symm

private theorem column_vanishes (hpin : H1) {n : ℕ} {E : Type} [Fintype E] {D : ℕ}
    (a b : E → Vertex n) (c : Columns E D → ℚ)
    (hc : MvPolynomial.aeval (edgePolynomial (R := ℚ) a b) (squaredEquation c) = 0)
    (p : Vertex n → Fin 3 → ℝ) : MvPolynomial.aeval (edgeLength a b p) (lengthEquation c) = 0 := by
  obtain ⟨x, hx⟩ := hpin n p
  rw [length_eval]
  simp_rw [← hx]
  rw [← rat_eval, hc, map_zero]

private theorem outside_coeff {E A : Type} {s : Finset E} (F : E → MvPolynomial A ℚ) (e : E)
    (hs : AlgebraicIndependent ℚ (fun i : ↥s => F i.val))
    (P : MvPolynomial (Option ↥s) ℚ) (hP : P ≠ 0)
    (hz : MvPolynomial.aeval (withEdge (s := s) F e) P = 0) :
    ∃ a : Option ↥s →₀ ℕ, a none ≠ 0 ∧ MvPolynomial.coeff a P ≠ 0 := by
  classical
  by_contra! hn
  let g : Option ↥s → MvPolynomial ↥s ℚ := fun i => i.elim 0 MvPolynomial.X
  let Q := MvPolynomial.aeval g P
  have hPQ : MvPolynomial.rename some Q = P := by
    have hcomp : (MvPolynomial.rename some).comp (MvPolynomial.aeval g) =
        MvPolynomial.aeval (fun i : Option ↥s => i.elim 0 (fun j => MvPolynomial.X (some j))) := by
      ext i
      cases i <;> simp [g]
    change ((MvPolynomial.rename some).comp (MvPolynomial.aeval g)) P = P
    rw [hcomp]
    calc
      _ = MvPolynomial.aeval MvPolynomial.X P := by
        simp only [MvPolynomial.aeval_def]
        apply MvPolynomial.eval₂_congr
        intro i d hi hd
        cases i with
        | some j => rfl
        | none => exact (Finsupp.mem_support_iff.mp hi (by
            by_contra hne
            exact hd (hn d hne))).elim
      _ = P := MvPolynomial.aeval_X_left_apply P
  have hQ : MvPolynomial.aeval (fun i : ↥s => F i.val) Q = 0 := by
    have he := congrArg (MvPolynomial.aeval (withEdge (s := s) F e)) hPQ
    change ((MvPolynomial.aeval (withEdge (s := s) F e)).comp (MvPolynomial.rename some)) Q = _ at he
    rw [MvPolynomial.aeval_comp_rename, hz] at he
    exact he
  have hzero : Q = 0 := hs (by simpa using hQ : MvPolynomial.aeval (fun i : ↥s => F i.val) Q =
    MvPolynomial.aeval (fun i : ↥s => F i.val) 0)
  exact hP (by simpa [hzero] using hPQ.symm)

 theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_330161.main := by
  classical
  intro hpin hmatrix hind hcols n g m t u v hinc heuler
  refine ⟨?_, ?_, ?_⟩
  · intro P
    constructor
    · intro h p
      obtain ⟨x, hx⟩ := hpin n p
      simp_rw [← hx]
      rw [← real_eval, h, map_zero]
    · intro h
      apply MvPolynomial.funext
      intro x
      rw [real_eval, map_zero]
      exact h (placement x)
  · intro E _ a b D c
    dsimp only
    refine ⟨hmatrix E (Parameter n) _ D c, ?_⟩
    intro h hc
    exact ⟨length_ne_zero c hc, column_vanishes hpin a b c ((hmatrix E (Parameter n) _ D c).mp h)⟩
  · let F := edgePolynomial (R := ℚ) u v
    obtain ⟨s, _, hcard, hs, hmax⟩ := hind (Fin m) (Parameter n) F Finset.univ
    refine ⟨s, ?_, hs, ?_⟩
    · have hp : Fintype.card (Parameter n) = 3 * n + 3 := by
        simp [Parameter, Fintype.card_sum, Fintype.card_prod]
        omega
      rw [hp] at hcard
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _)]
      simp only [Finset.card_univ, Fintype.card_fin]
      omega
    · have hr (e : ↥(Finset.univ \ s)) : ∃ P : MvPolynomial (Option ↥s) ℚ,
          P ≠ 0 ∧ MvPolynomial.aeval (withEdge F e.val) P = 0 := by
        have hd := hmax e.val (Finset.mem_univ _) (Finset.mem_sdiff.mp e.property).2
        rw [algebraicIndependent_iff] at hd
        push Not at hd
        obtain ⟨P, hz, hP⟩ := hd
        exact ⟨P, hP, hz⟩
      choose P hP hz using hr
      choose d hd using fun e => hcols (Option ↥s) (P e)
      let D := Finset.univ.sup d
      refine ⟨D, ?_⟩
      intro e he
      let i : ↥(Finset.univ \ s) := ⟨e, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, he⟩⟩
      obtain ⟨c, hc⟩ := hd i D (Finset.le_sup (Finset.mem_univ i))
      have hc0 : MvPolynomial.aeval (withEdge F e) (squaredEquation c) = 0 :=
        hc ▸ hz i
      obtain ⟨a, ha, hca⟩ := outside_coeff F e hs (P i) (hP i) (hz i)
      have hl : MvPolynomial.coeff (a + a) (lengthEquation c) ≠ 0 := by
        rwa [coeff_length, hc]
      refine ⟨c, (hmatrix _ _ _ D c).mpr hc0, ?_, ⟨a + a, ?_, hl⟩, ?_⟩
      · intro h
        exact hl (by simp [h])
      · simpa [Finsupp.add_apply] using ha
      · intro p
        let a' := withEdge (s := s) u e
        let b' := withEdge (s := s) v e
        have hF : edgePolynomial (R := ℚ) a' b' = withEdge F e := by
          funext j
          cases j <;> rfl
        have hL : edgeLength a' b' p = withEdge (edgeLength u v p) e := by
          funext j
          cases j <;> rfl
        rw [← hL]
        exact column_vanishes hpin a' b' c (by rwa [hF]) p

theorem matrix_detection : H2 := by
  classical
  intro E A _ F D c
  have hcoeff (r : A →₀ ℕ) :
      MvPolynomial.coeff r (MvPolynomial.aeval F (squaredEquation c)) =
        ∑ i : Columns E D, MvPolynomial.coeff r
          (MvPolynomial.aeval F (MvPolynomial.monomial (columnExponent i) (1 : ℚ))) * c i := by
    simp only [squaredEquation, polynomialFromColumns, map_sum, MvPolynomial.coeff_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [show MvPolynomial.monomial (columnExponent i) (c i) =
        MvPolynomial.C (c i) * MvPolynomial.monomial (columnExponent i) 1 by
          rw [MvPolynomial.C_mul_monomial, mul_one]]
    rw [map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, MvPolynomial.coeff_C_mul, mul_comm]
  have hrow (r : ↥(coefficientRows F D)) :
      (coefficientMatrix F D).mulVec c r =
        MvPolynomial.coeff r.val (MvPolynomial.aeval F (squaredEquation c)) := by
    rw [hcoeff]
    simp only [Matrix.mulVec, dotProduct, coefficientMatrix]
  constructor
  · intro h
    ext r
    rw [MvPolynomial.coeff_zero]
    by_cases hr : r ∈ coefficientRows F D
    · simpa only [h, Pi.zero_apply] using (hrow ⟨r, hr⟩).symm
    · rw [hcoeff]
      apply Finset.sum_eq_zero
      intro i _
      rw [show MvPolynomial.coeff r
          (MvPolynomial.aeval F (MvPolynomial.monomial (columnExponent i) (1 : ℚ))) = 0 from by
        by_contra hn
        apply hr
        change r ∈ Finset.univ.biUnion (fun j : Columns E D =>
          (MvPolynomial.aeval F (MvPolynomial.monomial (columnExponent j) (1 : ℚ))).support)
        exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, MvPolynomial.mem_support_iff.mpr hn⟩,
        zero_mul]
  · intro h
    funext r
    rw [hrow, h, MvPolynomial.coeff_zero, Pi.zero_apply]

theorem bounded_maximal_independence : H3 := by
  classical
  intro E A _ F t
  let candidates := t.powerset.filter (fun (s : Finset E) => AlgebraicIndependent ℚ (fun i : ↥s => F i.val))
  have hn : candidates.Nonempty := by
    refine ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), ?_⟩⟩
    exact algebraicIndependent_empty_type
  obtain ⟨s, hsm, hsmax⟩ := Finset.exists_max_image candidates Finset.card hn
  obtain ⟨hsub, hs⟩ := Finset.mem_filter.mp hsm
  have hst := Finset.mem_powerset.mp hsub
  refine ⟨s, hst, ?_, hs, ?_⟩
  · have hcard := hs.cardinalMk_le_trdeg
    rw [MvPolynomial.trdeg_of_isDomain, Cardinal.lift_id, Cardinal.le_def] at hcard
    obtain ⟨f⟩ := hcard
    simpa only [Fintype.card_coe] using Fintype.card_le_of_injective f f.injective
  · intro e he hne hi
    let f := Finset.subtypeInsertEquivOption hne
    have hfun : withEdge (s := s) F e ∘ f = fun i : ↥(insert e s) => F i.val := by
      funext i
      rcases i with ⟨i, hi⟩
      by_cases h : i = e <;> simp [f, Finset.subtypeInsertEquivOption, withEdge, h]
    have hsi := hi.comp f f.injective
    rw [hfun] at hsi
    have hmem : insert e s ∈ candidates :=
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset_iff.mpr ⟨he, hst⟩), hsi⟩
    have hle := hsmax _ hmem
    rw [Finset.card_insert_of_notMem hne] at hle
    omega

theorem large_bound_representation : H4 := by
  classical
  intro E _ P
  refine ⟨P.totalDegree, ?_⟩
  intro D hD
  let c : Columns E D → ℚ := fun i => MvPolynomial.coeff (columnExponent i) P
  refine ⟨c, ?_⟩
  ext a
  by_cases h : a ∈ P.support
  · let i : Columns E D := fun e => ⟨a e, Nat.lt_succ_of_le
        ((MvPolynomial.monomial_le_degreeOf e h).trans ((P.degreeOf_le_totalDegree e).trans hD))⟩
    have hi : columnExponent i = a := by
      ext e
      rw [column_apply]
    rw [← hi, squaredEquation, coeff_columns _ column_injective]
  · rw [MvPolynomial.notMem_support_iff.mp h]
    simp only [squaredEquation, polynomialFromColumns, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    apply Finset.sum_eq_zero
    intro i _
    by_cases hi : columnExponent i = a
    · simp [c, hi, MvPolynomial.notMem_support_iff.mp h]
    · simp [hi]

private theorem givens (x y : ℝ) : ∃ a b : ℝ, a ^ 2 + b ^ 2 = 1 ∧ -b * x + a * y = 0 := by
  by_cases h : x ^ 2 + y ^ 2 = 0
  · have hy : y = 0 := by
      by_contra hn
      have hp := sq_pos_of_ne_zero hn
      nlinarith [sq_nonneg x]
    exact ⟨1, 0, by simp [hy]⟩
  · let r := Real.sqrt (x ^ 2 + y ^ 2)
    have hr : r ^ 2 = x ^ 2 + y ^ 2 :=
      Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))
    have hr0 : r ≠ 0 := by
      intro hz
      apply h
      simpa [hz] using hr.symm
    refine ⟨x / r, y / r, ?_, ?_⟩
    · rw [div_pow, div_pow, ← add_div, ← hr, div_self (pow_ne_zero _ hr0)]
    · field_simp
      <;> ring

private theorem preserve_xy (a b : ℝ) (h : a ^ 2 + b ^ 2 = 1) (u v : Fin 3 → ℝ) :
    squaredDistance ![a * u 0 + b * u 1, -b * u 0 + a * u 1, u 2]
      ![a * v 0 + b * v 1, -b * v 0 + a * v 1, v 2] = squaredDistance u v := by
  simp [squaredDistance, Fin.sum_univ_three]
  linear_combination ((u 0 - v 0)^2 + (u 1 - v 1)^2) * h

private theorem preserve_yz (a b : ℝ) (h : a ^ 2 + b ^ 2 = 1) (u v : Fin 3 → ℝ) :
    squaredDistance ![u 0, a * u 1 + b * u 2, -b * u 1 + a * u 2]
      ![v 0, a * v 1 + b * v 2, -b * v 1 + a * v 2] = squaredDistance u v := by
  simp [squaredDistance, Fin.sum_univ_three]
  linear_combination ((u 1 - v 1)^2 + (u 2 - v 2)^2) * h

theorem distance_preserving_pinning : H1 := by
  intro n p
  let o : Vertex n := .inl 0
  let i₁ : Vertex n := .inl 1
  let i₂ : Vertex n := .inl 2
  let q : Vertex n → Fin 3 → ℝ := fun i j => p i j - p o j
  obtain ⟨a, b, hab, h₁⟩ := givens (q i₁ 1) (q i₁ 2)
  let r (i : Vertex n) : Fin 3 → ℝ := ![q i 0, a * q i 1 + b * q i 2, -b * q i 1 + a * q i 2]
  obtain ⟨c, d, hcd, h₂⟩ := givens (r i₁ 0) (r i₁ 1)
  let s (i : Vertex n) : Fin 3 → ℝ := ![c * r i 0 + d * r i 1, -d * r i 0 + c * r i 1, r i 2]
  obtain ⟨e, f, hef, h₃⟩ := givens (s i₂ 1) (s i₂ 2)
  let w (i : Vertex n) : Fin 3 → ℝ := ![s i 0, e * s i 1 + f * s i 2, -f * s i 1 + e * s i 2]
  have hs₁ : s i₁ 1 = 0 := h₂
  have hs₂ : s i₁ 2 = 0 := h₁
  have hw₁ : w i₁ 1 = 0 := by
    change e * s i₁ 1 + f * s i₁ 2 = 0
    simp [hs₁, hs₂]
  have hw₂ : w i₁ 2 = 0 := by
    change -f * s i₁ 1 + e * s i₁ 2 = 0
    simp [hs₁, hs₂]
  have hw₃ : w i₂ 2 = 0 := h₃
  have hw₀ (j : Fin 3) : w o j = 0 := by
    fin_cases j <;> simp [w, s, r, q]
  let x : Parameter n → ℝ := Sum.elim (fun _ => w i₁ 0)
    (Sum.elim (fun j => w i₂ j.castSucc) (fun ij => w (.inr ij.1) ij.2))
  have hx (i : Vertex n) : placement x i = w i := by
    funext j
    cases i with
    | inr i => rfl
    | inl i =>
      fin_cases i <;> fin_cases j
      · exact (hw₀ 0).symm
      · exact (hw₀ 1).symm
      · exact (hw₀ 2).symm
      · rfl
      · exact hw₁.symm
      · exact hw₂.symm
      · rfl
      · rfl
      · exact hw₃.symm
  refine ⟨x, fun i j => ?_⟩
  rw [hx, hx]
  calc
    _ = squaredDistance (s i) (s j) := preserve_yz e f hef _ _
    _ = squaredDistance (r i) (r j) := preserve_xy c d hcd _ _
    _ = squaredDistance (q i) (q j) := preserve_yz a b hab _ _
    _ = _ := by
      unfold squaredDistance
      apply Finset.sum_congr rfl
      intro k _
      dsimp [q]
      ring

end OMA.R_mo_330161_R1
