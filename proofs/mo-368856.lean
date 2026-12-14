import OMAStatements.S_mo_368856

/- Crux.
For every universe u, every K : Type u with Field K, IsAlgClosed K and
NeZero (2 : K), and every s : MvPolynomial (Fin 3) K with s.IsHomogeneous 4,
there exist l q g : MvPolynomial (Fin 3) K with l.IsHomogeneous 1, l ≠ 0,
q.IsHomogeneous 2, g.IsHomogeneous 3 and s = q ^ 2 - l * g.
This says that the restriction of s to some projective line is a square. -/

namespace OMA.Quartic
open MvPolynomial OMA.S_mo_368856
universe u
noncomputable section


private def binaryRow {R : Type u} [CommRing R] :
    MvPolynomial (Fin 2) R →+* Polynomial R :=
  (Polynomial.mapRingHom (eval (1 : Fin 1 → R))).comp (finSuccEquiv R 1).toRingHom

private lemma binaryRow_eq {R : Type u} [CommRing R] :
    binaryRow (R := R) = eval₂Hom Polynomial.C ![Polynomial.X, 1] := by
  apply MvPolynomial.ringHom_ext
  · intro r; simp [binaryRow, finSuccEquiv_apply]
  · intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [binaryRow, finSuccEquiv_X_zero]
    · have hj : j = 0 := Subsingleton.elim _ _
      subst j
      rw [eval₂Hom_X']
      change Polynomial.map (eval (1 : Fin 1 → R))
        (finSuccEquiv R 1 (X (0 : Fin 1).succ)) = ![Polynomial.X, 1] (0 : Fin 1).succ
      rw [finSuccEquiv_X_succ]
      simp

private def restriction {R : Type u} [CommRing R] (a b : R) :
    MvPolynomial (Fin 3) R →+* MvPolynomial (Fin 2) R :=
  (aeval (Fin.cons (C a * X 0 + C b * X 1) X)).toRingHom

private def chart {R : Type u} [CommRing R] (a b : R) :
    MvPolynomial (Fin 3) R →+* Polynomial R :=
  binaryRow.comp (restriction a b)

private lemma chart_eq {R : Type u} [CommRing R] (a b : R) :
    chart a b = eval₂Hom Polynomial.C ![Polynomial.C a * Polynomial.X + Polynomial.C b,
      Polynomial.X, 1] := by
  rw [chart, binaryRow_eq]
  apply MvPolynomial.ringHom_ext
  · intro r
    simp [restriction]
  · intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [restriction]
    · have h (j : Fin 2) : restriction a b (X j.succ) = X j := by
        simp [restriction, Fin.cons_succ]
      rw [RingHom.comp_apply, h, eval₂Hom_X', eval₂Hom_X']
      fin_cases j <;> rfl

private lemma chart_map {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S)
    (a b : R) (s : MvPolynomial (Fin 3) R) :
    (chart a b s).map f = chart (f a) (f b) (map f s) := by
  change Polynomial.mapRingHom f (chart a b s) = _
  rw [chart_eq, chart_eq, map_eval₂Hom, coe_eval₂Hom, coe_eval₂Hom, eval₂_map]
  congr 1
  · ext r
    simp
  · funext i
    fin_cases i <;> simp

private lemma chart_degree {R : Type u} [CommRing R] {n : ℕ}
    {s : MvPolynomial (Fin 3) R} (hs : s.IsHomogeneous n) (a b : R) :
    (chart a b s).natDegree ≤ n := by
  have h : (restriction a b s).IsHomogeneous n := by
    simpa only [restriction, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, one_mul] using hs.aeval (Fin.cons (C a * X 0 + C b * X 1) X)
      (fun i => Fin.cases ((isHomogeneous_C_mul_X a 0).add
        (isHomogeneous_C_mul_X b 1)) (fun j => isHomogeneous_X _ j) i)
  exact (Polynomial.natDegree_map_le).trans ((natDegree_finSuccEquiv _).le.trans
    ((degreeOf_le_totalDegree _ _).trans h.totalDegree_le))

private def rowQuadratic {R : Type u} [CommRing R] (a b c : R) : Polynomial R :=
  Polynomial.C a * Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X + Polynomial.C c

private lemma rowQuadratic_map {R S : Type u} [CommRing R] [CommRing S]
    (f : R →+* S) (a b c : R) :
    (rowQuadratic a b c).map f = rowQuadratic (f a) (f b) (f c) := by
  simp [rowQuadratic]

private lemma rowQuadratic_of_degree {R : Type u} [CommRing R]
    (p : Polynomial R) (h : p.natDegree ≤ 2) :
    p = rowQuadratic (p.coeff 2) (p.coeff 1) (p.coeff 0) := by
  ext n
  rcases n with _ | _ | _ | n
  · simp [rowQuadratic, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_X]
  · simp [rowQuadratic, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_X]
  · simp [rowQuadratic, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_X]
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
    simp [rowQuadratic, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_X,
      Polynomial.coeff_C]

private lemma rowQuadratic_sq {R : Type u} [CommRing R] (a b c : R) :
    rowQuadratic a b c ^ 2 =
      Polynomial.C (a ^ 2) * Polynomial.X ^ 4 +
      Polynomial.C (2 * a * b) * Polynomial.X ^ 3 +
      Polynomial.C (b ^ 2 + 2 * a * c) * Polynomial.X ^ 2 +
      Polynomial.C (2 * b * c) * Polynomial.X + Polynomial.C (c ^ 2) := by
  simp only [rowQuadratic, map_add, map_mul, map_pow, map_ofNat]
  ring

private lemma rowQuartic_of_degree {R : Type u} [CommRing R]
    (p : Polynomial R) (h : p.natDegree ≤ 4) :
    p = Polynomial.C (p.coeff 4) * Polynomial.X ^ 4 +
      Polynomial.C (p.coeff 3) * Polynomial.X ^ 3 +
      Polynomial.C (p.coeff 2) * Polynomial.X ^ 2 +
      Polynomial.C (p.coeff 1) * Polynomial.X + Polynomial.C (p.coeff 0) := by
  ext n
  rcases n with _ | _ | _ | _ | _ | n
  all_goals try rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
  all_goals simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_X,
    Polynomial.coeff_C]

private lemma quartic_square {E : Type u} [Field E] [IsAlgClosed E] [NeZero (2 : E)]
    (p : Polynomial E) (h : p.natDegree ≤ 4)
    (ha : p.coeff 4 ≠ 0)
    (hd : p.coeff 4 ^ 2 * p.coeff 1 =
      (2 : E)⁻¹ ^ 3 * p.coeff 3 * (4 * p.coeff 4 * p.coeff 2 - p.coeff 3 ^ 2))
    (he : p.coeff 4 ^ 3 * p.coeff 0 =
      (2 : E)⁻¹ ^ 6 * (4 * p.coeff 4 * p.coeff 2 - p.coeff 3 ^ 2) ^ 2) :
    ∃ u v w : E, p = rowQuadratic u v w ^ 2 := by
  let a := p.coeff 4
  let b := p.coeff 3
  let c := p.coeff 2
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq a zero_lt_two
  have hu0 : u ≠ 0 := fun hz => ha (by simpa [hz, a] using hu.symm)
  have h2 : (2 : E) ≠ 0 := NeZero.ne _
  let v := b / (2 * u)
  let w := (c - v ^ 2) / (2 * u)
  have h₃ : 2 * u * v = b := by
    dsimp [v]
    field_simp
  have h₂ : v ^ 2 + 2 * u * w = c := by
    dsimp [w]
    field_simp
    <;> ring
  have hδ : 4 * a * c - b ^ 2 = 8 * u ^ 3 * w := by
    rw [← hu, ← h₃, ← h₂]
    ring
  have hd' : p.coeff 1 = 2 * v * w := by
    apply mul_left_cancel₀ (pow_ne_zero 2 ha)
    change a ^ 2 * p.coeff 1 = a ^ 2 * (2 * v * w)
    change a ^ 2 * p.coeff 1 = (2 : E)⁻¹ ^ 3 * b * (4 * a * c - b ^ 2) at hd
    rw [hd, hδ, ← hu, ← h₃]
    field_simp
    <;> ring
  have he' : p.coeff 0 = w ^ 2 := by
    apply mul_left_cancel₀ (pow_ne_zero 3 ha)
    change a ^ 3 * p.coeff 0 = a ^ 3 * w ^ 2
    change a ^ 3 * p.coeff 0 = (2 : E)⁻¹ ^ 6 * (4 * a * c - b ^ 2) ^ 2 at he
    rw [he, hδ, ← hu]
    field_simp
    <;> ring
  refine ⟨u, v, w, ?_⟩
  rw [rowQuadratic_sq, rowQuartic_of_degree p h, hu, h₃, h₂, hd', he']

private lemma binaryRow_inj_on_homogeneous {R : Type u} [CommRing R]
    {p : MvPolynomial (Fin 2) R} {n : ℕ}
    (hp : p.IsHomogeneous n) (h : binaryRow p = 0) : p = 0 := by
  classical
  ext d
  rw [coeff_zero]
  by_contra hd
  have hdmem : d ∈ p.support := mem_support_iff.mpr hd
  have weight₂ (m : Fin 2 →₀ ℕ) : (Finsupp.weight (1 : Fin 2 → ℕ)) m = m 0 + m 1 := by
    simp [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two]
  apply hd
  have H : (binaryRow p).coeff (d 0) = coeff d p := by
    conv_lhs => rw [p.as_sum]
    simp only [map_sum, Polynomial.finsetSum_coeff]
    rw [Finset.sum_eq_single d]
    · rw [binaryRow_eq, coe_eval₂Hom, eval₂_monomial, Finsupp.prod_pow, Fin.prod_univ_two]
      simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    · intro m hm hmd
      rw [binaryRow_eq, coe_eval₂Hom, eval₂_monomial, Finsupp.prod_pow, Fin.prod_univ_two]
      have hne : d 0 ≠ m 0 := by
        intro h0
        apply hmd
        have hn := (hp (mem_support_iff.mp hm)).trans (hp hd).symm
        rw [weight₂, weight₂] at hn
        ext j
        fin_cases j
        · exact h0.symm
        · change m 1 = d 1
          omega
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_pow, mul_one,
        Polynomial.coeff_C_mul_X_pow, if_neg hne]
    · exact fun hnd => (hnd hdmem).elim
  simpa [h] using H.symm

private lemma restriction_eq {R : Type u} [CommRing R] (a b : R) :
    restriction a b = (Polynomial.evalRingHom (C a * X 0 + C b * X 1)).comp
      (finSuccEquiv R 2).toRingHom := by
  apply MvPolynomial.ringHom_ext
  · intro r
    simp [restriction, finSuccEquiv_apply]
  · intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [restriction, finSuccEquiv_X_zero]
    · simp [restriction, finSuccEquiv_X_succ]

private def linearForm {R : Type u} [CommRing R] (a : Fin 3 → R) :
    MvPolynomial (Fin 3) R := ∑ i, C (a i) * X i

private lemma linearForm_chart {R : Type u} [CommRing R] (a b : R) :
    linearForm ![1, -a, -b] = X 0 - (C a * X 1 + C b * X 2) := by
  simp [linearForm, Fin.sum_univ_three, sub_eq_add_neg, add_assoc, neg_add, add_comm]

private lemma decompose_chart {K : Type u} [Field K] {s : MvPolynomial (Fin 3) K}
    (hs : s.IsHomogeneous 4) (a b u v w : K)
    (h : chart a b s = rowQuadratic u v w ^ 2) :
    ∃ q g : MvPolynomial (Fin 3) K, q.IsHomogeneous 2 ∧ g.IsHomogeneous 3 ∧
      s = q ^ 2 - linearForm ![1, -a, -b] * g := by
  let q : MvPolynomial (Fin 3) K := C u * X 1 ^ 2 + C v * (X 1 * X 2) + C w * X 2 ^ 2
  have hq : q.IsHomogeneous 2 := by
    exact ((isHomogeneous_C_mul_X_pow u 1 2).add
      (((isHomogeneous_X K 1).mul (isHomogeneous_X K 2)).C_mul v)).add
        (isHomogeneous_C_mul_X_pow w 2 2)
  have hrow : chart a b q = rowQuadratic u v w := by
    simp [q, chart_eq, rowQuadratic, mul_assoc]
  have hp : (q ^ 2 - s).IsHomogeneous 4 := (hq.pow 2).sub hs
  have hpr : (restriction a b (q ^ 2 - s)).IsHomogeneous 4 := by
    simpa only [restriction, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, one_mul] using
      hp.aeval (Fin.cons (C a * X 0 + C b * X 1) X)
        (fun i => Fin.cases ((isHomogeneous_C_mul_X a 0).add
          (isHomogeneous_C_mul_X b 1)) (fun j => isHomogeneous_X _ j) i)
  have hrestrict : restriction a b (q ^ 2 - s) = 0 := by
    apply binaryRow_inj_on_homogeneous hpr
    change chart a b (q ^ 2 - s) = 0
    rw [map_sub, map_pow, hrow, h, sub_self]
  let l := linearForm ![1, -a, -b]
  have hl : l.IsHomogeneous 1 := by
    rw [show l = linearForm ![1, -a, -b] from rfl, linearForm_chart]
    exact (isHomogeneous_X _ _).sub ((isHomogeneous_C_mul_X _ _).add
      (isHomogeneous_C_mul_X _ _))
  have hd : l ∣ q ^ 2 - s := by
    apply (map_dvd_iff (finSuccEquiv K 2)).mp
    have hh : finSuccEquiv K 2 l = Polynomial.X - Polynomial.C (C a * X 0 + C b * X 1) := by
      change finSuccEquiv K 2 (linearForm ![1, -a, -b]) = _
      rw [linearForm_chart, map_sub, map_add, map_mul, map_mul]
      rw [show (1 : Fin 3) = (0 : Fin 2).succ by decide,
        show (2 : Fin 3) = (1 : Fin 2).succ by decide]
      have hc (c : K) : finSuccEquiv K 2 (C c) = Polynomial.C (C c) := by
        simp only [finSuccEquiv_apply, eval₂Hom_C, RingHom.comp_apply]
      simp only [finSuccEquiv_X_zero, finSuccEquiv_X_succ, hc, ← map_mul, ← map_add]
    change finSuccEquiv K 2 l ∣ finSuccEquiv K 2 (q ^ 2 - s)
    rw [hh, Polynomial.dvd_iff_isRoot]
    rw [restriction_eq] at hrestrict
    exact hrestrict
  obtain ⟨g, hg⟩ := hd
  letI := MvPolynomial.gradedAlgebra (σ := Fin 3) (R := K)
  have hprod : q ^ 2 - s = l * homogeneousComponent 3 g := by
    have hdecomp :=
      DirectSum.coe_decompose_mul_add_of_left_mem
        (homogeneousSubmodule (Fin 3) K) (i := 1) (j := 3) (a := l) (b := g) hl
    simp only [← DirectSum.Decomposition.decompose'_eq,
      decomposition.decompose'_apply] at hdecomp
    rw [← hg, homogeneousComponent_eq_self hp] at hdecomp
    exact hdecomp
  exact ⟨q, homogeneousComponent 3 g, hq, homogeneousComponent_isHomogeneous _ _,
    by linear_combination -hprod⟩

/- Iteration improves the divisibility of successive approximations by one
power of the parameter. The equations therefore generate an ideal disjoint
from the nonzero constants in the parameter ring. -/
variable {K : Type u} [Field K] in
private lemma exists_fixedPoint_over_extension {σ : Type} (G : σ → MvPolynomial σ (Polynomial K)) :
    ∃ (E : Type u) (_ : Field E) (f : Polynomial K →+* E),
      Function.Injective f ∧ ∃ x : σ → E,
        ∀ i, x i = f Polynomial.X * eval₂ f x (G i) := by
  classical
  let A := MvPolynomial σ (Polynomial K)
  let F : σ → A := fun i => X i - C Polynomial.X * G i
  let I : Ideal A := Ideal.span (Set.range F)
  let S : Submonoid A := (nonZeroDivisors (Polynomial K)).map C
  let step : (σ → Polynomial K) → (σ → Polynomial K) :=
    fun x i => Polynomial.X * eval x (G i)
  let z (n : ℕ) := (step^[n]) 0
  have hz_succ (n) : z (n + 1) = step (z n) := Function.iterate_succ_apply' step n 0
  have hz : ∀ n i, (Polynomial.X : Polynomial K) ^ n ∣ z (n + 1) i - z n i := by
    intro n
    induction n with
    | zero => intro i; simp
    | succ n ih =>
      intro i
      let J : Ideal (Polynomial K) := Ideal.span {(Polynomial.X : Polynomial K) ^ n}
      let π := Ideal.Quotient.mk J
      have hx : (⇑π ∘ z (n + 1)) = (⇑π ∘ z n) := by
        funext j
        exact Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr (ih j))
      have he : π (eval (z (n + 1)) (G i)) = π (eval (z n) (G i)) := by
        change π (eval₂ (RingHom.id _) (z (n + 1)) (G i)) =
          π (eval₂ (RingHom.id _) (z n) (G i))
        rw [eval₂_comp_left, eval₂_comp_left, hx]
      have hd : (Polynomial.X : Polynomial K) ^ n ∣
          eval (z (n + 1)) (G i) - eval (z n) (G i) :=
        Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp he)
      rw [hz_succ (n + 1), hz_succ n]
      change (Polynomial.X : Polynomial K) ^ (n + 1) ∣
        Polynomial.X * eval (step (z n)) (G i) -
          Polynomial.X * eval (z n) (G i)
      rw [← hz_succ n, ← mul_sub, pow_succ']
      exact mul_dvd_mul_left _ hd
  have hvanish (n : ℕ) : I ≤ Ideal.comap
      ((Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial K) ^ n})).comp (eval (z n))) ⊥ := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    change (Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial K) ^ n}))
      (eval (z n) (F i)) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    have hh := dvd_neg.mpr (hz n i)
    simpa [F, hz_succ, step, neg_sub] using hh
  have hdisj : Disjoint (I : Set A) S := by
    refine Set.disjoint_left.mpr ?_
    rintro _ hc ⟨p, hp, rfl⟩
    have hp0 : p ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hp
    let n := p.natDegree + 1
    have he := hvanish n hc
    change C p ∈ _ at he
    rw [Ideal.mem_comap, RingHom.comp_apply, eval_C, Ideal.mem_bot, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at he
    have hle := Polynomial.natDegree_le_of_dvd he hp0
    rw [Polynomial.natDegree_X_pow] at hle
    exact (Nat.not_succ_le_self _) hle
  obtain ⟨P, hP, hIP, hPS⟩ := I.exists_le_prime_disjoint S hdisj
  letI : P.IsPrime := hP
  let E := P.ResidueField
  let π : A →+* E := algebraMap A E
  have hπzero {r : A} : π r = 0 ↔ r ∈ P := Ideal.algebraMap_residueField_eq_zero
  let f := π.comp C
  have hf : Function.Injective f := (injective_iff_map_eq_zero f).mpr fun p hp => by
    by_contra hn
    exact Set.disjoint_left.mp hPS (hπzero.mp hp)
      ⟨p, mem_nonZeroDivisors_iff_ne_zero.mpr hn, rfl⟩
  let x : σ → E := fun i => π (X i)
  refine ⟨E, inferInstance, f, hf, x, fun i => ?_⟩
  have hπ : eval₂Hom f x = π := by
    apply MvPolynomial.ringHom_ext
    · exact fun c => eval₂Hom_C f x c
    · exact fun j => eval₂Hom_X' f x j
  have hzero : π (F i) = 0 := hπzero.mpr (hIP (Ideal.subset_span (Set.mem_range_self i)))
  rw [← hπ] at hzero
  change eval₂Hom f x (X i - C Polynomial.X * G i) = 0 at hzero
  rw [map_sub, map_mul, eval₂Hom_X', eval₂Hom_C] at hzero
  exact sub_eq_zero.mp hzero

private lemma chart_symbolic_coeff {R S : Type u} [CommRing R] [CommRing S] {σ : Type}
    (f : R →+* S) (x : σ → S) (i j : σ) (p : MvPolynomial (Fin 3) R) (n : ℕ) :
    eval₂ f x ((chart (X i) (X j) (map C p)).coeff n) =
      (chart (x i) (x j) (map f p)).coeff n := by
  change (eval₂Hom f x) _ = _
  rw [← Polynomial.coeff_map, chart_map, MvPolynomial.map_map]
  simp [eval₂Hom_comp_C]

private lemma dvd_parameter_of_specialization_zero {K : Type u} [Field K] {σ : Type}
    (p : MvPolynomial σ (Polynomial K))
    (h : map (Polynomial.evalRingHom 0) p = 0) : C Polynomial.X ∣ p := by
  classical
  conv_rhs => rw [p.as_sum]
  apply Finset.dvd_sum
  intro d hd
  have hc : (p.coeff d).coeff 0 = 0 := by
    have hh := congrArg (coeff d) h
    simpa [coeff_map, Polynomial.coeff_zero_eq_eval_zero] using hh
  obtain ⟨r, hr⟩ := Polynomial.X_dvd_iff.mpr hc
  exact ⟨monomial d r, by rw [C_mul_monomial, ← hr]⟩

private def baseQuartic {R : Type u} [CommRing R] : MvPolynomial (Fin 3) R :=
  X 1 ^ 4 + X 2 ^ 3 * X 0

private def quarticPencil {K : Type u} [Field K] (s : MvPolynomial (Fin 3) K) :
    MvPolynomial (Fin 3) (Polynomial K) :=
  baseQuartic + C Polynomial.X * map Polynomial.C (s - baseQuartic)

private lemma quarticPencil_homogeneous {K : Type u} [Field K] {s : MvPolynomial (Fin 3) K}
    (hs : s.IsHomogeneous 4) : (quarticPencil s).IsHomogeneous 4 := by
  have hb {R : Type u} [CommRing R] : (baseQuartic (R := R)).IsHomogeneous 4 :=
    (isHomogeneous_X_pow 1 4).add ((isHomogeneous_X_pow 2 3).mul (isHomogeneous_X _ _))
  exact hb.add (((hs.sub hb).map Polynomial.C).C_mul _)

private lemma quarticPencil_at_zero {K : Type u} [Field K] (s : MvPolynomial (Fin 3) K) :
    map (Polynomial.evalRingHom 0) (quarticPencil s) = baseQuartic := by
  simp [quarticPencil, baseQuartic]

private lemma quarticPencil_at_one {K : Type u} [Field K] (s : MvPolynomial (Fin 3) K) :
    map (Polynomial.evalRingHom 1) (quarticPencil s) = s := by
  rw [quarticPencil, map_add, map_mul, map_C, MvPolynomial.map_map]
  simp [baseQuartic, show (Polynomial.evalRingHom (1 : K)).comp Polynomial.C = RingHom.id K
    from RingHom.ext fun r => Polynomial.eval_C, MvPolynomial.map_id]

/- At parameter zero the seed quartic restricts to T^4 + aT + b. The
last equation keeps the leading coefficient nonzero. All three equations
reduce to the coordinate functions at parameter zero. -/
private lemma generic_chart_square {K : Type u} [Field K] [NeZero (2 : K)]
    (s : MvPolynomial (Fin 3) K) (hs : s.IsHomogeneous 4) :
    ∃ (E : Type u) (_ : Field E) (f : Polynomial K →+* E),
      Function.Injective f ∧ ∃ a b u v w : E,
        chart a b (map f (quarticPencil s)) = rowQuadratic u v w ^ 2 := by
  let A := MvPolynomial (Fin 3) (Polynomial K)
  let p : Polynomial A := chart (X 0) (X 1) (map C (quarticPencil s))
  let δ : A := 4 * p.coeff 4 * p.coeff 2 - p.coeff 3 ^ 2
  let F : Fin 3 → A :=
    ![p.coeff 4 ^ 2 * p.coeff 1 - C (Polynomial.C ((2 : K)⁻¹ ^ 3)) * p.coeff 3 * δ,
      p.coeff 4 ^ 3 * p.coeff 0 - C (Polynomial.C ((2 : K)⁻¹ ^ 6)) * δ ^ 2,
      p.coeff 4 * (1 + X 2) - 1]
  let π := Polynomial.evalRingHom (0 : K)
  let ρ : A →+* MvPolynomial (Fin 3) K := map π
  have hp (n : ℕ) : ρ (p.coeff n) =
      (Polynomial.X ^ 4 + Polynomial.C (X (R := K) (0 : Fin 3)) * Polynomial.X +
        Polynomial.C (X 1) : Polynomial (MvPolynomial (Fin 3) K)).coeff n := by
    rw [show ρ = eval₂Hom (C.comp π) X from map_eq_eval₂Hom_C_comp π]
    change eval₂ (C.comp π) X
      ((chart (X 0) (X 1) (map C (quarticPencil s))).coeff n) = _
    rw [chart_symbolic_coeff, ← MvPolynomial.map_map, show π = Polynomial.evalRingHom 0 from rfl,
      quarticPencil_at_zero]
    simp [baseQuartic, chart_eq, add_assoc]
  have hX (i : Fin 3) : ρ (X i) = X i := map_X π i
  have h4 : ρ (p.coeff 4) = 1 := by
    rw [hp]
    simp [Polynomial.coeff_C_mul_X, Polynomial.coeff_X_pow, Polynomial.coeff_C]
  have h3 : ρ (p.coeff 3) = 0 := by
    rw [hp]
    simp [Polynomial.coeff_C_mul_X, Polynomial.coeff_X_pow, Polynomial.coeff_C]
  have h2 : ρ (p.coeff 2) = 0 := by
    rw [hp]
    simp [Polynomial.coeff_C_mul_X, Polynomial.coeff_X_pow, Polynomial.coeff_C]
  have h1 : ρ (p.coeff 1) = X 0 := by
    rw [hp]
    simp [Polynomial.coeff_C_mul_X, Polynomial.coeff_X_pow, Polynomial.coeff_C]
  have h0 : ρ (p.coeff 0) = X 1 := by
    rw [hp]
    simp [Polynomial.coeff_C_mul_X, Polynomial.coeff_X_pow, Polynomial.coeff_C]
  have hδ : ρ δ = 0 := by simp only [δ, map_sub, map_mul, map_pow, h4, h3, h2, mul_zero,
    zero_pow (by decide : 2 ≠ 0), sub_zero]
  have hF (i : Fin 3) : ρ (F i) = X i := by
    fin_cases i
    · change ρ (p.coeff 4 ^ 2 * p.coeff 1 -
        C (Polynomial.C ((2 : K)⁻¹ ^ 3)) * p.coeff 3 * δ) = X 0
      simp only [map_sub, map_mul, map_pow, h4, h1, hδ, mul_zero, sub_zero, one_pow, one_mul]
    · change ρ (p.coeff 4 ^ 3 * p.coeff 0 -
        C (Polynomial.C ((2 : K)⁻¹ ^ 6)) * δ ^ 2) = X 1
      simp only [map_sub, map_mul, map_pow, h4, h0, hδ, zero_pow (by decide : 2 ≠ 0),
        mul_zero, sub_zero, one_pow, one_mul]
    · change ρ (p.coeff 4 * (1 + X 2) - 1) = X 2
      simp only [map_sub, map_mul, map_add, map_one, h4, hX, one_mul, add_sub_cancel_left]
  have hG (i : Fin 3) : ∃ G, X i - F i = C Polynomial.X * G := by
    apply dvd_parameter_of_specialization_zero
    change ρ (X i - F i) = 0
    rw [map_sub, hF, hX, sub_self]
  choose G hG using hG
  obtain ⟨L, hL, f₀, hf₀, x₀, hx₀⟩ := exists_fixedPoint_over_extension G
  let E := AlgebraicClosure L
  let ι : L →+* E := algebraMap L E
  let f : Polynomial K →+* E := ι.comp f₀
  let x : Fin 3 → E := fun i => ι (x₀ i)
  have hf : Function.Injective f := ι.injective.comp hf₀
  let j := f.comp Polynomial.C
  have h2 : (2 : E) ≠ 0 := by
    rw [← map_ofNat j]
    exact fun he => NeZero.ne (2 : K) (j.injective (by simpa using he))
  letI : NeZero (2 : E) := ⟨h2⟩
  let ψ : A →+* E := eval₂Hom f x
  have hzero (i : Fin 3) : ψ (F i) = 0 := by
    have h1 := congrArg ι (hx₀ i)
    rw [map_mul, eval₂_comp_left] at h1
    change x i = f Polynomial.X * ψ (G i) at h1
    have hh : ψ (X i - F i) = ψ (C Polynomial.X * G i) := congrArg ψ (hG i)
    rw [map_sub, map_mul] at hh
    rw [show ψ (X i) = x i from eval₂Hom_X' f x i,
      show ψ (C Polynomial.X) = f Polynomial.X from eval₂Hom_C f x Polynomial.X] at hh
    rw [← h1] at hh
    exact sub_eq_self.mp hh
  let t := chart (x 0) (x 1) (map f (quarticPencil s))
  have ht (n : ℕ) : ψ (p.coeff n) = t.coeff n := chart_symbolic_coeff f x 0 1 _ n
  have hXC (i : Fin 3) : ψ (X i) = x i := eval₂Hom_X' f x i
  have hCC (c : K) : ψ (C (Polynomial.C c)) = j c := eval₂Hom_C f x (Polynomial.C c)
  have hn (i : Fin 3) := hzero i
  have ha : t.coeff 4 ≠ 0 := by
    have hh := hn 2
    change ψ (p.coeff 4 * (1 + X 2) - 1) = 0 at hh
    simp only [map_sub, map_mul, map_add, map_one, ht, hXC] at hh
    intro h
    have heq := sub_eq_zero.mp hh
    rw [h, zero_mul] at heq
    exact zero_ne_one heq
  have hd : t.coeff 4 ^ 2 * t.coeff 1 =
      (2 : E)⁻¹ ^ 3 * t.coeff 3 * (4 * t.coeff 4 * t.coeff 2 - t.coeff 3 ^ 2) := by
    have hh := hn 0
    change ψ (p.coeff 4 ^ 2 * p.coeff 1 -
      C (Polynomial.C ((2 : K)⁻¹ ^ 3)) * p.coeff 3 * δ) = 0 at hh
    simpa only [δ, map_sub, map_mul, map_pow, ht, map_ofNat, hCC, map_inv₀,
      sub_eq_zero] using hh
  have he : t.coeff 4 ^ 3 * t.coeff 0 =
      (2 : E)⁻¹ ^ 6 * (4 * t.coeff 4 * t.coeff 2 - t.coeff 3 ^ 2) ^ 2 := by
    have hh := hn 1
    change ψ (p.coeff 4 ^ 3 * p.coeff 0 -
      C (Polynomial.C ((2 : K)⁻¹ ^ 6)) * δ ^ 2) = 0 at hh
    simpa only [δ, map_sub, map_mul, map_pow, ht, map_ofNat, hCC, map_inv₀,
      sub_eq_zero] using hh
  exact ⟨E, inferInstance, f, hf, x 0, x 1,
    quartic_square t (chart_degree ((quarticPencil_homogeneous hs).map f) _ _) ha hd he⟩

/- A valuation ring dominating the evaluation at one lets us specialize
after choosing a chart in which the line and quadratic are integral. -/
private lemma valuation_at_one {K E : Type u} [Field K] [Field E]
    (f : Polynomial K →+* E) (hf : Function.Injective f) :
    ∃ (V : ValuationSubring E) (j : Polynomial K →+* V),
      V.toSubring.subtype.comp j = f ∧
      (IsLocalRing.residue V).comp j =
        ((IsLocalRing.residue V).comp (j.comp Polynomial.C)).comp (Polynomial.evalRingHom 1) := by
  let A := f.range
  let e : Polynomial K ≃+* A := RingEquiv.ofBijective f.rangeRestrict
    ⟨fun x y h => hf (congrArg Subtype.val h), f.rangeRestrict_surjective⟩
  let ev : A →+* K := (Polynomial.evalRingHom 1).comp e.symm.toRingHom
  obtain ⟨V, hV, hI⟩ := Ideal.image_subset_nonunits_valuationSubring
    (RingHom.ker ev) (RingHom.ker_ne_top ev)
  let j : Polynomial K →+* V := f.codRestrict V.toSubring
    (fun p => hV (RingHom.mem_range_self f p))
  refine ⟨V, j, rfl, ?_⟩
  have hmem : f (Polynomial.X - 1) ∈ V.nonunits := by
    apply hI
    refine ⟨e (Polynomial.X - 1), ?_, rfl⟩
    change Polynomial.eval (1 : K) (e.symm (e (Polynomial.X - 1))) = 0
    simp
  have hmax : j (Polynomial.X - 1) ∈ IsLocalRing.maximalIdeal V :=
    V.coe_mem_nonunits_iff.mp hmem
  have hz := (IsLocalRing.residue_eq_zero_iff _).mpr hmax
  simp only [map_sub, map_one] at hz
  apply Polynomial.ringHom_ext
  · intro c
    simp
  · simpa using sub_eq_zero.mp hz

private lemma exists_solution_over_base {K E : Type u} [Field K] [IsAlgClosed K]
    [Field E] {σ : Type} [Finite σ] {τ : Type}
    (f : K →+* E) (F : τ → MvPolynomial σ K) (x : σ → E)
    (hx : ∀ n, eval₂ f x (F n) = 0) :
    ∃ y : σ → K, ∀ n, eval y (F n) = 0 := by
  let I := Ideal.span (Set.range F)
  let ψ := eval₂Hom f x
  have hI : I ≤ RingHom.ker ψ := by
    apply Ideal.span_le.mpr
    rintro _ ⟨n, rfl⟩
    exact hx n
  obtain ⟨J, hJ, hIJ⟩ := I.exists_le_maximal
    (fun h => RingHom.ker_ne_top ψ (top_unique (h ▸ hI)))
  obtain ⟨y, hy⟩ := eq_vanishingIdeal_singleton_of_isMaximal K hJ
  refine ⟨y, fun n => ?_⟩
  have hm : F n ∈ vanishingIdeal K {y} :=
    hy ▸ hIJ (Ideal.subset_span (Set.mem_range_self n))
  exact hm y rfl

private lemma chart_square_over_base {K E : Type u} [Field K] [IsAlgClosed K] [Field E]
    (f : K →+* E) (s : MvPolynomial (Fin 3) K) (a b u v w : E)
    (h : chart a b (map f s) = rowQuadratic u v w ^ 2) :
    ∃ a b u v w : K, chart a b s = rowQuadratic u v w ^ 2 := by
  let D := MvPolynomial (Fin 5) K
  let p : Polynomial D := chart (X 0) (X 1) (map C s)
  let r : Polynomial D := rowQuadratic (X 2) (X 3) (X 4)
  let F (n : ℕ) : D := (p - r ^ 2).coeff n
  have trans_eq {S : Type u} [Field S] (j : K →+* S) (x : Fin 5 → S)
      (n : ℕ) :
      eval₂ j x (F n) =
        (chart (x 0) (x 1) (map j s) - rowQuadratic (x 2) (x 3) (x 4) ^ 2).coeff n := by
    let ψ := eval₂Hom j x
    change ψ (F n) = _
    change ψ ((p - r ^ 2).coeff n) = _
    rw [← Polynomial.coeff_map, Polynomial.map_sub, Polynomial.map_pow, chart_map,
      rowQuadratic_map, MvPolynomial.map_map]
    simp [ψ, p, r, eval₂Hom_comp_C]
  obtain ⟨y, hy⟩ := exists_solution_over_base f F ![a, b, u, v, w] (fun n => by
    rw [trans_eq]
    simp [h])
  refine ⟨y 0, y 1, y 2, y 3, y 4, sub_eq_zero.mp ?_⟩
  ext n
  have hn := (trans_eq (RingHom.id K) y n).symm
  simpa [hy n, MvPolynomial.map_id] using hn

private lemma valuation_mem_of_sq {E : Type u} [Field E] (V : ValuationSubring E)
    (x : E) (hx : x ^ 2 ∈ V) : x ∈ V := by
  by_cases hzero : x = 0
  · simpa [hzero] using V.zero_mem
  rcases V.mem_or_inv_mem x with h | h
  · exact h
  · have hh : x ^ 2 * x⁻¹ ∈ V := mul_mem hx h
    rwa [pow_two, mul_assoc, mul_inv_cancel₀ hzero, mul_one] at hh

private lemma integral_square_root {E : Type u} [Field E] (V : ValuationSubring E)
    (p : Polynomial V) (u v w : E)
    (h : p.map V.toSubring.subtype = rowQuadratic u v w ^ 2) :
    ∃ U W Z : V, p = rowQuadratic U W Z ^ 2 := by
  have h4 := congrArg (fun f : Polynomial E => f.coeff 4) h
  have h2 := congrArg (fun f : Polynomial E => f.coeff 2) h
  have h0 := congrArg (fun f : Polynomial E => f.coeff 0) h
  simp only [Polynomial.coeff_map, rowQuadratic_sq, Polynomial.coeff_add,
    Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X, Polynomial.coeff_C,
    Nat.reduceEqDiff, if_false, if_true, add_zero, zero_add] at h4 h2 h0
  have hu : u ∈ V := valuation_mem_of_sq V u (h4 ▸ (p.coeff 4).prop)
  have hw : w ∈ V := valuation_mem_of_sq V w (h0 ▸ (p.coeff 0).prop)
  have hv : v ∈ V := by
    apply valuation_mem_of_sq V
    have hTwo : (2 : E) ∈ V := by
      simpa only [map_ofNat] using (show V.toSubring.subtype 2 ∈ V from (2 : V).prop)
    have hh : V.toSubring.subtype (p.coeff 2) - 2 * u * w ∈ V :=
      sub_mem (p.coeff 2).prop (mul_mem (mul_mem hTwo hu) hw)
    rwa [h2, add_sub_cancel_right] at hh
  refine ⟨⟨u, hu⟩, ⟨v, hv⟩, ⟨w, hw⟩, ?_⟩
  apply Polynomial.map_injective V.toSubring.subtype Subtype.val_injective
  simpa [rowQuadratic_map] using h

variable {K : Type u} [Field K]

private lemma linearForm_chart_homogeneous {R : Type u} [CommRing R] (a b : R) :
    (linearForm ![1, -a, -b]).IsHomogeneous 1 := by
  rw [linearForm_chart]
  exact (isHomogeneous_X _ _).sub
    ((isHomogeneous_C_mul_X _ _).add (isHomogeneous_C_mul_X _ _))

private lemma linearForm_chart_nonzero {E : Type u} [Field E] (a b : E) :
    linearForm ![1, -a, -b] ≠ 0 := by
  intro h
  have hh := congrArg (eval (![1, 0, 0] : Fin 3 → E)) h
  simpa [linearForm_chart] using hh

private lemma chart_linearForm {R : Type u} [CommRing R] (a b : R) :
    chart a b (linearForm ![1, -a, -b]) = 0 := by
  simp [linearForm_chart, chart_eq]

private lemma rename_linearForm {R : Type u} [CommRing R] (e : Fin 3 ≃ Fin 3)
    (d : Fin 3 → R) : rename e (linearForm d) = linearForm (d ∘ e.symm) := by
  simp only [linearForm, map_sum, map_mul, rename_C, rename_X]
  simpa [Function.comp_def] using (Equiv.sum_comp e (fun j => C (d (e.symm j)) * X j))

/- Normalize the line by a coefficient of maximal valuation. In the resulting
chart the line has integral coefficients, and its square root is integral too. -/
private lemma integral_chart_square {E : Type u} [Field E] (V : ValuationSubring E)
    (p : MvPolynomial (Fin 3) V) (d : Fin 3 → E) (hd : d 0 ≠ 0)
    (q g : MvPolynomial (Fin 3) E) (hq : q.IsHomogeneous 2)
    (he : map V.toSubring.subtype p = q ^ 2 - linearForm d * g) :
    ∃ (e : Fin 3 ≃ Fin 3) (a b u v w : V),
      chart a b (rename e p) = rowQuadratic u v w ^ 2 := by
  classical
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin 3))
    (fun j => V.valuation (d j)) Finset.univ_nonempty
  have hi0 : d i ≠ 0 := by
    intro h
    have hc := hi 0 (Finset.mem_univ _)
    rw [h, map_zero] at hc
    exact hd ((Valuation.zero_iff _).mp (le_antisymm hc zero_le))
  have hm (j : Fin 3) : d j / d i ∈ V := by
    rw [← V.valuation_le_one_iff, map_div₀]
    exact div_le_one_of_le₀ (hi j (Finset.mem_univ _)) zero_le
  let e := Equiv.swap i (0 : Fin 3)
  have hei : e.symm 0 = i := by simp [e]
  let a : V := ⟨-(d (e.symm 1) / d i), neg_mem (hm _)⟩
  let b : V := ⟨-(d (e.symm 2) / d i), neg_mem (hm _)⟩
  let f := chart (a : E) (b : E)
  have hnormalize : rename e (linearForm d) =
      C (d i) * linearForm ![1, -(a : E), -(b : E)] := by
    have hvec (j : Fin 3) : d (e.symm j) =
        d i * (![1, -(a : E), -(b : E)] : Fin 3 → E) j := by
      fin_cases j
      · change d (e.symm 0) = d i * 1
        rw [hei, mul_one]
      · change d (e.symm 1) = d i * - -(d (e.symm 1) / d i)
        rw [neg_neg, mul_div_cancel₀ _ hi0]
      · change d (e.symm 2) = d i * - -(d (e.symm 2) / d i)
        rw [neg_neg, mul_div_cancel₀ _ hi0]
    rw [rename_linearForm, linearForm, linearForm, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [Function.comp_apply, hvec, map_mul, mul_assoc]
  have hvanish : f (rename e (linearForm d)) = 0 := by
    rw [hnormalize, map_mul]
    change f (C (d i)) * chart (a : E) (b : E)
      (linearForm ![1, -(a : E), -(b : E)]) = 0
    rw [chart_linearForm, mul_zero]
  let r := f (rename e q)
  have hr : r.natDegree ≤ 2 := chart_degree (hq.rename_isHomogeneous (f := e)) _ _
  have hsq : (chart a b (rename e p)).map V.toSubring.subtype = r ^ 2 := by
    rw [chart_map, map_rename, he, map_sub, map_pow, map_mul]
    change f (rename e q ^ 2 - rename e (linearForm d) * rename e g) = _
    rw [map_sub, map_pow, map_mul, hvanish, zero_mul, sub_zero]
  rw [rowQuadratic_of_degree r hr] at hsq
  obtain ⟨u, v, w, h⟩ := integral_square_root V _ _ _ _ hsq
  exact ⟨e, a, b, u, v, w, h⟩

private lemma bitangent [IsAlgClosed K] [NeZero (2 : K)]
    (s : MvPolynomial (Fin 3) K) (hs : s.IsHomogeneous 4) :
    ∃ l q g : MvPolynomial (Fin 3) K, l.IsHomogeneous 1 ∧ l ≠ 0 ∧
      q.IsHomogeneous 2 ∧ g.IsHomogeneous 3 ∧ s = q ^ 2 - l * g := by
  obtain ⟨E, hE, f, hf, a, b, u, v, w, h⟩ := generic_chart_square s hs
  obtain ⟨q, g, hq, _, hqg⟩ := decompose_chart ((quarticPencil_homogeneous hs).map f) a b u v w h
  obtain ⟨V, j, hjf, hj⟩ := valuation_at_one f hf
  let p := map j (quarticPencil s)
  have hp : map V.toSubring.subtype p = q ^ 2 - linearForm ![1, -a, -b] * g := by
    change map V.toSubring.subtype (map j _) = _
    rw [MvPolynomial.map_map, hjf, hqg]
  obtain ⟨e, a', b', u', v', w', hV⟩ :=
    integral_chart_square V p ![1, -a, -b] one_ne_zero q g hq hp
  let ρ := IsLocalRing.residue V
  let k := ρ.comp (j.comp Polynomial.C)
  have hR : map ρ p = map k s := by
    change map ρ (map j _) = _
    rw [MvPolynomial.map_map, hj, ← MvPolynomial.map_map, quarticPencil_at_one]
  have hred := congrArg (Polynomial.map ρ) hV
  change (chart a' b' (rename e p)).map ρ = _ at hred
  rw [chart_map, Polynomial.map_pow, rowQuadratic_map, map_rename, hR, ← map_rename] at hred
  obtain ⟨a₀, b₀, u₀, v₀, w₀, h₀⟩ :=
    chart_square_over_base k (rename e s) _ _ _ _ _ hred
  obtain ⟨q₀, g₀, hq₀, hg₀, hgq₀⟩ :=
    decompose_chart (hs.rename_isHomogeneous (f := e)) a₀ b₀ u₀ v₀ w₀ h₀
  let l := linearForm ![1, -a₀, -b₀]
  have h₁ := (linearForm_chart_homogeneous a₀ b₀).rename_isHomogeneous (f := e.symm)
  have h₂ : rename e.symm l ≠ 0 := fun hz =>
    linearForm_chart_nonzero a₀ b₀ ((rename_injective _ e.symm.injective) (by simpa using hz))
  refine ⟨rename e.symm l, rename e.symm q₀, rename e.symm g₀, h₁, h₂,
    hq₀.rename_isHomogeneous, hg₀.rename_isHomogeneous, ?_⟩
  have hr := congrArg (rename (R := K) e.symm) hgq₀
  simpa [l, show (e.symm : Fin 3 → Fin 3) ∘ (e : Fin 3 → Fin 3) = id from
    funext e.symm_apply_apply] using hr

private lemma eval_origin {n d : ℕ} {p : MvPolynomial (Fin n) K}
    (hp : p.IsHomogeneous d) (hd : d ≠ 0) : eval 0 p = 0 := by
  change eval (0 : Fin n → K) p = 0
  rw [eval_zero, constantCoeff_eq]
  exact hp.coeff_eq_zero (by simpa using Ne.symm hd)

private lemma linear_deriv_nonzero {l : MvPolynomial (Fin 3) K}
    (hl : l.IsHomogeneous 1) (hl0 : l ≠ 0) :
    ∃ i, eval 0 (pderiv i l) ≠ 0 := by
  classical
  have hmem : l ∈ homogeneousSubmodule (Fin 3) K 1 := hl
  rw [homogeneousSubmodule_one_eq_span_X] at hmem
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp hmem
  by_contra! h
  apply hl0
  symm at ha
  have hz (i : Fin 3) : a i = 0 := by
    simpa [ha, map_sum, MvPolynomial.smul_eq_C_mul, pderiv_mul, pderiv_X,
      Pi.single_apply] using h i
  simp [ha, hz]

private lemma pderiv_last_rename (p : MvPolynomial (Fin 3) K) :
    pderiv 3 (rename Fin.castSucc p : MvPolynomial (Fin 4) K) = 0 := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p j h =>
    have hj : j.castSucc ≠ (3 : Fin 4) :=
      Fin.ne_of_lt (Fin.castSucc_lt_last j)
    simp [pderiv_mul, pderiv_X_of_ne hj, h]

private lemma cubic_smooth [NeZero (2 : K)] {s l q g : MvPolynomial (Fin 3) K}
    (hs : SmoothHypersurface s) (hl : l.IsHomogeneous 1) (hl0 : l ≠ 0)
    (hq : q.IsHomogeneous 2) (hg : g.IsHomogeneous 3)
    (he : s = q ^ 2 - l * g) : SmoothHypersurface (cubicEquation l q g) := by
  classical
  intro a ha hf
  by_contra! hsing
  let b : Fin 3 → K := a ∘ Fin.castSucc
  let w := a 3
  have hF : eval b l * w ^ 2 + 2 * eval b q * w + eval b g = 0 := by
    simpa [cubicEquation, eval_rename, b, w] using hf
  have hTwo (i : Fin 4) : pderiv i (2 : MvPolynomial (Fin 4) K) = 0 :=
    (pderiv i).map_natCast 2
  have hW : (2 : K) * (eval b l * w + eval b q) = 0 := by
    have h := hsing 3
    simp only [cubicEquation, map_add, pderiv_mul, pderiv_pow, pderiv_last_rename,
      map_mul, map_pow, map_ofNat, hTwo, eval_rename, eval_X, pderiv_X_self,
      zero_mul, mul_zero, zero_add, add_zero, mul_one, pow_one, Nat.cast_ofNat] at h
    change (2 : K) * (eval b l * a 3 + eval b q) = 0
    linear_combination h
  have hD (i : Fin 3) :
      eval b (pderiv i l) * w ^ 2 + 2 * eval b (pderiv i q) * w +
        eval b (pderiv i g) = 0 := by
    have hi : (3 : Fin 4) ≠ i.castSucc :=
      Ne.symm (Fin.ne_of_lt (Fin.castSucc_lt_last i))
    have h := hsing i.castSucc
    simp [cubicEquation, pderiv_mul, pderiv_pow, pderiv_X_of_ne hi,
      pderiv_rename (Fin.castSucc_injective 3), eval_rename, hTwo] at h
    change eval (a ∘ Fin.castSucc) (pderiv i l) * (a 3) ^ 2 +
      2 * eval (a ∘ Fin.castSucc) (pderiv i q) * a 3 +
      eval (a ∘ Fin.castSucc) (pderiv i g) = 0
    linear_combination h
  by_cases hb : b = 0
  · have hw : w ≠ 0 := by
      intro hw0
      apply ha
      funext i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · exact hw0
      · exact congrFun hb j
    obtain ⟨i, hi⟩ := linear_deriv_nonzero hl hl0
    have hd := hD i
    rw [hb, eval_origin hq.pderiv (by decide), eval_origin hg.pderiv (by decide)] at hd
    exact (mul_ne_zero hi (pow_ne_zero 2 hw)) (by simpa using hd)
  · have hQ : eval b q = -(eval b l * w) :=
      eq_neg_of_add_eq_zero_right ((mul_eq_zero.mp hW).resolve_left (NeZero.ne _))
    have hG : eval b g = eval b l * w ^ 2 := by
      rw [hQ] at hF
      linear_combination hF
    have hS : eval b s = 0 := by
      simp only [he, map_sub, map_mul, map_pow, hQ, hG]
      ring
    obtain ⟨i, hi⟩ := hs b hb hS
    apply hi
    simp only [he, map_sub, pderiv_mul, pderiv_pow, map_add, map_mul,
      map_pow, Nat.cast_ofNat, map_ofNat, show 2 - 1 = (1 : ℕ) by decide, pow_one, hQ, hG]
    linear_combination -eval b l * hD i

end

end OMA.Quartic

theorem OMA.solution : type_of% @OMA.S_mo_368856.main := by
  intro K _ _ _ s hs hSmooth
  obtain ⟨l, q, g, hl, hl0, hq, hg, he⟩ := OMA.Quartic.bitangent s hs
  exact ⟨l, q, g, hl, hq, hg, OMA.Quartic.cubic_smooth hSmooth hl hl0 hq hg he, he⟩
