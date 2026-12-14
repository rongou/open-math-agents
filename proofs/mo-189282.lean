import OMAStatements.S_mo_189282

namespace OMA.P_mo_189282

open MvPolynomial OMA.S_mo_189282

-- Coordinate projection as a continuous linear functional on R^3.
private noncomputable def coordProj (i : Fin 3) : StrongDual ℝ (Fin 3 → ℝ) :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i

-- Basic properties of sqDist.
private lemma sqDist_nonneg (x y : Fin 3 → ℝ) : 0 ≤ sqDist x y := by
  unfold sqDist
  exact Finset.sum_nonneg fun i _ => sq_nonneg _

private lemma sqDist_eq_zero_iff (x y : Fin 3 → ℝ) : sqDist x y = 0 ↔ y = x := by
  constructor
  · intro h
    unfold sqDist at h
    have hterm : ∀ i ∈ (Finset.univ : Finset (Fin 3)), (y i - x i) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg _).mp h
    funext i
    have hi : (y i - x i) ^ 2 = 0 := hterm i (Finset.mem_univ i)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hi)
  · rintro rfl
    simp [sqDist]

private lemma continuous_sqDist (x : Fin 3 → ℝ) : Continuous (sqDist x) := by
  unfold sqDist
  refine continuous_finsetSum _ fun i _ => ?_
  exact ((continuous_apply i).sub continuous_const).pow 2

-- Part 1: Existence and positive distance of a global nearest point on a compact real algebraic set.
private lemma part1_compact_nearest (f : MvPolynomial (Fin 3) ℝ)
    (hne : (zeroSet f).Nonempty) (hcomp : IsCompact (zeroSet f))
    (x : Fin 3 → ℝ) (hx : x ∉ zeroSet f) :
    ∃ y₀ ∈ zeroSet f,
      (∀ y ∈ zeroSet f, sqDist x y₀ ≤ sqDist x y) ∧ 0 < sqDist x y₀ := by
  obtain ⟨y₀, hy₀, hmin⟩ := hcomp.exists_isMinOn hne (continuous_sqDist x).continuousOn
  refine ⟨y₀, hy₀, fun y hy => hmin hy, ?_⟩
  have hne_yx : y₀ ≠ x := fun h => hx (h ▸ hy₀)
  have hne0 : sqDist x y₀ ≠ 0 := mt (sqDist_eq_zero_iff x y₀).mp hne_yx
  exact lt_of_le_of_ne (sqDist_nonneg x y₀) (Ne.symm hne0)

-- Strict Frechet derivatives of MvPolynomial.aeval and sqDist.
private lemma hasStrictFDerivAt_aeval (f : MvPolynomial (Fin 3) ℝ) (y₀ : Fin 3 → ℝ) :
    HasStrictFDerivAt (fun y : Fin 3 → ℝ => MvPolynomial.aeval y f)
      (∑ i : Fin 3, (polyGrad f y₀ i) • coordProj i) y₀ := by
  induction f using MvPolynomial.induction_on with
  | C c =>
    have hgrad : (∑ i : Fin 3, (polyGrad (C c) y₀ i) • coordProj i) = 0 := by
      simp [polyGrad]
    rw [hgrad]
    simpa using hasStrictFDerivAt_const c y₀
  | add p q ihp ihq =>
    have hsum : (∑ i : Fin 3, (polyGrad (p + q) y₀ i) • coordProj i) =
      (∑ i : Fin 3, (polyGrad p y₀ i) • coordProj i) +
      (∑ i : Fin 3, (polyGrad q y₀ i) • coordProj i) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [polyGrad, map_add, add_smul]
    rw [hsum]
    have hfn : (fun y : Fin 3 → ℝ => MvPolynomial.aeval y (p + q)) =
        fun y => MvPolynomial.aeval y p + MvPolynomial.aeval y q := by
      funext y; exact map_add _ _ _
    rw [hfn]
    exact ihp.fun_add ihq
  | mul_X p j ihp =>
    have hX : HasStrictFDerivAt (fun y : Fin 3 → ℝ => y j) (coordProj j) y₀ :=
      (coordProj j).hasStrictFDerivAt
    have hmul := ihp.fun_mul hX
    have heq : (∑ i : Fin 3, (polyGrad (p * X j) y₀ i) • coordProj i) =
      (MvPolynomial.aeval y₀ p) • coordProj j +
      (y₀ j) • (∑ i : Fin 3, (polyGrad p y₀ i) • coordProj i) := by
      ext v
      simp only [coordProj, FunLike.coe_sum, FunLike.coe_smul,
        add_apply, ContinuousLinearMap.proj_apply, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, polyGrad, Derivation.leibniz, MvPolynomial.pderiv_X,
        map_add, map_mul, MvPolynomial.aeval_X]
      fin_cases j <;> simp [Fin.sum_univ_three] <;> ring
    rw [heq]
    have hfn : (fun y : Fin 3 → ℝ => MvPolynomial.aeval y (p * X j)) =
        fun y => MvPolynomial.aeval y p * y j := by
      funext y; simp [map_mul]
    rw [hfn]
    exact hmul

private lemma hasStrictFDerivAt_sqDist (x y₀ : Fin 3 → ℝ) :
    HasStrictFDerivAt (sqDist x)
      (∑ i : Fin 3, (2 * (y₀ i - x i)) • coordProj i) y₀ := by
  have hterm : ∀ i : Fin 3,
      HasStrictFDerivAt (fun y : Fin 3 → ℝ => (y i - x i) ^ 2)
        ((2 * (y₀ i - x i)) • coordProj i) y₀ := by
    intro i
    have hsub : HasStrictFDerivAt (fun y : Fin 3 → ℝ => y i - x i) (coordProj i) y₀ := by
      have h := (coordProj i).hasStrictFDerivAt.fun_sub (hasStrictFDerivAt_const (x i) y₀)
      rwa [sub_zero] at h
    have hmul := hsub.fun_mul hsub
    have hfn : (fun y : Fin 3 → ℝ => (y i - x i) ^ 2) =
        fun y => (y i - x i) * (y i - x i) := by
      funext y; ring
    have hder : (2 * (y₀ i - x i)) • coordProj i =
        (y₀ i - x i) • coordProj i + (y₀ i - x i) • coordProj i := by
      ext v
      simp only [add_apply, smul_apply, smul_eq_mul]
      ring
    rw [hfn, hder]
    exact hmul
  unfold sqDist
  exact HasStrictFDerivAt.fun_sum fun i _ => hterm i

-- Part 2: First-order algebraic Lagrange multiplier equation at smooth local minimizers.
private lemma part2_lagrange_ed (f : MvPolynomial (Fin 3) ℝ) (x y₀ : Fin 3 → ℝ)
    (hy₀ : y₀ ∈ zeroSet f) (hmin : IsLocalMinOn (sqDist x) (zeroSet f) y₀)
    (hsmooth : polyGrad f y₀ ≠ 0) :
    ∃ lam : ℝ, ∀ i : Fin 3, y₀ i - x i = lam * polyGrad f y₀ i := by
  have hset : {y : Fin 3 → ℝ | MvPolynomial.aeval y f = MvPolynomial.aeval y₀ f} = zeroSet f := by
    ext y
    have hy0 : MvPolynomial.aeval y₀ f = 0 := hy₀
    simp [zeroSet, hy0]
  have hextr : IsLocalExtrOn (sqDist x)
      {y : Fin 3 → ℝ | MvPolynomial.aeval y f = MvPolynomial.aeval y₀ f} y₀ := by
    rw [hset]
    exact Or.inl hmin
  obtain ⟨a, b, hab, hcomb⟩ := hextr.exists_multipliers_of_hasStrictFDerivAt_1d
    (hasStrictFDerivAt_aeval f y₀) (hasStrictFDerivAt_sqDist x y₀)
  have hcoord : ∀ i : Fin 3, a * polyGrad f y₀ i + b * (2 * (y₀ i - x i)) = 0 := by
    intro i
    have h := congr_arg (fun L : StrongDual ℝ (Fin 3 → ℝ) => L (Pi.single i (1 : ℝ))) hcomb
    simp only [coordProj, add_apply, smul_apply, sum_apply,
      ContinuousLinearMap.proj_apply, zero_apply, smul_eq_mul] at h
    fin_cases i
    · simp [Fin.sum_univ_three] at h; dsimp; linarith
    · simp [Fin.sum_univ_three] at h; dsimp; linarith
    · simp [Fin.sum_univ_three] at h; dsimp; linarith
  have hb : b ≠ 0 := by
    intro hb0
    have ha : a ≠ 0 := by
      intro ha0
      exact hab (Prod.ext ha0 hb0)
    apply hsmooth
    funext i
    have hi := hcoord i
    rw [hb0, zero_mul, add_zero] at hi
    exact (mul_eq_zero.mp hi).resolve_left ha
  refine ⟨-a / (2 * b), fun i => ?_⟩
  have hi := hcoord i
  have h2b : 2 * b ≠ 0 := mul_ne_zero two_ne_zero hb
  field_simp [h2b]
  linarith

-- Part 3: Unit sphere S^2 exact ED critical locus (EDdegree = 2) and focal locus at x = 0.
private lemma aeval_spherePoly (y : Fin 3 → ℝ) :
    MvPolynomial.aeval y spherePoly = sqDist 0 y - 1 := by
  simp only [spherePoly, sqDist, Fin.sum_univ_three, map_sub, map_add, map_pow,
    map_one, MvPolynomial.aeval_X, Pi.zero_apply, sub_zero]

private lemma mem_zeroSet_spherePoly (y : Fin 3 → ℝ) :
    y ∈ zeroSet spherePoly ↔ sqDist 0 y = 1 := by
  simp only [zeroSet, Set.mem_ofPred_eq, aeval_spherePoly, sub_eq_zero]

private lemma polyGrad_spherePoly (y : Fin 3 → ℝ) (i : Fin 3) :
    polyGrad spherePoly y i = 2 * y i := by
  fin_cases i <;>
    simp [polyGrad, spherePoly, MvPolynomial.pderiv_X, Derivation.leibniz_pow]

private lemma sphere_compact : IsCompact (zeroSet spherePoly) := by
  have hclosed : IsClosed (zeroSet spherePoly) := by
    have heq : zeroSet spherePoly = {y : Fin 3 → ℝ | sqDist 0 y = 1} := by
      ext y; exact mem_zeroSet_spherePoly y
    rw [heq]
    exact isClosed_eq (continuous_sqDist 0) continuous_const
  have hbox : IsCompact (Set.pi Set.univ fun _ : Fin 3 => Set.Icc (-1 : ℝ) 1) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  refine hbox.of_isClosed_subset hclosed ?_
  intro y hy i _
  have h1 : sqDist 0 y = 1 := (mem_zeroSet_spherePoly y).mp hy
  have hle : (y i) ^ 2 ≤ 1 := by
    rw [← h1]
    have hterm : (y i - 0) ^ 2 ≤ ∑ j : Fin 3, (y j - 0) ^ 2 :=
      Finset.single_le_sum (fun j _ => sq_nonneg (y j - 0)) (Finset.mem_univ i)
    simpa [sqDist] using hterm
  exact ⟨by nlinarith, by nlinarith⟩

private lemma sphere_nonempty : (zeroSet spherePoly).Nonempty := by
  refine ⟨![1, 0, 0], ?_⟩
  rw [mem_zeroSet_spherePoly]
  simp [sqDist, Fin.sum_univ_three]

private lemma part3_unit_sphere :
    IsCompact (zeroSet spherePoly) ∧
    (zeroSet spherePoly).Nonempty ∧
    (∀ x : Fin 3 → ℝ, x ≠ 0 →
      let r : ℝ := Real.sqrt (sqDist 0 x)
      let yPos : Fin 3 → ℝ := fun i => x i / r
      let yNeg : Fin 3 → ℝ := fun i => -x i / r
      yPos ≠ yNeg ∧
      {y ∈ zeroSet spherePoly |
        ∃ lam : ℝ, ∀ i : Fin 3, y i - x i = lam * polyGrad spherePoly y i} = {yPos, yNeg} ∧
      (∀ y ∈ zeroSet spherePoly, sqDist x yPos ≤ sqDist x y ∧ sqDist x y ≤ sqDist x yNeg) ∧
      (∀ y ∈ zeroSet spherePoly, sqDist x y = sqDist x yPos → y = yPos)) ∧
    (∀ y ∈ zeroSet spherePoly, sqDist 0 y = 1) := by
  refine ⟨sphere_compact, sphere_nonempty, ?_, fun y hy => (mem_zeroSet_spherePoly y).mp hy⟩
  intro x hx
  set r : ℝ := Real.sqrt (sqDist 0 x)
  set yPos : Fin 3 → ℝ := fun i => x i / r
  set yNeg : Fin 3 → ℝ := fun i => -x i / r
  have hxpos : 0 < sqDist 0 x :=
    lt_of_le_of_ne (sqDist_nonneg 0 x) (Ne.symm (mt (sqDist_eq_zero_iff 0 x).mp hx))
  have hrpos : 0 < r := Real.sqrt_pos.mpr hxpos
  have hrne : r ≠ 0 := ne_of_gt hrpos
  have hrsq : r ^ 2 = sqDist 0 x := Real.sq_sqrt (le_of_lt hxpos)
  have hyPos_mem : yPos ∈ zeroSet spherePoly := by
    rw [mem_zeroSet_spherePoly]
    simp only [sqDist, yPos, Fin.sum_univ_three, Pi.zero_apply, sub_zero]
    have hrsq' : r ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
      simpa [sqDist, Fin.sum_univ_three] using hrsq
    field_simp [hrne]
    linarith
  have hyNeg_mem : yNeg ∈ zeroSet spherePoly := by
    rw [mem_zeroSet_spherePoly]
    simp only [sqDist, yNeg, Fin.sum_univ_three, Pi.zero_apply, sub_zero]
    have hrsq' : r ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
      simpa [sqDist, Fin.sum_univ_three] using hrsq
    field_simp [hrne]
    linarith
  have hne_pn : yPos ≠ yNeg := by
    intro heq
    apply hx
    funext i
    have hi := congr_fun heq i
    simp only [yPos, yNeg] at hi
    field_simp [hrne] at hi
    simp only [Pi.zero_apply]
    linarith
  have hcrit : {y ∈ zeroSet spherePoly |
      ∃ lam : ℝ, ∀ i : Fin 3, y i - x i = lam * polyGrad spherePoly y i} = {yPos, yNeg} := by
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hy, lam, hlam⟩
      have hy1 : sqDist 0 y = 1 := (mem_zeroSet_spherePoly y).mp hy
      have hcoord : ∀ i : Fin 3, (1 - 2 * lam) * y i = x i := by
        intro i
        have hi := hlam i
        rw [polyGrad_spherePoly] at hi
        linarith
      have hsq : (1 - 2 * lam) ^ 2 = r ^ 2 := by
        have h1 : sqDist 0 x = (1 - 2 * lam) ^ 2 * sqDist 0 y := by
          simp only [sqDist, Fin.sum_univ_three, Pi.zero_apply, sub_zero]
          rw [← hcoord 0, ← hcoord 1, ← hcoord 2]
          ring
        rw [hy1, mul_one] at h1
        linarith [hrsq]
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hpos | hneg
      · left
        funext i
        have hi := hcoord i
        rw [hpos] at hi
        simp only [yPos]
        exact (eq_div_iff hrne).mpr (by linarith)
      · right
        funext i
        have hi := hcoord i
        rw [hneg] at hi
        simp only [yNeg]
        exact (eq_div_iff hrne).mpr (by linarith)
    · rintro (rfl | rfl)
      · refine ⟨hyPos_mem, (1 - r) / 2, fun i => ?_⟩
        rw [polyGrad_spherePoly]
        simp only [yPos]
        field_simp [hrne]
      · refine ⟨hyNeg_mem, (1 + r) / 2, fun i => ?_⟩
        rw [polyGrad_spherePoly]
        simp only [yNeg]
        field_simp [hrne]
        ring
  have hdiff_pos : ∀ y ∈ zeroSet spherePoly,
      sqDist x y - sqDist x yPos = r * sqDist yPos y := by
    intro y hy
    have hy1 : y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 = 1 := by
      simpa [sqDist, Fin.sum_univ_three] using (mem_zeroSet_spherePoly y).mp hy
    have hx1 : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = r ^ 2 := by
      simpa [sqDist, Fin.sum_univ_three] using hrsq.symm
    simp only [sqDist, yPos, Fin.sum_univ_three]
    field_simp [hrne]
    linear_combination r ^ 2 * (1 - r) * hy1 + (r - 1) * hx1
  have hdiff_neg : ∀ y ∈ zeroSet spherePoly,
      sqDist x yNeg - sqDist x y = r * sqDist yNeg y := by
    intro y hy
    have hy1 : y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 = 1 := by
      simpa [sqDist, Fin.sum_univ_three] using (mem_zeroSet_spherePoly y).mp hy
    have hx1 : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = r ^ 2 := by
      simpa [sqDist, Fin.sum_univ_three] using hrsq.symm
    simp only [sqDist, yNeg, Fin.sum_univ_three]
    field_simp [hrne]
    linear_combination -r ^ 2 * (1 + r) * hy1 + (1 + r) * hx1
  refine ⟨hne_pn, hcrit, ?_, ?_⟩
  · intro y hy
    have h1 := hdiff_pos y hy
    have h2 := hdiff_neg y hy
    have hnn1 : 0 ≤ r * sqDist yPos y := mul_nonneg (le_of_lt hrpos) (sqDist_nonneg yPos y)
    have hnn2 : 0 ≤ r * sqDist yNeg y := mul_nonneg (le_of_lt hrpos) (sqDist_nonneg yNeg y)
    exact ⟨by linarith, by linarith⟩
  · intro y hy heq
    have h1 := hdiff_pos y hy
    rw [heq, sub_self] at h1
    have h0 : sqDist yPos y = 0 := (mul_eq_zero.mp h1.symm).resolve_left hrne
    exact (sqDist_eq_zero_iff yPos y).mp h0

-- Part 4: Triaxial ellipsoid reduction to degree-6 univariate secular polynomial.
private lemma polyGrad_ellipsoidPoly (a y : Fin 3 → ℝ) (i : Fin 3) :
    polyGrad (ellipsoidPoly a) y i = 2 * a i * y i := by
  fin_cases i <;>
    simp [polyGrad, ellipsoidPoly, Fin.sum_univ_three, MvPolynomial.pderiv_X,
      Derivation.leibniz_pow] <;>
    ring

private lemma factor_natDegree {c : ℝ} (hc : c ≠ 0) :
    ((1 - Polynomial.C c * Polynomial.X) ^ 2).natDegree = 2 ∧
    (1 - Polynomial.C c * Polynomial.X) ^ 2 ≠ 0 := by
  have hlin : (1 - Polynomial.C c * Polynomial.X).natDegree = 1 := by
    have heq : (1 : Polynomial ℝ) - Polynomial.C c * Polynomial.X =
        Polynomial.C (-c) * Polynomial.X + Polynomial.C 1 := by
      simp [map_neg]; ring
    have h1 : (Polynomial.C (-c) * Polynomial.X).natDegree = 1 :=
      Polynomial.natDegree_C_mul_X (-c) (neg_ne_zero.mpr hc)
    rw [heq, Polynomial.natDegree_add_eq_left_of_natDegree_lt
      (by rw [Polynomial.natDegree_C, h1]; omega), h1]
  have hlin_ne : (1 : Polynomial ℝ) - Polynomial.C c * Polynomial.X ≠ 0 := by
    intro h0
    rw [h0, Polynomial.natDegree_zero] at hlin
    exact zero_ne_one hlin
  refine ⟨?_, pow_ne_zero 2 hlin_ne⟩
  rw [Polynomial.natDegree_pow, hlin]

private lemma secularPoly_natDegree (a x : Fin 3 → ℝ) (ha : ∀ i, 0 < a i) :
    (secularPoly a x).natDegree = 6 := by
  set p : Fin 3 → Polynomial ℝ := fun j => (1 - Polynomial.C (2 * a j) * Polynomial.X) ^ 2
  have hp_deg : ∀ j : Fin 3, (p j).natDegree = 2 := fun j =>
    (factor_natDegree (mul_ne_zero two_ne_zero (ne_of_gt (ha j)))).1
  have hp_ne : ∀ j : Fin 3, p j ≠ 0 := fun j =>
    (factor_natDegree (mul_ne_zero two_ne_zero (ne_of_gt (ha j)))).2
  set Q : Polynomial ℝ := ∏ j : Fin 3, p j
  set S : Polynomial ℝ :=
    ∑ i : Fin 3, Polynomial.C (a i * x i ^ 2) * ∏ j ∈ Finset.univ.erase i, p j
  have hQ_deg : Q.natDegree = 6 := by
    rw [Polynomial.natDegree_prod _ _ (fun j _ => hp_ne j)]
    simp [hp_deg]
  have hS_deg : S.natDegree ≤ 4 := by
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ => ?_
    calc (Polynomial.C (a i * x i ^ 2) * ∏ j ∈ Finset.univ.erase i, p j).natDegree
        ≤ (Polynomial.C (a i * x i ^ 2)).natDegree +
            (∏ j ∈ Finset.univ.erase i, p j).natDegree := Polynomial.natDegree_mul_le
      _ = 0 + (∏ j ∈ Finset.univ.erase i, p j).natDegree := by rw [Polynomial.natDegree_C]
      _ = (∏ j ∈ Finset.univ.erase i, p j).natDegree := zero_add _
      _ ≤ ∑ j ∈ Finset.univ.erase i, (p j).natDegree := Polynomial.natDegree_prod_le _ _
      _ = 4 := by
        simp [hp_deg, Finset.card_erase_of_mem (Finset.mem_univ i)]
  have hlt : S.natDegree < Q.natDegree := by omega
  change (S - Q).natDegree = 6
  rw [Polynomial.natDegree_sub_eq_right_of_natDegree_lt hlt, hQ_deg]

private lemma part4_ellipsoid_secular (a x : Fin 3 → ℝ) (ha : ∀ i, 0 < a i) :
    (secularPoly a x).natDegree = 6 ∧
    (∀ y ∈ zeroSet (ellipsoidPoly a), ∀ lam : ℝ,
      (∀ i : Fin 3, y i - x i = lam * polyGrad (ellipsoidPoly a) y i) →
      (secularPoly a x).eval lam = 0 ∧
      ((∀ i, x i ≠ 0) →
        ∀ i : Fin 3, 1 - 2 * lam * a i ≠ 0 ∧ y i = x i / (1 - 2 * lam * a i))) := by
  refine ⟨secularPoly_natDegree a x ha, ?_⟩
  intro y hy lam hlam
  have hy_eq : a 0 * y 0 ^ 2 + a 1 * y 1 ^ 2 + a 2 * y 2 ^ 2 = 1 := by
    have h0 : MvPolynomial.aeval y (ellipsoidPoly a) = 0 := hy
    simp only [ellipsoidPoly, Fin.sum_univ_three, map_sub, map_add, map_mul, map_pow,
      map_one, MvPolynomial.aeval_C, MvPolynomial.aeval_X, Algebra.algebraMap_self,
      RingHom.id_apply] at h0
    linarith
  have hcoord : ∀ i : Fin 3, y i * (1 - 2 * lam * a i) = x i := by
    intro i
    have hi := hlam i
    rw [polyGrad_ellipsoidPoly] at hi
    linarith
  constructor
  · have h0 : Finset.univ.erase (0 : Fin 3) = {1, 2} := by decide
    have h1 : Finset.univ.erase (1 : Fin 3) = {0, 2} := by decide
    have h2 : Finset.univ.erase (2 : Fin 3) = {0, 1} := by decide
    simp only [secularPoly, Fin.sum_univ_three, Fin.prod_univ_three, h0, h1, h2,
      Finset.prod_pair (by decide : (1 : Fin 3) ≠ 2),
      Finset.prod_pair (by decide : (0 : Fin 3) ≠ 2),
      Finset.prod_pair (by decide : (0 : Fin 3) ≠ 1),
      Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_one, Polynomial.eval_X]
    rw [← hcoord 0, ← hcoord 1, ← hcoord 2]
    linear_combination
      ((1 - 2 * a 0 * lam) ^ 2 * (1 - 2 * a 1 * lam) ^ 2 * (1 - 2 * a 2 * lam) ^ 2) * hy_eq
  · intro hxne i
    have hi := hcoord i
    have hdenom : 1 - 2 * lam * a i ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hi
      exact hxne i hi.symm
    exact ⟨hdenom, (eq_div_iff hdenom).mpr hi⟩

end OMA.P_mo_189282

theorem OMA.solution : type_of% @OMA.S_mo_189282.main := by
  exact ⟨OMA.P_mo_189282.part1_compact_nearest,
    OMA.P_mo_189282.part2_lagrange_ed,
    OMA.P_mo_189282.part3_unit_sphere,
    OMA.P_mo_189282.part4_ellipsoid_secular⟩
