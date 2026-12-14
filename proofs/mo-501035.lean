import OMAStatements.S_mo_501035
import Mathlib.RingTheory.Jacobson.Ring

/-!
# Proof of MO 501035: When Does the Dual Variety of a Smooth Surface Contain a Line?

We prove `OMA.S_mo_501035.main`: for a smooth homogeneous quaternary form `F(x, y, z, w)` of degree
`d ≥ 1` over an algebraically closed field `K` of characteristic zero, the plane sections
`F(x, y, z, a z)` (`∀ a ∈ K`) and `F(x, y, 0, w)` are all singular if and only if `d ≥ 2` and
`F(x, y, 0, 0) = 0` for all `x, y ∈ K`.

- **(`⇐`)**: If `d ≥ 2` and `F(x, y, 0, 0) = 0`, then every plane section `G(x, y, z)` through
  `L = {z = w = 0}` vanishes at `z = 0`, so `G = z · H` with `H` homogeneous of degree `d - 1 ≥ 1`.
  Since `K` is algebraically closed, `H(x, y, 0)` has a nontrivial zero `(x₀, y₀)`, which is a
  singular point `(x₀, y₀, 0)` of `G`.
- **(`⇒`)**: First `d = 1` is impossible since smoothness forbids `F` from vanishing identically on
  more than one plane. Assuming for contradiction that `F(x₀, y₀, 0, 0) ≠ 0`, smoothness implies
  that only finitely many `a ∈ K` can have a singular point of `F(x, y, z, a z)` with `z = 0`.
  For all other `a ∈ K`, the affine dehomogenization `f(x, y, w) = F(x, y, 1, w)` admits `(x, y)`
  with `f(x, y, a) = ∂_x f(x, y, a) = ∂_y f(x, y, a) = 0` and `∂_w f(x, y, a) ≠ 0`. Passing to the
  Jacobson ring `K(w)[x, y]`, extending `d/dw` from `K(w)` to every maximal quotient
  `K(w)[x, y] / M` (algebraic over `K(w)` by Zariski's lemma, separable in characteristic zero)
  shows `∂_w f ∈ M` for every maximal ideal `M ⊇ (f, ∂_x f, ∂_y f)`. By the Nullstellensatz
  (`Ideal.radical_eq_jacobson`), clearing denominators yields `0 ≠ Q(w) ∈ K[w]` such that
  `Q(w) · (∂_w f)^N ∈ (f, ∂_x f, ∂_y f)`, forcing `Q(a) = 0` for all but finitely many `a ∈ K`,
  contradicting `Infinite K`.
-/

namespace OMA.P_mo_501035

open MvPolynomial OMA.S_mo_501035

/-! ### Section 1: Homogeneity, Chain Rule, and Elementary Polynomial Helpers -/

section BasicHelpers

private lemma weight_one_eq_sum {σ : Type*} (m : σ →₀ ℕ) :
    Finsupp.weight 1 m = m.sum (fun _ k => k) := by
  simp [Finsupp.weight_apply, Finsupp.sum]

private lemma weight_one_eq_fintype_sum {σ : Type*} [Fintype σ] (m : σ →₀ ℕ) :
    Finsupp.weight 1 m = ∑ i : σ, m i := by
  rw [weight_one_eq_sum, Finsupp.sum_fintype _ _ (fun _ => rfl)]

private lemma eval_aeval_eq {K : Type*} [CommRing K] {σ τ : Type*}
    (q : τ → K) (v : σ → MvPolynomial τ K) (P : MvPolynomial σ K) :
    eval q (aeval v P) = eval (fun i => eval q (v i)) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p r hp hr => simp [map_add, hp, hr]
  | mul_X p i hp => simp [map_mul, hp]

private lemma eval_smul_of_isHomogeneous {K : Type*} [CommRing K] {σ : Type*}
    {n : ℕ} {P : MvPolynomial σ K} (hP : P.IsHomogeneous n) (c : K) (p : σ → K) :
    eval (fun i => c * p i) P = c ^ n * eval p P := by
  rw [P.as_sum, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [eval_monomial, eval_monomial]
  have hdeg : m.sum (fun _ k => k) = n := (weight_one_eq_sum m).symm.trans (hP (mem_support_iff.mp hm))
  have hprod : (m.prod fun i k => (c * p i) ^ k) = c ^ n * (m.prod fun i k => p i ^ k) := by
    rw [Finsupp.prod, Finsupp.prod]
    simp_rw [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    rw [show ∑ i ∈ m.support, m i = n from hdeg]
  rw [hprod]
  ring

private lemma isHomogeneous_pderiv {K : Type*} [CommRing K] {σ : Type*} [DecidableEq σ]
    {n : ℕ} {P : MvPolynomial σ K} (hP : P.IsHomogeneous (n + 1)) (i : σ) :
    (pderiv i P).IsHomogeneous n := by
  intro m hm
  rw [coeff_pderiv] at hm
  have h1 : coeff (m + Finsupp.single i 1) P ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hm
    exact hm rfl
  have hdeg := hP h1
  rw [weight_one_eq_sum, Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
    Finsupp.sum_single_index rfl] at hdeg
  rw [weight_one_eq_sum]
  omega

private lemma pderiv_aeval_chain {K : Type*} [CommRing K] {m n : ℕ}
    (v : Fin m → MvPolynomial (Fin n) K) (j : Fin n) (P : MvPolynomial (Fin m) K) :
    pderiv j (aeval v P) = ∑ i : Fin m, aeval v (pderiv i P) * pderiv j (v i) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    simp
  | add p q hp hq =>
    simp [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p k hp =>
    rw [map_mul, Derivation.leibniz, aeval_X, hp]
    simp only [smul_eq_mul]
    rw [Finset.mul_sum]
    have hsum : ∑ i : Fin m, aeval v (pderiv i (p * X k)) * pderiv j (v i) =
        ∑ i : Fin m, (aeval v (pderiv i p) * v k +
          aeval v p * aeval v (pderiv i (X k : MvPolynomial (Fin m) K))) * pderiv j (v i) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, aeval_X]
      ring
    rw [hsum]
    simp_rw [add_mul, Finset.sum_add_distrib]
    have h2 : ∑ i : Fin m, aeval v p * aeval v (pderiv i (X k : MvPolynomial (Fin m) K)) * pderiv j (v i) =
        aeval v p * pderiv j (v k) := by
      rw [Finset.sum_eq_single k]
      · simp
      · intro i _ hik
        rw [pderiv_X, Pi.single_eq_of_ne hik.symm, map_zero, mul_zero, zero_mul]
      · intro hk
        exact absurd (Finset.mem_univ k) hk
    rw [h2]
    have h1 : ∑ i : Fin m, v k * (aeval v (pderiv i p) * pderiv j (v i)) =
        ∑ i : Fin m, aeval v (pderiv i p) * v k * pderiv j (v i) := by
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [h1]
    ring

private lemma eval_planeSection {K : Type*} [CommRing K]
    (F : MvPolynomial (Fin 4) K) (a : K) (q : Fin 3 → K) :
    eval q (planeSection F a) = eval ![q 0, q 1, q 2, a * q 2] F := by
  unfold planeSection
  rw [eval_aeval_eq]
  refine congrArg (fun v => eval v F) ?_
  ext i
  fin_cases i <;> simp

private lemma eval_pderiv_planeSection {K : Type*} [CommRing K]
    (F : MvPolynomial (Fin 4) K) (a : K) (q : Fin 3 → K) :
    (eval q (pderiv 0 (planeSection F a)) = eval ![q 0, q 1, q 2, a * q 2] (pderiv 0 F)) ∧
    (eval q (pderiv 1 (planeSection F a)) = eval ![q 0, q 1, q 2, a * q 2] (pderiv 1 F)) ∧
    (eval q (pderiv 2 (planeSection F a)) =
      eval ![q 0, q 1, q 2, a * q 2] (pderiv 2 F) +
      a * eval ![q 0, q 1, q 2, a * q 2] (pderiv 3 F)) := by
  have hch : ∀ j : Fin 3,
      eval q (pderiv j (planeSection F a)) =
      ∑ i : Fin 4, eval ![q 0, q 1, q 2, a * q 2] (pderiv i F) *
        eval q (pderiv j ((![X 0, X 1, X 2, C a * X 2] : Fin 4 → MvPolynomial (Fin 3) K) i)) := by
    intro j
    unfold planeSection
    rw [pderiv_aeval_chain, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul]
    congr 1
    exact eval_planeSection (pderiv i F) a q
  refine ⟨?_, ?_, ?_⟩
  · rw [hch 0, Fin.sum_univ_four]
    simp
  · rw [hch 1, Fin.sum_univ_four]
    simp
  · rw [hch 2, Fin.sum_univ_four]
    simp [mul_comm]

private lemma isHomogeneous_aeval_linear {K : Type*} [CommRing K] {m n d : ℕ}
    {F : MvPolynomial (Fin m) K} (hF : F.IsHomogeneous d)
    (v : Fin m → MvPolynomial (Fin n) K) (hv : ∀ i, (v i).IsHomogeneous 1) :
    (aeval v F).IsHomogeneous d := by
  rw [F.as_sum, map_sum]
  refine IsHomogeneous.sum _ _ _ fun s hs => ?_
  rw [aeval_monomial]
  have hdeg : s.sum (fun _ k => k) = d := (weight_one_eq_sum s).symm.trans (hF (mem_support_iff.mp hs))
  have hC : (C (coeff s F) : MvPolynomial (Fin n) K).IsHomogeneous 0 := isHomogeneous_C _ _
  have hprod : (s.prod fun i k => v i ^ k).IsHomogeneous d := by
    rw [Finsupp.prod, ← hdeg, Finsupp.sum]
    have : ∀ (t : Finset (Fin m)),
        (∏ i ∈ t, v i ^ s i).IsHomogeneous (∑ i ∈ t, s i) := by
      intro t
      induction t using Finset.cons_induction with
      | empty => simpa using isHomogeneous_one (Fin n) K
      | cons a t ha ih =>
        rw [Finset.prod_cons, Finset.sum_cons]
        have hpow : (v a ^ s a).IsHomogeneous (s a) := by
          simpa using (hv a).pow (s a)
        exact hpow.mul ih
    exact this s.support
  simpa using hC.mul hprod

private lemma isHomogeneous_planeSection {K : Type*} [CommRing K] {d : ℕ}
    {F : MvPolynomial (Fin 4) K} (hF : F.IsHomogeneous d) (a : K) :
    (planeSection F a).IsHomogeneous d := by
  refine isHomogeneous_aeval_linear hF _ fun i => ?_
  fin_cases i
  · exact isHomogeneous_X K 0
  · exact isHomogeneous_X K 1
  · exact isHomogeneous_X K 2
  · simpa using (isHomogeneous_C (Fin 3) a).mul (isHomogeneous_X K 2)

private lemma isHomogeneous_planeSectionInf {K : Type*} [CommRing K] {d : ℕ}
    {F : MvPolynomial (Fin 4) K} (hF : F.IsHomogeneous d) :
    (planeSectionInf F).IsHomogeneous d := by
  refine isHomogeneous_aeval_linear hF _ fun i => ?_
  fin_cases i
  · exact isHomogeneous_X K 0
  · exact isHomogeneous_X K 1
  · exact isHomogeneous_zero (Fin 3) K 1
  · exact isHomogeneous_X K 2

private lemma poly_eq_zero_of_eval_eq_zero {K : Type*} [Field K] [CharZero K]
    (p : Polynomial K) (hp : ∀ x : K, p.eval x = 0) : p = 0 := by
  classical
  have : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  by_contra hne
  have hinf : Set.Infinite (Set.univ : Set K) := Set.infinite_univ
  have hsub : (Set.univ : Set K) ⊆ (p.roots.toFinset : Set K) := fun x _ => by
    simp [Polynomial.mem_roots hne, hp x]
  exact hinf (p.roots.toFinset.finite_toSet.subset hsub)

private lemma mvPoly2_eq_zero_of_eval_eq_zero {K : Type*} [Field K] [CharZero K]
    (P : MvPolynomial (Fin 2) K) (hP : ∀ x y : K, eval ![x, y] P = 0) : P = 0 := by
  let toPP : MvPolynomial (Fin 2) K →ₐ[K] Polynomial (Polynomial K) :=
    aeval ![Polynomial.X, Polynomial.C Polynomial.X]
  let fromPP : Polynomial (Polynomial K) →+* MvPolynomial (Fin 2) K :=
    Polynomial.eval₂RingHom (Polynomial.eval₂RingHom C (X 1)) (X 0)
  have hleft : ∀ R : MvPolynomial (Fin 2) K, fromPP (toPP R) = R := by
    intro R
    induction R using MvPolynomial.induction_on with
    | C a =>
      simp only [toPP, aeval_C, fromPP]
      rw [IsScalarTower.algebraMap_apply K (Polynomial K) (Polynomial (Polynomial K))]
      simp [Polynomial.algebraMap_eq]
    | add p q hp hq => simp [map_add, hp, hq]
    | mul_X p i hp => fin_cases i <;> simp [toPP, fromPP, map_mul, hp]
  have heval : ∀ (x y : K) (R : MvPolynomial (Fin 2) K),
      ((toPP R).map (Polynomial.evalRingHom y)).eval x = eval ![x, y] R := by
    intro x y R
    induction R using MvPolynomial.induction_on with
    | C a =>
      simp only [toPP, aeval_C]
      rw [IsScalarTower.algebraMap_apply K (Polynomial K) (Polynomial (Polynomial K))]
      simp [Polynomial.algebraMap_eq]
    | add p q hp hq => simp [map_add, hp, hq]
    | mul_X p i hp => fin_cases i <;> simp [toPP, map_mul, hp]
  have hQ0 : toPP P = 0 := by
    apply Polynomial.ext
    intro k
    simp only [Polynomial.coeff_zero]
    apply poly_eq_zero_of_eval_eq_zero
    intro y
    have hPy : (toPP P).map (Polynomial.evalRingHom y) = 0 := by
      apply poly_eq_zero_of_eval_eq_zero
      intro x
      rw [heval x y P, hP x y]
    have := congrArg (fun r => r.coeff k) hPy
    simpa [Polynomial.coeff_map] using this
  rw [← hleft P, hQ0, map_zero]

end BasicHelpers

/-! ### Section 2: Sufficient Condition (`⇐`) -/

section Sufficient

private lemma singular_of_vanish_z_zero {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {d : ℕ} (hd : 2 ≤ d) (G : MvPolynomial (Fin 3) K) (hG : G.IsHomogeneous d)
    (hvan : ∀ x y : K, eval ![x, y, 0] G = 0) :
    IsSingularPlaneSection G := by
  let G0 : MvPolynomial (Fin 2) K := aeval ![X 0, X 1, 0] G
  have hG0 : G0 = 0 := by
    apply mvPoly2_eq_zero_of_eval_eq_zero
    intro x y
    have : eval ![x, y] G0 = eval ![x, y, 0] G := by
      unfold G0
      rw [eval_aeval_eq]
      refine congrArg (fun v => eval v G) ?_
      ext i
      fin_cases i <;> simp
    rw [this, hvan x y]
  have hpos : ∀ m ∈ G.support, 1 ≤ m 2 := by
    intro m hm
    by_contra hlt
    have hm2 : m 2 = 0 := Nat.eq_zero_of_not_pos (by omega)
    let m' : Fin 2 →₀ ℕ := Finsupp.single 0 (m 0) + Finsupp.single 1 (m 1)
    have hcoeff : coeff m' G0 = coeff m G := by
      unfold G0
      conv_lhs => rw [G.as_sum, map_sum, MvPolynomial.coeff_sum]
      rw [Finset.sum_eq_single m]
      · rw [aeval_monomial, MvPolynomial.algebraMap_eq, coeff_C_mul]
        have hprod : (m.prod fun i k => (![X 0, X 1, (0 : MvPolynomial (Fin 2) K)] : Fin 3 → MvPolynomial (Fin 2) K) i ^ k) =
            monomial m' 1 := by
          rw [Finsupp.prod_of_support_subset m (Finset.subset_univ _) _ (fun _ _ => pow_zero _)]
          rw [Fin.prod_univ_three]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, hm2, pow_zero,
            mul_one]
          rw [X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul, one_mul]
        rw [hprod, coeff_monomial, if_pos rfl, mul_one]
      · intro s _ hsm
        rw [aeval_monomial, MvPolynomial.algebraMap_eq, coeff_C_mul]
        by_cases hs2 : s 2 = 0
        · let s' : Fin 2 →₀ ℕ := Finsupp.single 0 (s 0) + Finsupp.single 1 (s 1)
          have hprod : (s.prod fun i k => (![X 0, X 1, (0 : MvPolynomial (Fin 2) K)] : Fin 3 → MvPolynomial (Fin 2) K) i ^ k) =
              monomial s' 1 := by
            rw [Finsupp.prod_of_support_subset s (Finset.subset_univ _) _ (fun _ _ => pow_zero _)]
            rw [Fin.prod_univ_three]
            simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, hs2, pow_zero,
              mul_one]
            rw [X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul, one_mul]
          rw [hprod, coeff_monomial, if_neg, mul_zero]
          intro heq
          apply hsm
          ext i
          fin_cases i
          · have := congrArg (fun f : Fin 2 →₀ ℕ => f 0) heq
            simpa [s', m'] using this
          · have := congrArg (fun f : Fin 2 →₀ ℕ => f 1) heq
            simpa [s', m'] using this
          · exact hs2.trans hm2.symm
        · have hprod0 : (s.prod fun i k => (![X 0, X 1, (0 : MvPolynomial (Fin 2) K)] : Fin 3 → MvPolynomial (Fin 2) K) i ^ k) = 0 := by
            rw [Finsupp.prod_of_support_subset s (Finset.subset_univ _) _ (fun _ _ => pow_zero _)]
            rw [Fin.prod_univ_three]
            simp [zero_pow hs2]
          rw [hprod0, coeff_zero, mul_zero]
      · intro hnot
        exact absurd hm hnot
    rw [hG0, coeff_zero] at hcoeff
    exact (mem_support_iff.mp hm) hcoeff.symm
  let H : MvPolynomial (Fin 3) K :=
    ∑ m ∈ G.support, monomial (m - Finsupp.single 2 1) (coeff m G)
  have hGH : G = X 2 * H := by
    rw [G.as_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [X, monomial_mul, one_mul]
    refine congrArg (fun e => monomial e (coeff m G)) ?_
    ext i
    have h1 := hpos m hm
    fin_cases i
    · simp
    · simp
    · simp; omega
  have hHhom : H.IsHomogeneous (d - 1) := by
    refine IsHomogeneous.sum _ _ _ fun m hm => ?_
    intro s hs
    rw [coeff_monomial] at hs
    split_ifs at hs with heq
    · subst heq
      have hdeg : m 0 + m 1 + m 2 = d := by
        have := hG (mem_support_iff.mp hm)
        rw [weight_one_eq_fintype_sum, Fin.sum_univ_three] at this
        exact this
      have h1 := hpos m hm
      rw [weight_one_eq_fintype_sum, Fin.sum_univ_three]
      simp only [Finsupp.tsub_apply, Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne (by decide : (0 : Fin 3) ≠ 2),
        Finsupp.single_eq_of_ne (by decide : (1 : Fin 3) ≠ 2), Nat.sub_zero]
      omega
    · exact absurd rfl hs
  have hroot : ∃ x0 y0 : K, (x0 ≠ 0 ∨ y0 ≠ 0) ∧ eval ![x0, y0, 0] H = 0 := by
    by_cases h10 : eval ![1, 0, 0] H = 0
    · exact ⟨1, 0, Or.inl one_ne_zero, h10⟩
    · let p : Polynomial K := aeval ![Polynomial.X, 1, 0] H
      have hp_coeff : p.coeff (d - 1) = eval ![1, 0, 0] H := by
        unfold p
        rw [H.as_sum, map_sum, map_sum, Polynomial.finsetSum_coeff]
        refine Finset.sum_congr rfl fun m hm => ?_
        rw [aeval_monomial, eval_monomial, Polynomial.algebraMap_eq, Polynomial.coeff_C_mul]
        have hdeg : m 0 + m 1 + m 2 = d - 1 := by
          have := hHhom (mem_support_iff.mp hm)
          rw [weight_one_eq_fintype_sum, Fin.sum_univ_three] at this
          exact this
        rw [Finsupp.prod_of_support_subset m (Finset.subset_univ _) _ (fun _ _ => pow_zero _)]
        rw [Finsupp.prod_of_support_subset m (Finset.subset_univ _) _ (fun _ _ => pow_zero _)]
        rw [Fin.prod_univ_three, Fin.prod_univ_three]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, one_pow,
          mul_one, one_mul]
        by_cases hm2 : m 2 = 0
        · simp only [hm2, pow_zero, mul_one, Polynomial.coeff_X_pow]
          by_cases hm1 : m 1 = 0
          · have hm0 : m 0 = d - 1 := by omega
            simp [hm1, hm0]
          · have hm0 : d - 1 ≠ m 0 := by omega
            simp [hm0, zero_pow hm1]
        · simp [zero_pow hm2]
      have hp_deg : p.degree ≠ 0 := by
        intro h0
        have hle : p.natDegree ≤ 0 := by
          rw [Polynomial.natDegree_le_iff_degree_le, h0]
          exact le_rfl
        have hc0 : p.coeff (d - 1) = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        exact h10 (hp_coeff.symm.trans hc0)
      obtain ⟨t0, ht0⟩ := IsAlgClosed.exists_root p hp_deg
      refine ⟨t0, 1, Or.inr one_ne_zero, ?_⟩
      have hev : p.eval t0 = eval ![t0, 1, 0] H := by
        unfold p
        rw [H.as_sum, map_sum, map_sum, Polynomial.eval_finsetSum]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [aeval_monomial, eval_monomial, Polynomial.algebraMap_eq, Polynomial.eval_mul,
          Polynomial.eval_C]
        congr 1
        rw [Finsupp.prod_of_support_subset m (Finset.subset_univ _) _ (fun _ _ => pow_zero _)]
        rw [Finsupp.prod_of_support_subset m (Finset.subset_univ _) _ (fun _ _ => pow_zero _)]
        rw [Fin.prod_univ_three, Fin.prod_univ_three]
        simp [Polynomial.eval_mul, Polynomial.eval_pow]
      exact hev.symm.trans ht0
  obtain ⟨x0, y0, hne, hH0⟩ := hroot
  refine ⟨![x0, y0, 0], ?_, ?_, ?_⟩
  · intro h0
    rcases hne with hx | hy
    · exact hx (congrFun h0 0)
    · exact hy (congrFun h0 1)
  · rw [hGH, map_mul, eval_X]
    simp
  · intro i
    rw [hGH, Derivation.leibniz]
    simp only [smul_eq_mul, map_add, map_mul]
    fin_cases i <;> simp [hH0]

private theorem sufficient_part {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    (d : ℕ) (F : MvPolynomial (Fin 4) K) (hF : F.IsHomogeneous d)
    (hd2 : 2 ≤ d) (hL : ∀ x y : K, eval ![x, y, 0, 0] F = 0) :
    (∀ a : K, IsSingularPlaneSection (planeSection F a)) ∧
      IsSingularPlaneSection (planeSectionInf F) := by
  refine ⟨fun a => singular_of_vanish_z_zero hd2 _ (isHomogeneous_planeSection hF a) ?_,
    singular_of_vanish_z_zero hd2 _ (isHomogeneous_planeSectionInf hF) ?_⟩
  · intro x y
    rw [eval_planeSection]
    simpa using hL x y
  · intro x y
    unfold planeSectionInf
    rw [eval_aeval_eq]
    have hvec : (fun i : Fin 4 =>
        eval ![x, y, 0] ((![X 0, X 1, 0, X 2] : Fin 4 → MvPolynomial (Fin 3) K) i)) =
        ![x, y, 0, 0] := by
      ext i
      fin_cases i <;> simp
    rw [hvec]
    exact hL x y

end Sufficient

/-! ### Section 3: Derivations on Rational Functions and Algebraic Extensions -/

section Derivations

private structure SimpleDeriv (K E : Type*) [CommRing K] [CommRing E] [Algebra K E] where
  toFun : E → E
  map_add' : ∀ a b, toFun (a + b) = toFun a + toFun b
  map_mul' : ∀ a b, toFun (a * b) = toFun a * b + a * toFun b
  map_algebraMap' : ∀ c : K, toFun (algebraMap K E c) = 0

private lemma SimpleDeriv.map_zero {K E : Type*} [CommRing K] [CommRing E] [Algebra K E]
    (D : SimpleDeriv K E) : D.toFun 0 = 0 := by
  have h := D.map_add' 0 0
  rw [add_zero] at h
  exact add_left_cancel (a := D.toFun 0) (by simpa using h.symm)

private lemma SimpleDeriv.map_one {K E : Type*} [CommRing K] [CommRing E] [Algebra K E]
    (D : SimpleDeriv K E) : D.toFun 1 = 0 := by
  simpa using D.map_algebraMap' 1

private lemma SimpleDeriv.map_neg {K E : Type*} [CommRing K] [CommRing E] [Algebra K E]
    (D : SimpleDeriv K E) (a : E) : D.toFun (-a) = -D.toFun a := by
  have h := D.map_add' a (-a)
  rw [add_neg_cancel, D.map_zero] at h
  exact eq_neg_of_add_eq_zero_right h.symm

private lemma SimpleDeriv.map_sub {K E : Type*} [CommRing K] [CommRing E] [Algebra K E]
    (D : SimpleDeriv K E) (a b : E) : D.toFun (a - b) = D.toFun a - D.toFun b := by
  rw [sub_eq_add_neg, D.map_add', D.map_neg, ← sub_eq_add_neg]

private lemma SimpleDeriv.map_sum {K E ι : Type*} [CommRing K] [CommRing E] [Algebra K E]
    (D : SimpleDeriv K E) (s : Finset ι) (f : ι → E) :
    D.toFun (∑ i ∈ s, f i) = ∑ i ∈ s, D.toFun (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using D.map_zero
  | insert a s ha ih => rw [Finset.sum_insert ha, D.map_add', ih, Finset.sum_insert ha]

/-- Underlying function for `d/dw` on `FractionRing (Polynomial K)`. -/
private noncomputable def fracPolyDerivFun (K : Type*) [Field K] :
    FractionRing (Polynomial K) → FractionRing (Polynomial K) :=
  fun x => Localization.liftOn x
    (fun (p : Polynomial K) (q : nonZeroDivisors (Polynomial K)) =>
      Localization.mk (p.derivative * q.1 - p * q.1.derivative) (q * q))
    (by
      intro p₁ p₂ q₁ q₂ h
      rw [Localization.r_iff_exists] at h
      obtain ⟨c, hc⟩ := h
      have h1 : c.1 * (q₂.1 * p₁) = c.1 * (q₁.1 * p₂) := hc
      have h2 : q₂.1 * p₁ = q₁.1 * p₂ := mul_left_cancel₀ (nonZeroDivisors.ne_zero c.2) h1
      rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists]
      refine ⟨1, ?_⟩
      have hd : (q₂.1 * p₁).derivative = (q₁.1 * p₂).derivative := congrArg Polynomial.derivative h2
      simp only [Polynomial.derivative_mul] at hd
      simp only [OneMemClass.coe_one, one_mul, Submonoid.coe_mul]
      have hkey : (q₂.1 * q₂.1) * (p₁.derivative * q₁.1 - p₁ * q₁.1.derivative) -
          (q₁.1 * q₁.1) * (p₂.derivative * q₂.1 - p₂ * q₂.1.derivative) =
          q₁.1 * q₂.1 * ((q₂.1.derivative * p₁ + q₂.1 * p₁.derivative) -
            (q₁.1.derivative * p₂ + q₁.1 * p₂.derivative)) -
          (q₁.1 * q₂.1.derivative + q₂.1 * q₁.1.derivative) * (q₂.1 * p₁ - q₁.1 * p₂) := by ring
      rw [hd, h2] at hkey
      simp only [sub_self, mul_zero] at hkey
      exact sub_eq_zero.mp hkey)

/-- The standard derivation `d/dw` on `FractionRing (Polynomial K)`. -/
private noncomputable def fracPolyDeriv (K : Type*) [Field K] :
    SimpleDeriv K (FractionRing (Polynomial K)) where
  toFun := fracPolyDerivFun K
  map_add' a b := by
    induction a using Localization.induction_on with
    | H x =>
      induction b using Localization.induction_on with
      | H y =>
        rcases x with ⟨p₁, q₁⟩
        rcases y with ⟨p₂, q₂⟩
        dsimp only [fracPolyDerivFun]
        rw [Localization.add_mk, Localization.liftOn_mk, Localization.liftOn_mk,
          Localization.liftOn_mk, Localization.add_mk, Localization.mk_eq_mk_iff,
          Localization.r_iff_exists]
        refine ⟨1, ?_⟩
        simp only [OneMemClass.coe_one, one_mul, Submonoid.coe_mul, Polynomial.derivative_add,
          Polynomial.derivative_mul]
        ring
  map_mul' a b := by
    induction a using Localization.induction_on with
    | H x =>
      induction b using Localization.induction_on with
      | H y =>
        rcases x with ⟨p₁, q₁⟩
        rcases y with ⟨p₂, q₂⟩
        dsimp only [fracPolyDerivFun]
        rw [Localization.mk_mul, Localization.liftOn_mk, Localization.liftOn_mk,
          Localization.liftOn_mk, Localization.mk_mul, Localization.mk_mul, Localization.add_mk,
          Localization.mk_eq_mk_iff, Localization.r_iff_exists]
        refine ⟨1, ?_⟩
        simp only [OneMemClass.coe_one, one_mul, Submonoid.coe_mul, Polynomial.derivative_mul]
        ring
  map_algebraMap' c := by
    have h : algebraMap K (FractionRing (Polynomial K)) c =
        Localization.mk (Polynomial.C c) 1 := by
      rw [IsScalarTower.algebraMap_apply K (Polynomial K) (FractionRing (Polynomial K))]
      exact (Localization.mk_one_eq_algebraMap (Polynomial.C c)).symm
    dsimp only [fracPolyDerivFun]
    rw [h, Localization.liftOn_mk]
    simp

private lemma fracPolyDeriv_X (K : Type*) [Field K] :
    (fracPolyDeriv K).toFun (algebraMap (Polynomial K) (FractionRing (Polynomial K)) Polynomial.X) = 1 := by
  rw [← Localization.mk_one_eq_algebraMap]
  dsimp only [fracPolyDeriv, fracPolyDerivFun]
  rw [Localization.liftOn_mk]
  simp

/-- Coefficient-wise application of a derivation `D : SimpleDeriv K E` to `Polynomial E`. -/
private noncomputable def polyCoeffDeriv {K E : Type*} [CommRing K] [CommRing E] [Algebra K E]
    (D : SimpleDeriv K E) (P : Polynomial E) : Polynomial E :=
  ∑ k ∈ P.support, Polynomial.monomial k (D.toFun (P.coeff k))

private lemma coeff_polyCoeffDeriv {K E : Type*} [CommRing K] [CommRing E] [Algebra K E]
    (D : SimpleDeriv K E) (P : Polynomial E) (n : ℕ) :
    (polyCoeffDeriv D P).coeff n = D.toFun (P.coeff n) := by
  unfold polyCoeffDeriv
  rw [Polynomial.finsetSum_coeff]
  by_cases hn : n ∈ P.support
  · rw [Finset.sum_eq_single n]
    · simp
    · intro k _ hkn
      simp [Polynomial.coeff_monomial, hkn]
    · intro h; exact absurd hn h
  · rw [Polynomial.notMem_support_iff.mp hn, D.map_zero]
    refine Finset.sum_eq_zero fun k hk => ?_
    have hkn : k ≠ n := fun h => hn (h ▸ hk)
    simp [Polynomial.coeff_monomial, hkn]

private lemma polyCoeffDeriv_add {K E : Type*} [CommRing K] [CommRing E] [Algebra K E]
    (D : SimpleDeriv K E) (P Q : Polynomial E) :
    polyCoeffDeriv D (P + Q) = polyCoeffDeriv D P + polyCoeffDeriv D Q := by
  ext n
  rw [Polynomial.coeff_add, coeff_polyCoeffDeriv, coeff_polyCoeffDeriv, coeff_polyCoeffDeriv,
    Polynomial.coeff_add, D.map_add']

private lemma polyCoeffDeriv_mul {K E : Type*} [CommRing K] [CommRing E] [Algebra K E]
    (D : SimpleDeriv K E) (P Q : Polynomial E) :
    polyCoeffDeriv D (P * Q) = polyCoeffDeriv D P * Q + P * polyCoeffDeriv D Q := by
  ext n
  rw [Polynomial.coeff_add, coeff_polyCoeffDeriv, Polynomial.coeff_mul, Polynomial.coeff_mul,
    Polynomial.coeff_mul, D.map_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ij _ => ?_
  rw [D.map_mul', coeff_polyCoeffDeriv, coeff_polyCoeffDeriv]

private lemma polyCoeffDeriv_C {K E : Type*} [CommRing K] [CommRing E] [Algebra K E]
    (D : SimpleDeriv K E) (a : E) :
    polyCoeffDeriv D (Polynomial.C a) = Polynomial.C (D.toFun a) := by
  ext n
  rw [coeff_polyCoeffDeriv, Polynomial.coeff_C, Polynomial.coeff_C]
  split_ifs
  · rfl
  · exact D.map_zero

/-- Extend a `K`-derivation `D : SimpleDeriv K E` from a field `E` of characteristic zero to
the simple field extension `E[t] ⧸ Ideal.span {P}` for any irreducible `P : Polynomial E`. -/
private noncomputable def extendDerivQuot {K E : Type*} [Field K] [Field E] [Algebra K E]
    [CharZero E] (D : SimpleDeriv K E) (P : Polynomial E) (hP : Irreducible P) :
    letI : (Ideal.span ({P} : Set (Polynomial E))).IsMaximal :=
      PrincipalIdealRing.isMaximal_of_irreducible hP
    SimpleDeriv K (Polynomial E ⧸ Ideal.span ({P} : Set (Polynomial E))) := by
  let I : Ideal (Polynomial E) := Ideal.span ({P} : Set (Polynomial E))
  haveI : I.IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible hP
  letI : Field (Polynomial E ⧸ I) := Ideal.Quotient.field I
  let mk : Polynomial E →+* (Polynomial E ⧸ I) := Ideal.Quotient.mk I
  have hPne : P ≠ 0 := hP.ne_zero
  have hPdeg : 0 < P.natDegree := by
    by_contra h0
    have hdeg0 : P.natDegree = 0 := Nat.eq_zero_of_not_pos h0
    have hC : P = Polynomial.C (P.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdeg0
    have hc0 : P.coeff 0 ≠ 0 := by
      intro hc
      rw [hc, map_zero] at hC
      exact hPne hC
    exact hP.not_isUnit (hC ▸ isUnit_iff_exists_inv.mpr ⟨Polynomial.C (P.coeff 0)⁻¹, by
      rw [← map_mul, mul_inv_cancel₀ hc0, map_one]⟩)
  have hPd_ne : P.derivative ≠ 0 := by
    intro h0
    have hcoeff := congrArg (fun r => r.coeff (P.natDegree - 1)) h0
    rw [Polynomial.coeff_derivative, Polynomial.coeff_zero] at hcoeff
    have hsub : P.natDegree - 1 + 1 = P.natDegree := Nat.sub_add_cancel hPdeg
    rw [← Nat.cast_add_one, hsub] at hcoeff
    have hlead : P.coeff P.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hPne
    have hnat : ((P.natDegree : ℕ) : E) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hPdeg)
    exact mul_ne_zero hlead hnat hcoeff
  have hmk_Pd_ne : mk P.derivative ≠ 0 := by
    intro h0
    have hmem : P.derivative ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp h0
    rw [Ideal.mem_span_singleton] at hmem
    have hle : P.natDegree ≤ P.derivative.natDegree := Polynomial.natDegree_le_of_dvd hmem hPd_ne
    have hlt : P.derivative.natDegree < P.natDegree :=
      Polynomial.natDegree_derivative_lt (Nat.ne_of_gt hPdeg)
    omega
  let u : Polynomial E ⧸ I := -(mk (polyCoeffDeriv D P)) * (mk P.derivative)⁻¹
  let δ : Polynomial E → Polynomial E ⧸ I := fun Q =>
    mk (polyCoeffDeriv D Q) + mk Q.derivative * u
  have hδ_add : ∀ Q₁ Q₂, δ (Q₁ + Q₂) = δ Q₁ + δ Q₂ := fun Q₁ Q₂ => by
    simp only [δ, polyCoeffDeriv_add, map_add]
    ring
  have hδ_mul : ∀ Q₁ Q₂, δ (Q₁ * Q₂) = δ Q₁ * mk Q₂ + mk Q₁ * δ Q₂ := fun Q₁ Q₂ => by
    simp only [δ, polyCoeffDeriv_mul, Polynomial.derivative_mul, map_add, map_mul]
    ring
  have hδ_P : δ P = 0 := by
    simp only [δ, u]
    have hmul : mk P.derivative * (-mk (polyCoeffDeriv D P) * (mk P.derivative)⁻¹) =
        -mk (polyCoeffDeriv D P) * (mk P.derivative * (mk P.derivative)⁻¹) := by ring
    rw [hmul, mul_inv_cancel₀ hmk_Pd_ne, mul_one, add_neg_cancel]
  have hδ_I : ∀ Q ∈ I, δ Q = 0 := by
    intro Q hQ
    rw [Ideal.mem_span_singleton] at hQ
    obtain ⟨R, rfl⟩ := hQ
    rw [hδ_mul, hδ_P, zero_mul, zero_add]
    have hmkP : mk P = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
    rw [hmkP, zero_mul]
  refine {
    toFun := Quotient.lift δ (by
      intro Q₁ Q₂ hrel
      have hsub : Q₁ - Q₂ ∈ I := Ideal.Quotient.eq.mp (Quotient.sound hrel)
      have h0 : δ (Q₁ - Q₂) = 0 := hδ_I _ hsub
      have hadd := hδ_add (Q₁ - Q₂) Q₂
      rw [sub_add_cancel, h0, zero_add] at hadd
      exact hadd)
    map_add' := fun a b => by
      induction a using Quotient.inductionOn with
      | h Q₁ =>
        induction b using Quotient.inductionOn with
        | h Q₂ => exact hδ_add Q₁ Q₂
    map_mul' := fun a b => by
      induction a using Quotient.inductionOn with
      | h Q₁ =>
        induction b using Quotient.inductionOn with
        | h Q₂ => exact hδ_mul Q₁ Q₂
    map_algebraMap' := fun c => by
      have h : algebraMap K (Polynomial E ⧸ I) c = mk (Polynomial.C (algebraMap K E c)) := by
        rw [IsScalarTower.algebraMap_apply K E (Polynomial E ⧸ I),
          IsScalarTower.algebraMap_apply E (Polynomial E) (Polynomial E ⧸ I)]
        rfl
      rw [h]
      change δ (Polynomial.C (algebraMap K E c)) = 0
      simp only [δ, polyCoeffDeriv_C, D.map_algebraMap', Polynomial.derivative_C, map_zero,
        zero_mul, add_zero]
  }

private lemma extendDerivQuot_algebraMap {K E : Type*} [Field K] [Field E] [Algebra K E]
    [CharZero E] (D : SimpleDeriv K E) (P : Polynomial E) (hP : Irreducible P) (a : E) :
    letI : (Ideal.span ({P} : Set (Polynomial E))).IsMaximal :=
      PrincipalIdealRing.isMaximal_of_irreducible hP
    (extendDerivQuot D P hP).toFun (algebraMap E (Polynomial E ⧸ Ideal.span ({P} : Set (Polynomial E))) a) =
      algebraMap E (Polynomial E ⧸ Ideal.span ({P} : Set (Polynomial E))) (D.toFun a) := by
  let I : Ideal (Polynomial E) := Ideal.span ({P} : Set (Polynomial E))
  change Ideal.Quotient.mk I (polyCoeffDeriv D (Polynomial.C a)) +
      Ideal.Quotient.mk I (Polynomial.C a).derivative * _ =
    Ideal.Quotient.mk I (Polynomial.C (D.toFun a))
  rw [polyCoeffDeriv_C, Polynomial.derivative_C, map_zero, zero_mul, add_zero]

/-- Chain rule for a `K`-derivation `D` applied to `aeval v g` for `g : MvPolynomial (Fin 3) K`. -/
private lemma deriv_aeval_fin3 {K L : Type*} [Field K] [CommRing L] [Algebra K L]
    (D : SimpleDeriv K L) (v : Fin 3 → L) (g : MvPolynomial (Fin 3) K) :
    D.toFun (aeval v g) =
      aeval v (pderiv 0 g) * D.toFun (v 0) +
      aeval v (pderiv 1 g) * D.toFun (v 1) +
      aeval v (pderiv 2 g) * D.toFun (v 2) := by
  induction g using MvPolynomial.induction_on with
  | C a =>
    simp [D.map_algebraMap']
  | add p q hp hq =>
    simp only [map_add, D.map_add', hp, hq]
    ring
  | mul_X p k hp =>
    rw [map_mul, D.map_mul', hp, aeval_X]
    simp only [Derivation.leibniz, map_add, map_mul, aeval_X, smul_eq_mul]
    fin_cases k <;> simp <;> ring

end Derivations

/-! ### Section 4: Nullstellensatz Elimination & Necessary Condition (`⇒`) -/

section Necessary

/-- The embedding `Φ : K[x, y, w] →ₐ[K] K(w)[x, y]` sending `X 0 ↦ X 0`, `X 1 ↦ X 1`,
`X 2 ↦ C (algebraMap K[w] K(w) w)`. -/
private noncomputable def embedToFrac (K : Type*) [Field K] :
    MvPolynomial (Fin 3) K →ₐ[K] MvPolynomial (Fin 2) (FractionRing (Polynomial K)) :=
  aeval ![X 0, X 1, C (algebraMap (Polynomial K) (FractionRing (Polynomial K)) Polynomial.X)]

private lemma embedToFrac_aeval_X2 {K : Type*} [Field K] (r : Polynomial K) :
    embedToFrac K (Polynomial.aeval (X 2 : MvPolynomial (Fin 3) K) r) =
      C (algebraMap (Polynomial K) (FractionRing (Polynomial K)) r) := by
  induction r using Polynomial.induction_on with
  | C a =>
    simp only [Polynomial.aeval_C, embedToFrac, MvPolynomial.algebraMap_eq, aeval_C]
    rw [IsScalarTower.algebraMap_apply K (FractionRing (Polynomial K))
        (MvPolynomial (Fin 2) (FractionRing (Polynomial K))),
      MvPolynomial.algebraMap_eq,
      IsScalarTower.algebraMap_apply K (Polynomial K) (FractionRing (Polynomial K))]
    rfl
  | add p q hp hq =>
    simp [map_add, hp, hq]
  | monomial n a h =>
    rw [pow_succ, ← mul_assoc, map_mul, map_mul, h, map_mul, map_mul]
    simp [embedToFrac]

private lemma embedToFrac_injective (K : Type*) [Field K] :
    Function.Injective (embedToFrac K) := by
  rw [injective_iff_map_eq_zero]
  intro g hg
  let toPoly : MvPolynomial (Fin 3) K →ₐ[K] MvPolynomial (Fin 2) (Polynomial K) :=
    aeval ![X 0, X 1, C Polynomial.X]
  have hcomp : embedToFrac K =
      (MvPolynomial.mapAlgHom (IsScalarTower.toAlgHom K (Polynomial K)
        (FractionRing (Polynomial K)))).comp toPoly := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i <;> simp [embedToFrac, toPoly]
  rw [hcomp, AlgHom.comp_apply] at hg
  have hmap_inj : Function.Injective
      (MvPolynomial.map (algebraMap (Polynomial K) (FractionRing (Polynomial K))) :
        MvPolynomial (Fin 2) (Polynomial K) → MvPolynomial (Fin 2) (FractionRing (Polynomial K))) :=
    MvPolynomial.map_injective _ (IsFractionRing.injective (Polynomial K) (FractionRing (Polynomial K)))
  have htoPoly0 : toPoly g = 0 := hmap_inj (by simpa using hg)
  let back : MvPolynomial (Fin 2) (Polynomial K) →+* MvPolynomial (Fin 3) K :=
    eval₂Hom (Polynomial.eval₂RingHom C (X 2)) ![X 0, X 1]
  have hleft : ∀ p : MvPolynomial (Fin 3) K, back (toPoly p) = p := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C a => simp [back, toPoly]
    | add p q hp hq => simp [map_add, hp, hq]
    | mul_X p i hp =>
      fin_cases i <;> simp [back, toPoly, map_mul, hp]
  rw [← hleft g, htoPoly0, map_zero]

/-- Clear denominators of a single polynomial `A : MvPolynomial (Fin 2) (FractionRing K[w])`. -/
private lemma clear_denom {K : Type*} [Field K]
    (A : MvPolynomial (Fin 2) (FractionRing (Polynomial K))) :
    ∃ (q : Polynomial K) (B : MvPolynomial (Fin 3) K),
      q ≠ 0 ∧ C (algebraMap (Polynomial K) (FractionRing (Polynomial K)) q) * A = embedToFrac K B := by
  induction A using MvPolynomial.induction_on' with
  | monomial m c =>
    induction c using Localization.induction_on with
    | H x =>
      rcases x with ⟨p, q⟩
      let m3 : Fin 3 →₀ ℕ := Finsupp.single 0 (m 0) + Finsupp.single 1 (m 1)
      refine ⟨q.1, monomial m3 1 * Polynomial.aeval (X 2 : MvPolynomial (Fin 3) K) p,
        nonZeroDivisors.ne_zero q.2, ?_⟩
      have hmon : embedToFrac K (monomial m3 (1 : K)) =
          monomial m (1 : FractionRing (Polynomial K)) := by
        unfold embedToFrac
        rw [aeval_monomial, map_one, one_mul]
        rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _)]
        rw [Fin.prod_univ_three]
        have hm0 : m3 0 = m 0 := by simp [m3]
        have hm1 : m3 1 = m 1 := by simp [m3]
        have hm2 : m3 2 = 0 := by simp [m3]
        simp only [hm0, hm1, hm2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          pow_zero, mul_one]
        rw [X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul, one_mul]
        refine congrArg (fun e => monomial e (1 : FractionRing (Polynomial K))) ?_
        ext i
        fin_cases i <;> simp
      rw [map_mul, hmon, embedToFrac_aeval_X2, C_mul_monomial, mul_comm (monomial m 1),
        C_mul_monomial, mul_one]
      refine congrArg (fun a => monomial m a) ?_
      rw [← Localization.mk_one_eq_algebraMap, ← Localization.mk_one_eq_algebraMap,
        Localization.mk_mul, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
      exact ⟨1, by simp [mul_comm]⟩
  | add A₁ A₂ h₁ h₂ =>
    obtain ⟨q₁, B₁, hq₁, hB₁⟩ := h₁
    obtain ⟨q₂, B₂, hq₂, hB₂⟩ := h₂
    refine ⟨q₁ * q₂,
      Polynomial.aeval (X 2 : MvPolynomial (Fin 3) K) q₂ * B₁ +
      Polynomial.aeval (X 2 : MvPolynomial (Fin 3) K) q₁ * B₂,
      mul_ne_zero hq₁ hq₂, ?_⟩
    simp only [map_add, map_mul, embedToFrac_aeval_X2, ← hB₁, ← hB₂]
    ring

/-- Key Nullstellensatz + Derivation Lemma: in `K[x, y, w]` over a field `K` of characteristic 0,
there exists `0 ≠ Q(w) ∈ K[w]` and `N : ℕ` such that
`Q(w) * (∂_w f)^N ∈ (f, ∂_x f, ∂_y f)`. -/
private lemma nullstellensatz_deriv_elim {K : Type*} [Field K] [CharZero K]
    (f : MvPolynomial (Fin 3) K) :
    ∃ (Q : Polynomial K) (N : ℕ) (B₀ B₁ B₂ : MvPolynomial (Fin 3) K),
      Q ≠ 0 ∧
      Polynomial.aeval (X 2 : MvPolynomial (Fin 3) K) Q * (pderiv 2 f) ^ N =
        B₀ * f + B₁ * pderiv 0 f + B₂ * pderiv 1 f := by
  let E₀ := FractionRing (Polynomial K)
  let Φ := embedToFrac K
  let J : Ideal (MvPolynomial (Fin 2) E₀) :=
    Ideal.span {Φ f, Φ (pderiv 0 f), Φ (pderiv 1 f)}
  have hrad : Φ (pderiv 2 f) ∈ J.radical := by
    rw [Ideal.radical_eq_jacobson]
    simp only [Ideal.jacobson, Ideal.mem_sInf]
    intro M ⟨hJM, hMmax⟩
    have : M.IsMaximal := hMmax
    let L := MvPolynomial (Fin 2) E₀ ⧸ M
    let mkM : MvPolynomial (Fin 2) E₀ →+* L := Ideal.Quotient.mk M
    have hint : (mkM.comp MvPolynomial.C).IsIntegral :=
      MvPolynomial.quotient_mk_comp_C_isIntegral_of_isJacobsonRing M
    let xbar : L := mkM (X 0)
    let ybar : L := mkM (X 1)
    have hx_int : IsIntegral E₀ xbar := hint xbar
    have hy_int : IsIntegral E₀ ybar := hint ybar
    let P₁ : Polynomial E₀ := minpoly E₀ xbar
    have hP₁_irr : Irreducible P₁ := minpoly.irreducible hx_int
    let I₁ : Ideal (Polynomial E₀) := Ideal.span {P₁}
    have : I₁.IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible hP₁_irr
    let E₁ := Polynomial E₀ ⧸ I₁
    let : Field E₁ := Ideal.Quotient.field I₁
    let ι₁ : E₁ →ₐ[E₀] L :=
      Ideal.Quotient.liftₐ I₁ (Polynomial.aeval xbar) fun r hr => by
        rw [Ideal.mem_span_singleton] at hr
        obtain ⟨q, rfl⟩ := hr
        simp [P₁, minpoly.aeval]
    let : Algebra E₁ L := ι₁.toRingHom.toAlgebra
    have : CharZero E₀ := ⟨fun m n h => by
      have hinj := (IsFractionRing.injective (Polynomial K) E₀).comp Polynomial.C_injective
      exact Nat.cast_injective (hinj (by simpa [map_natCast] using h))⟩
    have : CharZero E₁ := ⟨fun m n h => by
      have h' : (algebraMap E₀ E₁) (m : E₀) = (algebraMap E₀ E₁) (n : E₀) := by
        rw [map_natCast, map_natCast]
        exact h
      exact Nat.cast_injective (R := E₀) ((algebraMap E₀ E₁).injective h')⟩
    have hy_int1 : IsIntegral E₁ ybar := by
      obtain ⟨p, hp_monic, hp_eval⟩ := hy_int
      refine ⟨p.map (algebraMap E₀ E₁), hp_monic.map _, ?_⟩
      rw [Polynomial.eval₂_map]
      have hcomp : (algebraMap E₁ L).comp (algebraMap E₀ E₁) = algebraMap E₀ L := by
        ext x
        exact ι₁.commutes x
      rw [hcomp]
      exact hp_eval
    let P₂ : Polynomial E₁ := minpoly E₁ ybar
    have hP₂_irr : Irreducible P₂ := minpoly.irreducible hy_int1
    let I₂ : Ideal (Polynomial E₁) := Ideal.span {P₂}
    have : I₂.IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible hP₂_irr
    let E₂ := Polynomial E₁ ⧸ I₂
    let : Field E₂ := Ideal.Quotient.field I₂
    let ι₂ : E₂ →ₐ[E₁] L :=
      Ideal.Quotient.liftₐ I₂ (Polynomial.aeval ybar) fun r hr => by
        rw [Ideal.mem_span_singleton] at hr
        obtain ⟨q, rfl⟩ := hr
        simp [P₂, minpoly.aeval]
    let D₀ : SimpleDeriv K E₀ := fracPolyDeriv K
    let D₁ : SimpleDeriv K E₁ := extendDerivQuot D₀ P₁ hP₁_irr
    let D₂ : SimpleDeriv K E₂ := extendDerivQuot D₁ P₂ hP₂_irr
    let x₂ : E₂ := algebraMap E₁ E₂ (Ideal.Quotient.mk I₁ Polynomial.X)
    let y₂ : E₂ := Ideal.Quotient.mk I₂ Polynomial.X
    let w₀ : E₀ := algebraMap (Polynomial K) E₀ Polynomial.X
    let w₂ : E₂ := algebraMap E₁ E₂ (algebraMap E₀ E₁ w₀)
    have hDw₂ : D₂.toFun w₂ = 1 := by
      change (extendDerivQuot D₁ P₂ hP₂_irr).toFun
        (algebraMap E₁ E₂ (algebraMap E₀ E₁ w₀)) = 1
      rw [extendDerivQuot_algebraMap]
      change algebraMap E₁ E₂ ((extendDerivQuot D₀ P₁ hP₁_irr).toFun (algebraMap E₀ E₁ w₀)) = 1
      rw [extendDerivQuot_algebraMap, fracPolyDeriv_X, map_one, map_one]
    have hι₂_eval : ∀ g : MvPolynomial (Fin 3) K,
        ι₂ (aeval ![x₂, y₂, w₂] g) = mkM (Φ g) := by
      intro g
      induction g using MvPolynomial.induction_on with
      | C a =>
        simp only [aeval_C, Φ, embedToFrac]
        have h1 : algebraMap K E₂ a = algebraMap E₁ E₂ (algebraMap E₀ E₁ (algebraMap K E₀ a)) := by
          rw [IsScalarTower.algebraMap_apply K E₁ E₂, IsScalarTower.algebraMap_apply K E₀ E₁]
        rw [h1, ι₂.commutes]
        change ι₁ (algebraMap E₀ E₁ (algebraMap K E₀ a)) = mkM (C (algebraMap K E₀ a))
        rw [ι₁.commutes]
        rfl
      | add p q hp hq => simp [map_add, hp, hq]
      | mul_X p i hp =>
        rw [map_mul, map_mul, map_mul, map_mul, hp]
        congr 1
        simp only [aeval_X, Φ, embedToFrac]
        fin_cases i
        · change ι₂ x₂ = xbar
          rw [show ι₂ x₂ = ι₁ (Ideal.Quotient.mk I₁ Polynomial.X) from ι₂.commutes _]
          change Polynomial.aeval xbar Polynomial.X = xbar
          exact Polynomial.aeval_X xbar
        · change ι₂ y₂ = ybar
          change Polynomial.aeval ybar Polynomial.X = ybar
          exact Polynomial.aeval_X ybar
        · change ι₂ w₂ = mkM (C w₀)
          rw [show ι₂ w₂ = ι₁ (algebraMap E₀ E₁ w₀) from ι₂.commutes _, ι₁.commutes]
          rfl
    have hev_zero : ∀ g : MvPolynomial (Fin 3) K, Φ g ∈ J → aeval ![x₂, y₂, w₂] g = 0 := by
      intro g hg
      apply ι₂.toRingHom.injective
      change ι₂ (aeval ![x₂, y₂, w₂] g) = ι₂ 0
      rw [hι₂_eval g, map_zero]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (hJM hg)
    have hf0 : aeval ![x₂, y₂, w₂] f = 0 :=
      hev_zero f (Ideal.subset_span (by simp))
    have hfx0 : aeval ![x₂, y₂, w₂] (pderiv 0 f) = 0 :=
      hev_zero (pderiv 0 f) (Ideal.subset_span (by simp))
    have hfy0 : aeval ![x₂, y₂, w₂] (pderiv 1 f) = 0 :=
      hev_zero (pderiv 1 f) (Ideal.subset_span (by simp))
    have hchain := deriv_aeval_fin3 D₂ ![x₂, y₂, w₂] f
    have hw2_eq : (![x₂, y₂, w₂] : Fin 3 → E₂) 2 = w₂ := rfl
    rw [hf0, D₂.map_zero, hfx0, hfy0, zero_mul, zero_mul, add_zero, zero_add,
      hw2_eq, hDw₂, mul_one] at hchain
    have hmk0 : mkM (Φ (pderiv 2 f)) = 0 := by
      rw [← hι₂_eval (pderiv 2 f), ← hchain, map_zero]
    exact Ideal.Quotient.eq_zero_iff_mem.mp hmk0
  obtain ⟨N, hN⟩ := hrad
  rw [Ideal.mem_span_insert] at hN
  obtain ⟨A₀, r₁, hr₁, hEq0⟩ := hN
  rw [Ideal.mem_span_insert] at hr₁
  obtain ⟨A₁, r₂, hr₂, hEq1⟩ := hr₁
  rw [Ideal.mem_span_singleton] at hr₂
  obtain ⟨A₂, hEq2⟩ := hr₂
  have hcomb : Φ (pderiv 2 f) ^ N = A₀ * Φ f + A₁ * Φ (pderiv 0 f) + A₂ * Φ (pderiv 1 f) := by
    rw [hEq0, hEq1, hEq2]
    ring
  obtain ⟨q₀, B₀, hq₀, hB₀⟩ := clear_denom A₀
  obtain ⟨q₁, B₁, hq₁, hB₁⟩ := clear_denom A₁
  obtain ⟨q₂, B₂, hq₂, hB₂⟩ := clear_denom A₂
  refine ⟨q₀ * q₁ * q₂, N,
    Polynomial.aeval (X 2) (q₁ * q₂) * B₀,
    Polynomial.aeval (X 2) (q₀ * q₂) * B₁,
    Polynomial.aeval (X 2) (q₀ * q₁) * B₂,
    mul_ne_zero (mul_ne_zero hq₀ hq₁) hq₂, ?_⟩
  apply embedToFrac_injective K
  change Φ _ = Φ _
  simp only [map_add, map_mul, map_pow, Φ, embedToFrac_aeval_X2, hcomb, ← hB₀, ← hB₁, ← hB₂]
  ring

private lemma deg_ge_two {K : Type*} [Field K] [CharZero K]
    (d : ℕ) (hd : 1 ≤ d) (F : MvPolynomial (Fin 4) K)
    (hF : F.IsHomogeneous d) (hsmooth : IsSmoothSurface F)
    (hsing : ∀ a : K, IsSingularPlaneSection (planeSection F a)) :
    2 ≤ d := by
  by_contra hlt
  have hd1 : d = 1 := by omega
  subst hd1
  have hp_const : ∀ i : Fin 4, ∃ c : K, pderiv i F = C c := fun i => by
    have h0 : (pderiv i F).IsHomogeneous 0 := isHomogeneous_pderiv hF i
    exact ⟨coeff 0 (pderiv i F), by
      ext m
      by_cases hm : m = 0
      · subst hm; simp
      · rw [coeff_C, if_neg (Ne.symm hm)]
        by_contra hne
        have hsum0 := h0 hne
        rw [weight_one_eq_fintype_sum] at hsum0
        have hall : ∀ j : Fin 4, m j = 0 := fun j =>
          Nat.eq_zero_of_le_zero (le_trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _)
            (Finset.mem_univ j)) (le_of_eq hsum0))
        exact hm (Finsupp.ext hall)⟩
  obtain ⟨c₀, hc₀⟩ := hp_const 0
  obtain ⟨c₁, hc₁⟩ := hp_const 1
  obtain ⟨c₂, hc₂⟩ := hp_const 2
  obtain ⟨c₃, hc₃⟩ := hp_const 3
  have hall_a : ∀ a : K, c₀ = 0 ∧ c₁ = 0 ∧ c₂ + a * c₃ = 0 := fun a => by
    obtain ⟨q, _, _, hpd⟩ := hsing a
    have ⟨h0, h1, h2⟩ := eval_pderiv_planeSection F a q
    have e0 := h0.symm.trans (hpd 0)
    have e1 := h1.symm.trans (hpd 1)
    have e2 := h2.symm.trans (hpd 2)
    rw [hc₀, eval_C] at e0
    rw [hc₁, eval_C] at e1
    rw [hc₂, hc₃, eval_C, eval_C] at e2
    exact ⟨e0, e1, e2⟩
  have ⟨h0, h1, h20⟩ := hall_a 0
  have ⟨_, _, h21⟩ := hall_a 1
  simp only [zero_mul, add_zero] at h20
  simp only [one_mul, h20, zero_add] at h21
  have hF0 : F = 0 := by
    ext m
    by_cases hm : coeff m F = 0
    · simpa using hm
    · have hdeg := hF hm
      rw [weight_one_eq_fintype_sum, Fin.sum_univ_four] at hdeg
      have hex : ∃ i : Fin 4, 1 ≤ m i := by
        by_contra hnone
        push Not at hnone
        have : m 0 = 0 ∧ m 1 = 0 ∧ m 2 = 0 ∧ m 3 = 0 :=
          ⟨Nat.lt_one_iff.mp (hnone 0), Nat.lt_one_iff.mp (hnone 1),
           Nat.lt_one_iff.mp (hnone 2), Nat.lt_one_iff.mp (hnone 3)⟩
        omega
      obtain ⟨i, hi⟩ := hex
      have hpd_zero : pderiv i F = 0 := by
        fin_cases i
        · exact hc₀.trans (by rw [h0, map_zero])
        · exact hc₁.trans (by rw [h1, map_zero])
        · exact hc₂.trans (by rw [h20, map_zero])
        · exact hc₃.trans (by rw [h21, map_zero])
      have hcm := congrArg (fun r => coeff (m - Finsupp.single i 1) r) hpd_zero
      rw [coeff_pderiv, coeff_zero] at hcm
      have hadd : m - Finsupp.single i 1 + Finsupp.single i 1 = m := by
        ext j
        by_cases hji : j = i
        · subst hji; simp; omega
        · simp [Finsupp.single_eq_of_ne hji]
      rw [hadd] at hcm
      have hcast : (((m - Finsupp.single i 1 : Fin 4 →₀ ℕ) i + 1 : ℕ) : K) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
      exact absurd ((mul_eq_zero.mp hcm).resolve_right (by simpa using hcast)) hm
  obtain ⟨i, hi⟩ := hsmooth ![1, 0, 0, 0] (fun h => one_ne_zero (congrFun h 0)) (by simp [hF0])
  rw [hF0, map_zero, map_zero] at hi
  exact hi rfl

private theorem necessary_part {K : Type*} [Field K] [CharZero K]
    (d : ℕ) (hd : 1 ≤ d) (F : MvPolynomial (Fin 4) K)
    (hF : F.IsHomogeneous d) (hsmooth : IsSmoothSurface F)
    (hsing : ∀ a : K, IsSingularPlaneSection (planeSection F a)) :
    2 ≤ d ∧ ∀ x y : K, eval ![x, y, 0, 0] F = 0 := by
  classical
  have : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  have hd2 : 2 ≤ d := deg_ge_two d hd F hF hsmooth hsing
  refine ⟨hd2, ?_⟩
  by_contra hnot
  push Not at hnot
  obtain ⟨x₀, y₀, hFne⟩ := hnot
  -- Step 1: Finitely many `a ∈ K` admit a singular point of `planeSection F a` with `z = 0`.
  let B : Polynomial K := aeval ![Polynomial.X, 1, 0, 0] F
  let S_bad : Set K :=
    {a : K | ∃ x y : K, (x ≠ 0 ∨ y ≠ 0) ∧
      eval ![x, y, 0, 0] F = 0 ∧
      eval ![x, y, 0, 0] (pderiv 0 F) = 0 ∧
      eval ![x, y, 0, 0] (pderiv 1 F) = 0 ∧
      eval ![x, y, 0, 0] (pderiv 2 F) + a * eval ![x, y, 0, 0] (pderiv 3 F) = 0}
  have hB_eval : ∀ t : K, B.eval t = eval ![t, 1, 0, 0] F := by
    intro t
    unfold B
    rw [F.as_sum, map_sum, map_sum, Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [aeval_monomial, eval_monomial, Polynomial.algebraMap_eq, Polynomial.eval_mul,
      Polynomial.eval_C]
    congr 1
    rw [Finsupp.prod_of_support_subset m (Finset.subset_univ _) _ (fun _ _ => pow_zero _)]
    rw [Finsupp.prod_of_support_subset m (Finset.subset_univ _) _ (fun _ _ => pow_zero _)]
    rw [Fin.prod_univ_four, Fin.prod_univ_four]
    simp [Polynomial.eval_mul, Polynomial.eval_pow]
  have hSbad_fin : S_bad.Finite := by
    let phi : K → K := fun t => -(eval ![t, 1, 0, 0] (pderiv 2 F)) / eval ![t, 1, 0, 0] (pderiv 3 F)
    let aInf : K := -(eval ![1, 0, 0, 0] (pderiv 2 F)) / eval ![1, 0, 0, 0] (pderiv 3 F)
    have hBne : B ≠ 0 ∨ eval ![1, 0, 0, 0] F ≠ 0 := by
      by_cases hy0 : y₀ = 0
      · right
        have hx0 : x₀ ≠ 0 := by
          intro hx0
          have h0 : ![x₀, y₀, 0, 0] = (fun _ : Fin 4 => (0 : K) * 0) := by
            ext i; fin_cases i <;> simp [hx0, hy0]
          rw [h0, eval_smul_of_isHomogeneous hF, zero_pow (by omega), zero_mul] at hFne
          exact hFne rfl
        have hsc : ![x₀, y₀, 0, 0] = fun i => x₀ * (![1, 0, 0, 0] : Fin 4 → K) i := by
          ext i; fin_cases i <;> simp [hy0]
        rw [hsc, eval_smul_of_isHomogeneous hF] at hFne
        exact right_ne_zero_of_mul hFne
      · left
        intro hB0
        have hsc : ![x₀, y₀, 0, 0] = fun i => y₀ * (![x₀ / y₀, 1, 0, 0] : Fin 4 → K) i := by
          ext i; fin_cases i <;> simp [mul_div_cancel₀ _ hy0]
        rw [hsc, eval_smul_of_isHomogeneous hF, ← hB_eval (x₀ / y₀), hB0, Polynomial.eval_zero,
          mul_zero] at hFne
        exact hFne rfl
    have hsub : S_bad ⊆ insert aInf (phi '' (B.roots.toFinset : Set K)) := by
      intro a ⟨x, y, hxy, hF0, hp0, hp1, hp23⟩
      have hne4 : (![x, y, 0, 0] : Fin 4 → K) ≠ 0 := by
        intro h0
        rcases hxy with hx | hy
        · exact hx (congrFun h0 0)
        · exact hy (congrFun h0 1)
      have hp3 : eval ![x, y, 0, 0] (pderiv 3 F) ≠ 0 := by
        intro h3
        rw [h3, mul_zero, add_zero] at hp23
        obtain ⟨i, hi⟩ := hsmooth ![x, y, 0, 0] hne4 hF0
        fin_cases i
        · exact hi hp0
        · exact hi hp1
        · exact hi hp23
        · exact hi h3
      have ha_eq : a = -(eval ![x, y, 0, 0] (pderiv 2 F)) / eval ![x, y, 0, 0] (pderiv 3 F) := by
        field_simp [hp3]
        linear_combination hp23
      by_cases hy : y = 0
      · left
        have hx : x ≠ 0 := hxy.resolve_right (not_not.mpr hy)
        have hsc : ![x, y, 0, 0] = fun i => x * (![1, 0, 0, 0] : Fin 4 → K) i := by
          ext i; fin_cases i <;> simp [hy]
        have hpd2 : (pderiv 2 F).IsHomogeneous (d - 1) := by
          have : d = (d - 1) + 1 := by omega
          exact isHomogeneous_pderiv (this ▸ hF) 2
        have hpd3 : (pderiv 3 F).IsHomogeneous (d - 1) := by
          have : d = (d - 1) + 1 := by omega
          exact isHomogeneous_pderiv (this ▸ hF) 3
        rw [ha_eq, hsc, eval_smul_of_isHomogeneous hpd2, eval_smul_of_isHomogeneous hpd3]
        have hpow : x ^ (d - 1) ≠ 0 := pow_ne_zero _ hx
        simp only [aInf]
        rw [← mul_neg, mul_div_mul_left _ _ hpow]
      · right
        have hsc : ![x, y, 0, 0] = fun i => y * (![x / y, 1, 0, 0] : Fin 4 → K) i := by
          ext i; fin_cases i <;> simp [mul_div_cancel₀ _ hy]
        have hB0 : B.eval (x / y) = 0 := by
          rw [hB_eval]
          rw [hsc, eval_smul_of_isHomogeneous hF] at hF0
          exact (mul_eq_zero.mp hF0).resolve_left (pow_ne_zero _ hy)
        have hB_nonzero : B ≠ 0 := by
          rcases hBne with h | h10
          · exact h
          · intro hBzero
            have hcoeff0 : B.coeff d = eval ![1, 0, 0, 0] F := by
              unfold B
              rw [F.as_sum, map_sum, map_sum, Polynomial.finsetSum_coeff]
              refine Finset.sum_congr rfl fun m hm => ?_
              rw [aeval_monomial, eval_monomial, Polynomial.algebraMap_eq, Polynomial.coeff_C_mul]
              have hdeg : m 0 + m 1 + m 2 + m 3 = d := by
                have := hF (mem_support_iff.mp hm)
                rw [weight_one_eq_fintype_sum, Fin.sum_univ_four] at this
                exact this
              rw [Finsupp.prod_of_support_subset m (Finset.subset_univ _) _ (fun _ _ => pow_zero _)]
              rw [Finsupp.prod_of_support_subset m (Finset.subset_univ _) _ (fun _ _ => pow_zero _)]
              rw [Fin.prod_univ_four, Fin.prod_univ_four]
              simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
                Matrix.cons_val_three, one_pow, mul_one, one_mul]
              by_cases hm2 : m 2 = 0
              · by_cases hm3 : m 3 = 0
                · simp only [hm2, hm3, pow_zero, mul_one, Polynomial.coeff_X_pow]
                  by_cases hm1 : m 1 = 0
                  · have hm0 : m 0 = d := by omega
                    simp [hm1, hm0]
                  · have hm0 : d ≠ m 0 := by omega
                    simp [hm0, zero_pow hm1]
                · simp [zero_pow hm3]
              · simp [zero_pow hm2]
            rw [hBzero, Polynomial.coeff_zero] at hcoeff0
            exact h10 hcoeff0.symm
        refine ⟨x / y, ?_, ?_⟩
        · simp [Polynomial.mem_roots hB_nonzero, hB0]
        · have hpd2 : (pderiv 2 F).IsHomogeneous (d - 1) := by
            have : d = (d - 1) + 1 := by omega
            exact isHomogeneous_pderiv (this ▸ hF) 2
          have hpd3 : (pderiv 3 F).IsHomogeneous (d - 1) := by
            have : d = (d - 1) + 1 := by omega
            exact isHomogeneous_pderiv (this ▸ hF) 3
          rw [ha_eq, hsc, eval_smul_of_isHomogeneous hpd2, eval_smul_of_isHomogeneous hpd3]
          have hpow : y ^ (d - 1) ≠ 0 := pow_ne_zero _ hy
          simp only [phi]
          rw [← mul_neg, mul_div_mul_left _ _ hpow]
    exact (B.roots.toFinset.finite_toSet.image phi).insert aInf |>.subset hsub
  -- Step 2: Apply Nullstellensatz elimination to `f(x, y, w) = F(x, y, 1, w)`.
  let f : MvPolynomial (Fin 3) K := aeval ![X 0, X 1, 1, X 2] F
  have hf_eval : ∀ x y a : K,
      eval ![x, y, a] f = eval ![x, y, 1, a] F ∧
      eval ![x, y, a] (pderiv 0 f) = eval ![x, y, 1, a] (pderiv 0 F) ∧
      eval ![x, y, a] (pderiv 1 f) = eval ![x, y, 1, a] (pderiv 1 F) ∧
      eval ![x, y, a] (pderiv 2 f) = eval ![x, y, 1, a] (pderiv 3 F) := by
    intro x y a
    have hev : ∀ G : MvPolynomial (Fin 4) K,
        eval ![x, y, a] (aeval ![X 0, X 1, (1 : MvPolynomial (Fin 3) K), X 2] G) =
        eval ![x, y, 1, a] G := by
      intro G
      rw [eval_aeval_eq]
      refine congrArg (fun v => eval v G) ?_
      ext i
      fin_cases i <;> simp
    have hch : ∀ j : Fin 3,
        eval ![x, y, a] (pderiv j f) =
        ∑ i : Fin 4, eval ![x, y, 1, a] (pderiv i F) *
          eval ![x, y, a] (pderiv j ((![X 0, X 1, 1, X 2] : Fin 4 → MvPolynomial (Fin 3) K) i)) := by
      intro j
      unfold f
      rw [pderiv_aeval_chain, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul, hev]
    refine ⟨hev F, ?_, ?_, ?_⟩
    · rw [hch 0, Fin.sum_univ_four]; simp
    · rw [hch 1, Fin.sum_univ_four]; simp
    · rw [hch 2, Fin.sum_univ_four]; simp
  obtain ⟨Q, N, B₀, B₁, B₂, hQne, hQeq⟩ := nullstellensatz_deriv_elim f
  -- Step 3: Every `a ∉ S_bad` is a root of `Q`, contradicting `Infinite K`.
  have hsub_all : (Set.univ : Set K) ⊆ S_bad ∪ (Q.roots.toFinset : Set K) := by
    intro a _
    by_cases ha : a ∈ S_bad
    · exact Or.inl ha
    · right
      obtain ⟨q, hqne, hq0, hqpd⟩ := hsing a
      have ⟨hp0, hp1, hp2⟩ := eval_pderiv_planeSection F a q
      have hz : q 2 ≠ 0 := by
        intro hz0
        apply ha
        refine ⟨q 0, q 1, ?_, ?_, ?_, ?_, ?_⟩
        · by_contra hxy
          push Not at hxy
          exact hqne (funext fun i => by fin_cases i <;> simp [hxy.1, hxy.2, hz0])
        · have := eval_planeSection F a q
          rw [hq0, hz0, mul_zero] at this
          exact this.symm
        · rw [hz0, mul_zero] at hp0
          exact hp0.symm.trans (hqpd 0)
        · rw [hz0, mul_zero] at hp1
          exact hp1.symm.trans (hqpd 1)
        · rw [hz0, mul_zero] at hp2
          exact hp2.symm.trans (hqpd 2)
      let x' : K := q 0 / q 2
      let y' : K := q 1 / q 2
      have hsc : ![q 0, q 1, q 2, a * q 2] = fun i => q 2 * (![x', y', 1, a] : Fin 4 → K) i := by
        ext i; fin_cases i <;> simp [x', y', mul_div_cancel₀ _ hz, mul_comm]
      have hF0' : eval ![x', y', 1, a] F = 0 := by
        have := eval_planeSection F a q
        rw [hq0, hsc, eval_smul_of_isHomogeneous hF] at this
        exact (mul_eq_zero.mp this.symm).resolve_left (pow_ne_zero _ hz)
      have hpd_hom : ∀ i : Fin 4, (pderiv i F).IsHomogeneous (d - 1) := fun i => by
        have : d = (d - 1) + 1 := by omega
        exact isHomogeneous_pderiv (this ▸ hF) i
      have hp0' : eval ![x', y', 1, a] (pderiv 0 F) = 0 := by
        have h := hp0.symm.trans (hqpd 0)
        rw [hsc, eval_smul_of_isHomogeneous (hpd_hom 0)] at h
        exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ hz)
      have hp1' : eval ![x', y', 1, a] (pderiv 1 F) = 0 := by
        have h := hp1.symm.trans (hqpd 1)
        rw [hsc, eval_smul_of_isHomogeneous (hpd_hom 1)] at h
        exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ hz)
      have hp23' : eval ![x', y', 1, a] (pderiv 2 F) + a * eval ![x', y', 1, a] (pderiv 3 F) = 0 := by
        have h := hp2.symm.trans (hqpd 2)
        rw [hsc, eval_smul_of_isHomogeneous (hpd_hom 2), eval_smul_of_isHomogeneous (hpd_hom 3)] at h
        have hfac : q 2 ^ (d - 1) * (eval ![x', y', 1, a] (pderiv 2 F) +
            a * eval ![x', y', 1, a] (pderiv 3 F)) = 0 := by linear_combination h
        exact (mul_eq_zero.mp hfac).resolve_left (pow_ne_zero _ hz)
      have hp3' : eval ![x', y', 1, a] (pderiv 3 F) ≠ 0 := by
        intro h3
        rw [h3, mul_zero, add_zero] at hp23'
        obtain ⟨i, hi⟩ := hsmooth ![x', y', 1, a] (fun h => one_ne_zero (congrFun h 2)) hF0'
        fin_cases i
        · exact hi hp0'
        · exact hi hp1'
        · exact hi hp23'
        · exact hi h3
      have ⟨hf0, hfx0, hfy0, hfw⟩ := hf_eval x' y' a
      have hevQ := congrArg (eval ![x', y', a]) hQeq
      have hQa : ∀ R : Polynomial K,
          eval ![x', y', a] (Polynomial.aeval (X 2 : MvPolynomial (Fin 3) K) R) = R.eval a := by
        intro R
        induction R using Polynomial.induction_on with
        | C c => simp
        | add p q hp hq => simp [map_add, hp, hq]
        | monomial n c h =>
          rw [pow_succ, ← mul_assoc, map_mul, map_mul, h]
          simp
      simp only [map_mul, map_pow, map_add, hQa Q, hf0, hfx0, hfy0, hfw, hF0', hp0', hp1',
        mul_zero, add_zero] at hevQ
      have hQa0 : Q.eval a = 0 := (mul_eq_zero.mp hevQ).resolve_right (pow_ne_zero _ hp3')
      simp [Polynomial.mem_roots hQne, hQa0]
  have hfin : (Set.univ : Set K).Finite :=
    (hSbad_fin.union Q.roots.toFinset.finite_toSet).subset hsub_all
  exact Set.infinite_univ hfin

end Necessary

end OMA.P_mo_501035

/-- Proof of `OMA.S_mo_501035.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_501035.main := by
  intro K _ _ _ d hd F hF hsmooth
  exact ⟨fun ⟨hsing, _⟩ => OMA.P_mo_501035.necessary_part d hd F hF hsmooth hsing,
         fun ⟨hd2, hL⟩ => OMA.P_mo_501035.sufficient_part d F hF hd2 hL⟩
