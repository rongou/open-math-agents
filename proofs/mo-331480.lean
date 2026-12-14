import OMAStatements.S_mo_331480
import Mathlib

-- Problem: mo-331480
-- Upstream: https://mathoverflow.net/questions/331480
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_331480

open Polynomial Filter Set Topology

private lemma poly_two_sq (d : ℕ) (p : ℝ[X]) (hp : p.natDegree ≤ 2*d)
    (hn : ∀ x : ℝ, 0 ≤ p.eval x) :
    ∃ a b : ℝ[X], a.natDegree ≤ d ∧ b.natDegree ≤ d ∧ p = a^2 + b^2 := by
  induction d generalizing p with
  | zero =>
    have he := eq_C_of_natDegree_eq_zero (show p.natDegree = 0 by omega)
    have h0 : 0 ≤ p.coeff 0 := by simpa [eval_zero, ← coeff_zero_eq_eval_zero] using hn 0
    refine ⟨C (Real.sqrt (p.coeff 0)), 0, by simp, by simp, ?_⟩
    rw [zero_pow (by decide), add_zero, ← map_pow, Real.sq_sqrt h0]
    exact he
  | succ d ih =>
    by_cases hconst : p.natDegree = 0
    · have he := eq_C_of_natDegree_eq_zero hconst
      have h0 : 0 ≤ p.coeff 0 := by simpa [eval_zero, ← coeff_zero_eq_eval_zero] using hn 0
      refine ⟨C (Real.sqrt (p.coeff 0)), 0, by simp, by simp, ?_⟩
      rw [zero_pow (by decide), add_zero, ← map_pow, Real.sq_sqrt h0]
      exact he
    have hp0 : p ≠ 0 := by rintro rfl; simp at hconst
    by_cases hr : ∃ r : ℝ, p.eval r = 0
    · obtain ⟨r, hr⟩ := hr
      obtain ⟨q, hq⟩ := dvd_iff_isRoot.mpr hr
      have hqe : ∀ x : ℝ, 0 ≤ (x-r) * q.eval x := by
        intro x
        simpa [hq, eval_mul, eval_sub] using hn x
      have hqr : q.eval r = 0 := by
        rcases lt_trichotomy (q.eval r) 0 with h | h | h
        · have he : ∀ᶠ x in 𝓝[Set.Ioi r] r, q.eval x < 0 :=
            (q.continuous.continuousAt.eventually_lt continuousAt_const h).filter_mono nhdsWithin_le_nhds
          obtain ⟨x, hx, hneg⟩ := ((show ∀ᶠ x in 𝓝[Set.Ioi r] r, x ∈ Set.Ioi r from self_mem_nhdsWithin).and he).exists
          exact False.elim ((not_lt_of_ge (hqe x)) (mul_neg_of_pos_of_neg (sub_pos.mpr hx) hneg))
        · exact h
        · have he : ∀ᶠ x in 𝓝[Set.Iio r] r, 0 < q.eval x :=
            (continuousAt_const.eventually_lt q.continuous.continuousAt h).filter_mono nhdsWithin_le_nhds
          obtain ⟨x, hx, hpos⟩ := ((show ∀ᶠ x in 𝓝[Set.Iio r] r, x ∈ Set.Iio r from self_mem_nhdsWithin).and he).exists
          exact False.elim ((not_lt_of_ge (hqe x)) (mul_neg_of_neg_of_pos (sub_neg.mpr hx) hpos))
      obtain ⟨s, hs⟩ := dvd_iff_isRoot.mpr hqr
      have hps : p = (X-C r)^2 * s := by rw [hq, hs]; ring
      have hs0 : s ≠ 0 := by rintro rfl; simp [hps] at hp0
      have hn1 : (X-C r : ℝ[X]) ≠ 0 := X_sub_C_ne_zero r
      have hdg : s.natDegree ≤ 2*d := by
        rw [hps, natDegree_mul (pow_ne_zero _ hn1) hs0, natDegree_pow, natDegree_X_sub_C] at hp
        omega
      have hsn : ∀ x : ℝ, 0 ≤ s.eval x := by
        have hc : IsClosed {x : ℝ | 0 ≤ s.eval x} := isClosed_le continuous_const s.continuous
        have hh : ({r}ᶜ : Set ℝ) ⊆ {x : ℝ | 0 ≤ s.eval x} := by
          intro x hx
          have hpx := hn x
          rw [hps, eval_mul, eval_pow, eval_sub, eval_X, eval_C] at hpx
          have hxr : x ≠ r := by simpa using hx
          exact nonneg_of_mul_nonneg_right hpx (sq_pos_of_ne_zero (sub_ne_zero.mpr hxr))
        have hall := (dense_compl_singleton r).closure_eq
        intro x
        apply hc.closure_subset
        apply closure_mono hh
        rw [hall]
        trivial
      obtain ⟨a,b,ha,hb,hab⟩ := ih s hdg hsn
      refine ⟨(X-C r)*a,(X-C r)*b,?_,?_,?_⟩
      · have hh := @natDegree_mul_le _ _ (X-C r) a
        rw [natDegree_X_sub_C] at hh
        omega
      · have hh := @natDegree_mul_le _ _ (X-C r) b
        rw [natDegree_X_sub_C] at hh
        omega
      · rw [hps, hab]; ring
    · have hpu : ¬ IsUnit p := fun h ↦ hconst (natDegree_eq_zero_of_isUnit h)
      obtain ⟨q, hqi, s, hqs⟩ := WfDvdMonoid.exists_irreducible_factor hpu hp0
      have hqn : ∀ x : ℝ, q.eval x ≠ 0 := by
        intro x hx
        apply hr
        exact ⟨x, by simp [hqs, hx]⟩
      have hqd : q.natDegree ≤ 2 := hqi.natDegree_le_two
      have hqd0 : q.natDegree ≠ 0 := by
        intro h
        apply hqi.not_isUnit
        apply isUnit_iff_degree_eq_zero.mpr
        rw [degree_eq_natDegree hqi.ne_zero, h]
        rfl
      have hqd2 : q.natDegree = 2 := by
        by_contra h
        have h1 : q.natDegree = 1 := by omega
        have ha : q.coeff 1 ≠ 0 := by
          rw [← h1, coeff_natDegree]
          exact leadingCoeff_ne_zero.mpr hqi.ne_zero
        have he := eq_X_add_C_of_natDegree_le_one (show q.natDegree ≤ 1 by omega)
        apply hqn (-q.coeff 0 / q.coeff 1)
        have hh := congrArg (eval (-q.coeff 0 / q.coeff 1)) he
        rw [hh]
        simp only [eval_add, eval_mul, eval_X, eval_C]
        field_simp
        ring
      let c := q.coeff 2
      let u := q.coeff 1 / (2*c)
      let v := q.coeff 0 / c - u^2
      have hc : c ≠ 0 := by
        dsimp [c]
        rw [← hqd2, coeff_natDegree]
        exact leadingCoeff_ne_zero.mpr hqi.ne_zero
      have hqform : q = C c * ((X+C u)^2 + C v) := by
        apply Polynomial.funext
        intro x
        nth_rw 1 [as_sum_range_C_mul_X_pow q]
        rw [hqd2]
        norm_num [Finset.sum_range_succ]
        dsimp [u,v,c] at *
        field_simp
        ring
      have hv : 0 < v := by
        by_contra! h
        apply hqn (Real.sqrt (-v) - u)
        rw [hqform]
        simp only [eval_mul, eval_C, eval_add, eval_pow, eval_X]
        rw [sub_add_cancel, Real.sq_sqrt (by linarith : 0 ≤ -v), neg_add_cancel, mul_zero]
      let t := C c * s
      have hpt : p = ((X+C u)^2 + C v) * t := by rw [hqs, hqform]; dsimp [t]; ring
      have hs0 : s ≠ 0 := by rintro rfl; simp [hqs] at hp0
      have htdeg : t.natDegree ≤ 2*d := by
        rw [hqs, natDegree_mul hqi.ne_zero hs0, hqd2] at hp
        have hh := natDegree_C_mul_le c s
        dsimp [t]
        omega
      have htn : ∀ x : ℝ, 0 ≤ t.eval x := by
        intro x
        have hh := hn x
        rw [hpt, eval_mul, eval_add, eval_pow, eval_add, eval_X, eval_C, eval_C] at hh
        exact nonneg_of_mul_nonneg_right hh (by positivity)
      obtain ⟨a,b,ha,hb,hab⟩ := ih t htdeg htn
      let A : ℝ[X] := X+C u
      let B : ℝ[X] := C (Real.sqrt v)
      have huv : (X+C u)^2+C v = A^2+B^2 := by
        dsimp [A,B]
        rw [← map_pow, Real.sq_sqrt hv.le]
      have hA : A.natDegree = 1 := natDegree_X_add_C u
      have hB : B.natDegree = 0 := natDegree_C _
      refine ⟨A*a-B*b, A*b+B*a, ?_, ?_, ?_⟩
      · have h1 := @natDegree_mul_le _ _ A a
        have h2 := @natDegree_mul_le _ _ B b
        have h3 := natDegree_sub_le (A*a) (B*b)
        omega
      · have h1 := @natDegree_mul_le _ _ A b
        have h2 := @natDegree_mul_le _ _ B a
        have h3 := natDegree_add_le (A*b) (B*a)
        omega
      · rw [hpt, huv, hab]; ring


open OMA.S_mo_331480

private abbrev MP := MvPolynomial (Fin 3) ℝ
private noncomputable abbrev qmk (F : MP) := Ideal.Quotient.mk (Ideal.span {F})
private noncomputable abbrev z : MP := MvPolynomial.X 2

private noncomputable def deh : MP →+* ℝ[X] :=
  MvPolynomial.eval₂Hom Polynomial.C ![Polynomial.X, 1, 0]

private lemma deh_X0 : deh (MvPolynomial.X 0) = Polynomial.X := by simp [deh]
private lemma deh_X1 : deh (MvPolynomial.X 1) = 1 := by simp [deh]
private lemma deh_X2 : deh z = 0 := by simp [deh]
private lemma deh_C (r : ℝ) : deh (MvPolynomial.C r) = Polynomial.C r := by simp [deh]

private lemma deh_monom (s : Fin 3 →₀ ℕ) (r : ℝ) :
    deh (MvPolynomial.monomial s r) = Polynomial.C r * Polynomial.X^(s 0) * (0 : ℝ[X])^(s 2) := by
  rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_three]
  simp only [map_mul, map_pow, deh_X0, deh_X1, deh_X2, deh_C, one_pow, one_mul, mul_assoc]

private noncomputable def homLift (d : ℕ) (p : ℝ[X]) : MP :=
  ∑ i ∈ Finset.range (d+1), MvPolynomial.C (p.coeff i) *
    MvPolynomial.X 0 ^ i * MvPolynomial.X 1 ^ (d-i)

private lemma homLift_hom (d : ℕ) (p : ℝ[X]) : (homLift d p).IsHomogeneous d := by
  apply MvPolynomial.IsHomogeneous.sum
  intro i hi
  have hh : i + (d-i) = d := by simp at hi; omega
  simpa only [hh] using ((MvPolynomial.isHomogeneous_X_pow (R := ℝ) (0 : Fin 3) i).C_mul (p.coeff i)).mul
    (MvPolynomial.isHomogeneous_X_pow (R := ℝ) (1 : Fin 3) (d-i))

private lemma homLift_zero (d : ℕ) : homLift d 0 = 0 := by simp [homLift]

private lemma homLift_add (d : ℕ) (p q : ℝ[X]) :
    homLift d (p+q) = homLift d p + homLift d q := by
  simp [homLift, coeff_add, add_mul, Finset.sum_add_distrib]

private lemma deh_homLift (d : ℕ) (p : ℝ[X]) (hp : p.natDegree ≤ d) :
    deh (homLift d p) = p := by
  simp only [homLift, map_sum, map_mul, map_pow, deh_C, deh_X0, deh_X1, one_pow, mul_one]
  exact (as_sum_range_C_mul_X_pow' p (by omega)).symm

private lemma homLift_monom (d i : ℕ) (r : ℝ) (hi : i ≤ d) :
    homLift d (Polynomial.C r * Polynomial.X^i) =
      MvPolynomial.C r * MvPolynomial.X 0^i * MvPolynomial.X 1^(d-i) := by
  unfold homLift
  rw [Finset.sum_eq_single i]
  · simp
  · intro b hb hbi
    simp [hbi]
  · intro h
    exact False.elim (h (Finset.mem_range.mpr (by omega)))

private lemma deh_hom_reconstruct (d : ℕ) (p : MP) (hp : p.IsHomogeneous d) :
    (deh p).natDegree ≤ d ∧ qmk z (homLift d (deh p)) = qmk z p := by
  induction hp using MvPolynomial.IsWeightedHomogeneous.induction_on with
  | zero => simp [homLift_zero]
  | add p q hp hq ihp ihq =>
    rw [map_add, homLift_add, map_add, map_add, ihp.2, ihq.2]
    exact ⟨(natDegree_add_le _ _).trans (max_le ihp.1 ihq.1), rfl⟩
  | monomial s r hs =>
    have hd : s 0 + s 1 + s 2 = d := by
      change (Finsupp.weight (fun _ => 1)) s = d at hs
      rw [← Finsupp.degree_eq_weight_one, Finsupp.degree_eq_sum, Fin.sum_univ_three] at hs
      exact hs
    rw [deh_monom]
    by_cases hz : s 2 = 0
    · rw [hz, pow_zero, mul_one, homLift_monom _ _ _ (by omega)]
      refine ⟨(natDegree_C_mul_X_pow_le _ _).trans (by omega), ?_⟩
      rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_three,
        hz, pow_zero, mul_one, ← mul_assoc, show d-s 0 = s 1 by omega]
    · rw [zero_pow hz, mul_zero, homLift_zero, map_zero]
      refine ⟨by simp, ?_⟩
      rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_three]
      simp only [map_mul, map_pow, qmk, Ideal.Quotient.mk_singleton_self, zero_pow hz, mul_zero]

private lemma deh_equal_of_qmk {p q : MP} (h : qmk z p = qmk z q) :
    deh p = deh q := by
  have hl : ∀ a ∈ Ideal.span ({z} : Set MP), deh a = 0 := by
    intro a ha
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.mp ha
    simp [deh_X2]
  exact congrArg (Ideal.Quotient.lift _ deh hl) h

private lemma line_upper (d : ℕ) : PythagorasBound z d 2 := by
  intro h hh
  obtain ⟨N, f, hf, rfl⟩ := hh
  let p : MP := ∑ i : Fin N, f i ^ 2
  have hp : p.IsHomogeneous (2*d) := by
    apply MvPolynomial.IsHomogeneous.sum
    intro i hi
    simpa [Nat.mul_comm] using (hf i).pow 2
  have hnn : ∀ x : ℝ, 0 ≤ (deh p).eval x := by
    intro x
    simp only [p, map_sum, map_pow, Polynomial.eval_finsetSum, Polynomial.eval_pow]
    exact Finset.sum_nonneg (fun _ _ ↦ sq_nonneg _)
  obtain ⟨a,b,ha,hb,hab⟩ := poly_two_sq d (deh p) (deh_hom_reconstruct _ _ hp).1 hnn
  let A := homLift d a
  let B := homLift d b
  have hAB : (A^2+B^2 : MP).IsHomogeneous (2*d) := by
    simpa [Nat.mul_comm] using ((homLift_hom d a).pow 2).add ((homLift_hom d b).pow 2)
  have heq : deh p = deh (A^2+B^2) := by
    simp [A,B, deh_homLift d a ha, deh_homLift d b hb, hab]
  have hq : qmk z p = qmk z (A^2+B^2) := by
    rw [← (deh_hom_reconstruct _ _ hp).2, heq, (deh_hom_reconstruct _ _ hAB).2]
  refine ⟨![A,B], ?_, ?_⟩
  · intro i
    fin_cases i
    · exact homLift_hom _ _
    · exact homLift_hom _ _
  · simpa [p, Fin.sum_univ_two] using hq

private lemma line_lower (d : ℕ) (hd : 1 ≤ d) : ¬ PythagorasBound z d 1 := by
  intro H
  let x : MP := MvPolynomial.X 0 ^ d
  let y : MP := MvPolynomial.X 1 ^ d
  have hh : IsSumOfSquares z d ((qmk z x)^2+(qmk z y)^2) := by
    refine ⟨2, ![x,y], ?_, by simp [Fin.sum_univ_two]⟩
    intro i
    fin_cases i
    · exact MvPolynomial.isHomogeneous_X_pow _ _
    · exact MvPolynomial.isHomogeneous_X_pow _ _
  obtain ⟨f, hf, he⟩ := H _ hh
  have heq : qmk z (x^2+y^2) = qmk z (f 0 ^ 2) := by simpa using he
  let q := deh (f 0)
  have hq : Polynomial.X^(2*d) + 1 = q^2 := by
    have hh := deh_equal_of_qmk heq
    simpa [x,y,q, deh_X0,deh_X1, ← pow_mul, Nat.mul_comm] using hh
  have hder := congrArg Polynomial.derivative hq
  simp only [derivative_add, derivative_one, add_zero] at hder
  rw [derivative_X_pow, derivative_pow] at hder
  have hdiv : q ∣ Polynomial.C (↑(2*d) : ℝ) * Polynomial.X^(2*d-1) := by
    rw [hder]
    refine ⟨C 2 * derivative q, ?_⟩
    norm_num
    ring
  have hu : IsUnit (Polynomial.C (↑(2*d) : ℝ)) := by
    exact isUnit_C.mpr (isUnit_iff_ne_zero.mpr (by exact_mod_cast (show 2*d ≠ 0 by omega)))
  have hdiv' : q ∣ Polynomial.X^(2*d) := by
    have h := dvd_mul_of_dvd_left (hu.dvd_mul_left.mp hdiv) (Polynomial.X : ℝ[X])
    rw [← pow_succ, show 2*d-1+1 = 2*d by omega] at h
    exact h
  have hdiv'' : q ∣ Polynomial.X^(2*d)+1 := hq ▸ dvd_pow_self q (by decide)
  have hunit : IsUnit q := isUnit_of_dvd_one (by simpa using dvd_sub hdiv'' hdiv')
  have hd0 : q.natDegree = 0 := natDegree_eq_zero_of_isUnit hunit
  have hh : (Polynomial.X^(2*d) + 1 : ℝ[X]).natDegree = 2*d := by
    rw [natDegree_add_eq_left_of_natDegree_lt, natDegree_X_pow]
    simp
    omega
  rw [hq, natDegree_pow, hd0] at hh
  omega


open scoped MatrixOrder
open Module

private abbrev homSpace (d : ℕ) := MvPolynomial.homogeneousSubmodule (Fin 3) ℝ d

private noncomputable def expEquiv (d : ℕ) :
    {s : Fin 3 →₀ ℕ // s.degree = d} ≃ Sym (Fin 3) d where
  toFun s := ⟨Finsupp.toMultiset s.1, by
    rw [Finsupp.card_toMultiset]
    exact s.2⟩
  invFun s := ⟨Multiset.toFinsupp s.toMultiset, by
    have hh := Finsupp.card_toMultiset (Multiset.toFinsupp s.toMultiset)
    rw [Multiset.toFinsupp_toMultiset, Sym.card_coe] at hh
    exact hh.symm⟩
  left_inv s := by
    apply Subtype.ext
    exact Finsupp.toMultiset_toFinsupp _
  right_inv s := by
    apply Sym.ext
    exact Multiset.toFinsupp_toMultiset _

private lemma finrank_hom (d : ℕ) : finrank ℝ (homSpace d) = (d+2).choose 2 := by
  classical
  let : Fintype ↑({s : Fin 3 →₀ ℕ | s.degree = d} : Set _) :=
    Fintype.ofEquiv (Sym (Fin 3) d) (expEquiv d).symm
  unfold homSpace
  rw [MvPolynomial.homogeneousSubmodule_eq_finsupp_supported]
  rw [(AddMonoidAlgebra.supportedEquivFinsupp (R := ℝ) (S := ℝ)
    {s : Fin 3 →₀ ℕ | s.degree = d}).finrank_eq, Module.finrank_finsupp_self]
  let e : ↑({s : Fin 3 →₀ ℕ | s.degree = d} : Set _) ≃ Sym (Fin 3) d := expEquiv d
  rw [Fintype.card_congr e, Sym.card_sym_eq_choose, Fintype.card_fin,
    show 3+d-1 = d+2 by omega, Nat.choose_symm_add]

private noncomputable def qLin (F : MP) (d : ℕ) :
    homSpace d →ₗ[ℝ] PlaneCoordRing F :=
  (Ideal.Quotient.mkₐ ℝ (Ideal.span {F})).toLinearMap.comp (homSpace d).subtype

private lemma qLin_apply (F : MP) (d : ℕ) (x : homSpace d) :
    qLin F d x = qmk F (x : MP) := rfl

private lemma gramEval {ι κ A : Type*} [Fintype ι] [Fintype κ] [CommRing A]
    [Algebra ℝ A] (M : Matrix ι κ ℝ) (b : κ → A) :
    (∑ j, (∑ i, M j i • b i)^2) =
      ∑ i, ∑ k, ((M.conjTranspose * M) i k) • (b i * b k) := by
  classical
  calc
    _ = ∑ j, ∑ i, ∑ k, (M j i * M j k) • (b i * b k) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [pow_two, Finset.sum_mul]
      simp only [Finset.mul_sum, smul_mul_smul_comm]
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, star_trivial, Finset.sum_smul]

private lemma pad_bound {F : MP} {d r k : ℕ} (hrk : r ≤ k)
    (h : PlaneCoordRing F) (hs : IsSumOfKSquares F d r h) :
    IsSumOfKSquares F d k h := by
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hrk
  obtain ⟨f,hf,he⟩ := hs
  refine ⟨Fin.append f (fun _ : Fin e => 0), ?_, ?_⟩
  · intro i
    refine Fin.addCases ?_ ?_ i
    · intro i
      simpa only [Fin.append_left] using hf i
    · intro i
      simpa only [Fin.append_right] using MvPolynomial.isHomogeneous_zero (R := ℝ) (σ := Fin 3) d
  · rw [he, Fin.sum_univ_add]
    simp [Fin.append_left, Fin.append_right]

private lemma gram_bound (F : MP) (d k : ℕ)
    (hk : finrank ℝ (LinearMap.range (qLin F d)) ≤ k) : PythagorasBound F d k := by
  classical
  let : Module.Finite ℝ (homSpace d) :=
    Module.Finite.of_fg (MvPolynomial.homogeneousSubmodule_fg (Fin 3) ℝ d)
  let L := qLin F d
  let r := finrank ℝ L.range
  let B := Module.finBasis ℝ L.range
  have hb : ∀ i : Fin r, ∃ p : homSpace d, L p = (B i : PlaneCoordRing F) :=
    fun i ↦ (B i).2
  choose u hu using hb
  intro h hh
  obtain ⟨N,f,hf,rfl⟩ := hh
  let v : Fin N → L.range := fun j ↦ L.rangeRestrict ⟨f j,hf j⟩
  let M : Matrix (Fin N) (Fin r) ℝ := fun j i ↦ B.repr (v j) i
  have hrepr : ∀ j, qmk F (f j) = ∑ i, M j i • (B i : PlaneCoordRing F) := by
    intro j
    change (v j : PlaneCoordRing F) = _
    have ht := congrArg Subtype.val (B.sum_repr (v j))
    simpa only [Submodule.coe_sum, Submodule.coe_smul, M] using ht.symm
  obtain ⟨S, hS⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp
    (Matrix.posSemidef_conjTranspose_mul_self M).nonneg
  rw [Matrix.star_eq_conjTranspose] at hS
  let g : Fin r → homSpace d := fun j ↦ ∑ i, S j i • u i
  have hgrepr : ∀ j, qmk F (g j : MP) = ∑ i, S j i • (B i : PlaneCoordRing F) := by
    intro j
    change L (g j) = _
    simp [g, hu]
  apply pad_bound hk
  refine ⟨fun j ↦ (g j : MP), fun j ↦ (g j).2, ?_⟩
  simp only [hrepr, hgrepr]
  let b : Fin r → PlaneCoordRing F := fun i ↦ B i
  calc
    _ = _ := gramEval M b
    _ = ∑ i, ∑ j, ((S.conjTranspose * S) i j) • (b i * b j) := by rw [hS]
    _ = _ := (gramEval S b).symm

private lemma ambient_upper : part1_ambient_pythagoras_upper_bound := by
  intro F d hd
  let : Module.Finite ℝ (homSpace d) :=
    Module.Finite.of_fg (MvPolynomial.homogeneousSubmodule_fg (Fin 3) ℝ d)
  apply gram_bound
  exact (LinearMap.finrank_range_le (qLin F d)).trans_eq (finrank_hom d)

private lemma curve_upper : part2_curve_hilbert_pythagoras_upper_bound := by
  intro F m d hF hFm hm hmd
  let : Module.Finite ℝ (homSpace d) :=
    Module.Finite.of_fg (MvPolynomial.homogeneousSubmodule_fg (Fin 3) ℝ d)
  let : Module.Finite ℝ (homSpace (d-m)) :=
    Module.Finite.of_fg (MvPolynomial.homogeneousSubmodule_fg (Fin 3) ℝ (d-m))
  let L : homSpace (d-m) →ₗ[ℝ] homSpace d :=
    ((LinearMap.mulLeft ℝ F).comp (homSpace (d-m)).subtype).codRestrict _ (by
      intro p
      change (F * (p : MP)).IsHomogeneous d
      simpa only [show m+(d-m)=d by omega] using hFm.mul p.2)
  have hLinj : Function.Injective L := by
    intro x y he
    apply Subtype.ext
    have hh := congrArg Subtype.val he
    exact mul_left_cancel₀ hF hh
  have hLker : L.range ≤ (qLin F d).ker := by
    rintro _ ⟨x,rfl⟩
    rw [LinearMap.mem_ker, qLin_apply]
    change qmk F (F * (x : MP)) = 0
    simp only [map_mul, qmk, Ideal.Quotient.mk_singleton_self, zero_mul]
  have hdim := Submodule.finrank_mono hLker
  rw [LinearMap.finrank_range_of_inj hLinj, finrank_hom] at hdim
  have hnull := (qLin F d).finrank_range_add_finrank_ker
  rw [finrank_hom] at hnull
  apply gram_bound
  omega


private lemma ambient_lower : ¬ PythagorasBound (0 : MP) 1 2 := by
  intro H
  let p : MP := ∑ i : Fin 3, MvPolynomial.X i ^ 2
  have hh : IsSumOfSquares 0 1 (qmk 0 p) := by
    refine ⟨3, MvPolynomial.X, MvPolynomial.isHomogeneous_X _, ?_⟩
    simp [p]
  obtain ⟨f,hf,he⟩ := H _ hh
  have heq : qmk 0 p = qmk 0 (∑ i, f i ^ 2) := by simpa using he
  have heq' : p = ∑ i, f i ^ 2 := by
    have h := Ideal.Quotient.eq.mp heq
    have hz : Ideal.span ({(0 : MP)} : Set MP) = ⊥ := by simp
    rw [hz, Ideal.mem_bot] at h
    exact sub_eq_zero.mp h
  have hcoeff : ∀ i : Fin 2, ∃ c : Fin 3 → ℝ, ∑ j, c j • MvPolynomial.X j = f i := by
    intro i
    have hmem : f i ∈ homSpace 1 := hf i
    rw [homSpace, MvPolynomial.homogeneousSubmodule_one_eq_span_X] at hmem
    exact (Submodule.mem_span_range_iff_exists_fun ℝ).mp hmem
  choose c hc using hcoeff
  let M : Matrix (Fin 2) (Fin 3) ℝ := c
  have hker : M.mulVecLin.ker = ⊥ := by
    apply le_antisymm ?_ bot_le
    intro v hv
    have hMv : M.mulVecLin v = 0 := hv
    have hfv : ∀ i, MvPolynomial.eval v (f i) = 0 := by
      intro i
      rw [← hc i]
      simp only [map_sum, MvPolynomial.smul_eq_C_mul, map_mul,
        MvPolynomial.eval_C, MvPolynomial.eval_X]
      exact congrFun hMv i
    have hs := congrArg (MvPolynomial.eval v) heq'
    simp only [p, map_sum, map_pow, MvPolynomial.eval_X, hfv, zero_pow (by decide : 2 ≠ 0),
      Finset.sum_const_zero] at hs
    have hv0 : ∀ j : Fin 3, v j = 0 := by
      intro j
      have h := (Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ)
        (f := fun k : Fin 3 ↦ v k ^ 2) (fun _ _ ↦ sq_nonneg _)).mp hs j (Finset.mem_univ j)
      simpa using h
    have hev : v = 0 := funext hv0
    rw [hev]
    exact Submodule.zero_mem _
  have hinj := LinearMap.ker_eq_bot.mp hker
  have hdim := LinearMap.finrank_le_finrank_of_injective hinj
  simp at hdim

end OMA.Aux_mo_331480

theorem OMA.solution : type_of% @OMA.S_mo_331480.main := by
  refine ⟨OMA.Aux_mo_331480.ambient_upper, OMA.Aux_mo_331480.curve_upper, ?_, ?_⟩
  · exact ⟨OMA.Aux_mo_331480.ambient_upper 0 1 (by decide), OMA.Aux_mo_331480.ambient_lower⟩
  · intro d hd
    exact ⟨OMA.Aux_mo_331480.line_upper d, OMA.Aux_mo_331480.line_lower d hd⟩
