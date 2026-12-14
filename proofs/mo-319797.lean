import OMAStatements.S_mo_319797

/-!
# Proof of `mo-319797`: Constructive Bernstein–Sato Operators for Quasi-Homogeneous Polynomials

Zero extra imports beyond `OMAStatements.S_mo_319797`.
-/

namespace OMA.P_mo_319797

open OMA.S_mo_319797

/-! ### Section 1: Basic `liftPoly` & `pderiv` Lemmas -/

private lemma liftPoly_zero {K : Type*} [CommRing K] {n : ℕ} :
    liftPoly (0 : MvPolynomial (Fin n) K) = 0 :=
  map_zero _

private lemma liftPoly_one {K : Type*} [CommRing K] {n : ℕ} :
    liftPoly (1 : MvPolynomial (Fin n) K) = 1 :=
  map_one _

private lemma liftPoly_add {K : Type*} [CommRing K] {n : ℕ}
    (f g : MvPolynomial (Fin n) K) :
    liftPoly (f + g) = liftPoly f + liftPoly g :=
  map_add _ f g

private lemma liftPoly_mul {K : Type*} [CommRing K] {n : ℕ}
    (f g : MvPolynomial (Fin n) K) :
    liftPoly (f * g) = liftPoly f * liftPoly g :=
  map_mul _ f g

private lemma liftPoly_sum {K : Type*} [CommRing K] {n : ℕ} {ι : Type*}
    (s : Finset ι) (f : ι → MvPolynomial (Fin n) K) :
    liftPoly (∑ i ∈ s, f i) = ∑ i ∈ s, liftPoly (f i) :=
  map_sum _ f s

private lemma liftPoly_C {K : Type*} [CommRing K] {n : ℕ} (a : K) :
    liftPoly (MvPolynomial.C a : MvPolynomial (Fin n) K) = MvPolynomial.C (Polynomial.C a) :=
  MvPolynomial.map_C Polynomial.C a

private lemma liftPoly_X {K : Type*} [CommRing K] {n : ℕ} (i : Fin n) :
    liftPoly (MvPolynomial.X i : MvPolynomial (Fin n) K) = MvPolynomial.X i :=
  MvPolynomial.map_X Polynomial.C i

private lemma pderiv_liftPoly {K : Type*} [CommRing K] {n : ℕ}
    (i : Fin n) (f : MvPolynomial (Fin n) K) :
    MvPolynomial.pderiv i (liftPoly f) = liftPoly (MvPolynomial.pderiv i f) := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    rw [liftPoly_C, MvPolynomial.pderiv_C, MvPolynomial.pderiv_C, liftPoly_zero]
  | add p q hp hq =>
    rw [liftPoly_add, map_add, map_add, liftPoly_add, hp, hq]
  | mul_X p j hp =>
    rw [liftPoly_mul, liftPoly_X, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_mul,
      MvPolynomial.pderiv_X, MvPolynomial.pderiv_X, liftPoly_add, liftPoly_mul, liftPoly_mul,
      liftPoly_X, hp]
    by_cases h : j = i
    · subst h; simp [Pi.single_eq_same, liftPoly_one]
    · simp [Pi.single_eq_of_ne h, liftPoly_zero]

private lemma pderiv_pow_nat {R : Type*} [CommRing R] {σ : Type*}
    (i : σ) (f : MvPolynomial σ R) :
    ∀ k : ℕ, MvPolynomial.pderiv i (f ^ k) = (k : MvPolynomial σ R) * f ^ (k - 1) * MvPolynomial.pderiv i f
  | 0 => by simp
  | k + 1 => by
    rw [pow_succ, MvPolynomial.pderiv_mul, pderiv_pow_nat i f k]
    cases k with
    | zero => simp
    | succ m =>
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
      rw [show f ^ (m + 1) = f ^ m * f from pow_succ f m]
      ring

/-! ### Section 2: Part 1 — Weyl Algebra Soundness -/

private lemma evalShift_mul_pow {K : Type*} [CommRing K] {n : ℕ}
    (f : MvPolynomial (Fin n) K) :
    ∀ (P : DiffOp K n) (c : Polynomial K) (g : MvPolynomial (Fin n) (Polynomial K)) (r : ℕ),
      P.evalShift f c (g * liftPoly f ^ r) =
        P.evalShift f (c + (r : Polynomial K)) g * liftPoly f ^ r
  | .mul a, c, g, r => by
    simp only [DiffOp.evalShift, mul_assoc]
  | .deriv i, c, g, r => by
    simp only [DiffOp.evalShift, MvPolynomial.pderiv_mul, pderiv_pow_nat, pderiv_liftPoly]
    cases r with
    | zero => simp
    | succ m =>
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, map_add, map_natCast, map_one]
      rw [show liftPoly f ^ (m + 1) = liftPoly f ^ m * liftPoly f from pow_succ _ m]
      ring
  | .add P Q, c, g, r => by
    simp only [DiffOp.evalShift]
    rw [evalShift_mul_pow f P c g r, evalShift_mul_pow f Q c g r]
    ring
  | .comp P Q, c, g, r => by
    simp only [DiffOp.evalShift]
    rw [evalShift_mul_pow f Q c g r, evalShift_mul_pow f P (c - (Q.order : Polynomial K)) _ r]
    have hsub : c - (Q.order : Polynomial K) + (r : Polynomial K) =
        c + (r : Polynomial K) - (Q.order : Polynomial K) := by ring
    rw [hsub]

private lemma weyl_commutator {K : Type*} [CommRing K] {n : ℕ}
    (f : MvPolynomial (Fin n) K) (i j : Fin n)
    (c : Polynomial K) (g : MvPolynomial (Fin n) (Polynomial K)) :
    (DiffOp.comp (DiffOp.deriv i) (DiffOp.mul (MvPolynomial.X j))).evalShift f c g -
      (DiffOp.comp (DiffOp.mul (MvPolynomial.X j)) (DiffOp.deriv i)).evalShift f c g =
      if i = j then g * liftPoly f else 0 := by
  simp only [DiffOp.evalShift, DiffOp.order, Nat.cast_zero, sub_zero, MvPolynomial.pderiv_mul,
    MvPolynomial.pderiv_X]
  by_cases h : i = j
  · subst h
    simp only [Pi.single_eq_same, ↓reduceIte]
    ring
  · have hne : j ≠ i := Ne.symm h
    simp only [Pi.single_eq_of_ne hne, h, ↓reduceIte]
    ring

/-! ### Section 3: Euler's Identity for Weighted Homogeneous Polynomials -/

private lemma isWeightedHomog_zero {K : Type*} [CommRing K] {n : ℕ}
    (w : Fin n → ℕ) (d : ℕ) :
    IsWeightedHomog w d (0 : MvPolynomial (Fin n) K) := by
  intro m hm
  simp at hm

private lemma isWeightedHomog_one {K : Type*} [CommRing K] {n : ℕ}
    (w : Fin n → ℕ) :
    IsWeightedHomog w 0 (1 : MvPolynomial (Fin n) K) := by
  intro m hm
  have hm0 : m = 0 := by
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_one] at hm
    by_contra hne
    exact hm (if_neg (Ne.symm hne))
  subst hm0
  simp

private lemma isWeightedHomog_X_mul {K : Type*} [CommRing K] {n : ℕ}
    (w : Fin n → ℕ) (ℓ : ℕ) (i : Fin n) (h : MvPolynomial (Fin n) K)
    (hh : IsWeightedHomog w ℓ h) :
    IsWeightedHomog w (ℓ + w i) (MvPolynomial.X i * h) := by
  intro m hm
  rw [h.as_sum, Finset.mul_sum, MvPolynomial.mem_support_iff, MvPolynomial.coeff_sum] at hm
  have hex : ∃ x ∈ h.support,
      MvPolynomial.coeff m (MvPolynomial.X i * MvPolynomial.monomial x (MvPolynomial.coeff x h)) ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hm (Finset.sum_eq_zero hall)
  rcases hex with ⟨x, hx, hne⟩
  rw [MvPolynomial.X, MvPolynomial.monomial_mul, MvPolynomial.coeff_monomial] at hne
  have hmx : Finsupp.single i 1 + x = m := by
    by_contra hneq
    exact hne (if_neg hneq)
  subst hmx
  have hsum : (∑ j : Fin n, w j * ((Finsupp.single i 1 : Fin n →₀ ℕ) + x) j) =
      (∑ j : Fin n, w j * (Finsupp.single i 1 : Fin n →₀ ℕ) j) + ∑ j : Fin n, w j * x j := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    simp [mul_add]
  rw [hsum, hh x hx]
  have hsingle : (∑ j : Fin n, w j * (Finsupp.single i 1 : Fin n →₀ ℕ) j) = w i := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      simp [Finsupp.single_eq_of_ne hji]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  rw [hsingle]
  omega

private lemma euler_monomial {K : Type*} [CommRing K] {n : ℕ}
    (w : Fin n → ℕ) (m : Fin n →₀ ℕ) (a : K) :
    (∑ i : Fin n, MvPolynomial.C (w i : K) * MvPolynomial.X i *
        MvPolynomial.pderiv i (MvPolynomial.monomial m a)) =
      MvPolynomial.C ((∑ i : Fin n, w i * m i : ℕ) : K) * MvPolynomial.monomial m a := by
  have hterm : ∀ i : Fin n,
      MvPolynomial.C (w i : K) * MvPolynomial.X i *
        MvPolynomial.pderiv i (MvPolynomial.monomial m a) =
      MvPolynomial.monomial m ((w i * m i : ℕ) * a) := by
    intro i
    rw [MvPolynomial.pderiv_monomial, MvPolynomial.X, MvPolynomial.C_mul_monomial,
      MvPolynomial.monomial_mul]
    by_cases hmi : m i = 0
    · simp [hmi]
    · have hadd : Finsupp.single i 1 + (m - Finsupp.single i 1) = m := by
        ext j
        by_cases hji : j = i
        · subst hji; simp [Finsupp.single_eq_same]; omega
        · simp [Finsupp.single_eq_of_ne hji]
      rw [hadd]
      congr 1
      push_cast
      ring
  simp_rw [hterm]
  rw [MvPolynomial.C_mul_monomial]
  have hsum_mon : ∀ (s : Finset (Fin n)),
      (∑ i ∈ s, MvPolynomial.monomial m ((w i * m i : ℕ) * a)) =
      MvPolynomial.monomial m ((∑ i ∈ s, (w i * m i : ℕ) : K) * a) := by
    intro s
    induction s using Finset.cons_induction with
    | empty => simp
    | cons j s hj ih =>
      rw [Finset.sum_cons, ih, Finset.sum_cons, ← map_add (MvPolynomial.monomial m)]
      congr 1
      ring
  rw [hsum_mon Finset.univ]
  congr 1
  simp [Nat.cast_sum]

private lemma euler_identity {K : Type*} [CommRing K] {n : ℕ}
    (w : Fin n → ℕ) (d : ℕ) (f : MvPolynomial (Fin n) K)
    (hf : IsWeightedHomog w d f) :
    (∑ i : Fin n, MvPolynomial.C (w i : K) * MvPolynomial.X i * MvPolynomial.pderiv i f) =
      MvPolynomial.C (d : K) * f := by
  conv_lhs => rw [f.as_sum]
  conv_rhs => rw [f.as_sum]
  simp_rw [map_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro m hm
  rw [euler_monomial w m (MvPolynomial.coeff m f), hf m hm]

/-! ### Section 4: `StrongActs` Calculus & Finite Operator Sums -/

private def StrongActs {K : Type*} [CommRing K] {n : ℕ}
    (f : MvPolynomial (Fin n) K) (P : DiffOp K n)
    (h : MvPolynomial (Fin n) (Polynomial K)) : Prop :=
  1 ≤ P.order ∧ P.evalShift f 1 1 = h * liftPoly f ^ (P.order - 1)

private lemma strongActs_satisfiesBS {K : Type*} [CommRing K] {n : ℕ}
    {f : MvPolynomial (Fin n) K} {P : DiffOp K n} {b : Polynomial K}
    (hP : StrongActs f P (MvPolynomial.C b)) :
    SatisfiesBS f P b := by
  rcases hP with ⟨hord, heval⟩
  unfold SatisfiesBS
  rw [heval, mul_assoc, ← pow_succ, Nat.sub_add_cancel hord]

private lemma strongActs_mul_left {K : Type*} [CommRing K] {n : ℕ}
    {f : MvPolynomial (Fin n) K} {P : DiffOp K n}
    {h : MvPolynomial (Fin n) (Polynomial K)}
    (a : MvPolynomial (Fin n) (Polynomial K))
    (hP : StrongActs f P h) :
    StrongActs f (DiffOp.comp (DiffOp.mul a) P) (a * h) := by
  rcases hP with ⟨hord, heval⟩
  refine ⟨by simp [DiffOp.order, hord], ?_⟩
  simp only [DiffOp.evalShift, DiffOp.order, zero_add]
  rw [heval, mul_assoc]

private lemma strongActs_add {K : Type*} [CommRing K] {n : ℕ}
    {f : MvPolynomial (Fin n) K} {P Q : DiffOp K n}
    {h₁ h₂ : MvPolynomial (Fin n) (Polynomial K)}
    (hP : StrongActs f P h₁) (hQ : StrongActs f Q h₂) :
    StrongActs f (DiffOp.add P Q) (h₁ + h₂) := by
  rcases hP with ⟨hPord, hPeval⟩
  rcases hQ with ⟨hQord, hQeval⟩
  refine ⟨le_trans hPord (le_max_left _ _), ?_⟩
  simp only [DiffOp.evalShift, DiffOp.order]
  rw [hPeval, hQeval, mul_assoc, mul_assoc, ← pow_add, ← pow_add]
  have h1 : P.order - 1 + (max P.order Q.order - P.order) = max P.order Q.order - 1 := by omega
  have h2 : Q.order - 1 + (max P.order Q.order - Q.order) = max P.order Q.order - 1 := by omega
  rw [h1, h2, add_mul]

/-- Non-empty sum of differential operators indexed by `Fin (m + 1)`. -/
private def sumFinOp {K : Type*} [CommRing K] {n : ℕ} :
    ∀ {m : ℕ}, (Fin (m + 1) → DiffOp K n) → DiffOp K n
  | 0, Ps => Ps 0
  | _ + 1, Ps => DiffOp.add (Ps 0) (sumFinOp (fun i => Ps i.succ))

private lemma strongActs_sumFinOp {K : Type*} [CommRing K] {n : ℕ}
    {f : MvPolynomial (Fin n) K} :
    ∀ {m : ℕ} (Ps : Fin (m + 1) → DiffOp K n)
      (hs : Fin (m + 1) → MvPolynomial (Fin n) (Polynomial K)),
      (∀ i, StrongActs f (Ps i) (hs i)) →
      StrongActs f (sumFinOp Ps) (∑ i : Fin (m + 1), hs i)
  | 0, Ps, hs, hAll => by
    change StrongActs f (Ps 0) (∑ i : Fin 1, hs i)
    rw [Fin.sum_univ_one]
    exact hAll 0
  | m + 1, Ps, hs, hAll => by
    change StrongActs f (DiffOp.add (Ps 0) (sumFinOp (fun i => Ps i.succ))) (∑ i : Fin (m + 2), hs i)
    rw [Fin.sum_univ_succ]
    exact strongActs_add (hAll 0) (strongActs_sumFinOp (fun i => Ps i.succ) (fun i => hs i.succ) (fun i => hAll i.succ))

private lemma sumFinOp_order_ge {K : Type*} [CommRing K] {n : ℕ} :
    ∀ {m : ℕ} (Ps : Fin (m + 1) → DiffOp K n) (k : ℕ),
      (∀ i, k ≤ (Ps i).order) → k ≤ (sumFinOp Ps).order
  | 0, _, _, hAll => hAll 0
  | _ + 1, _, _, hAll =>
    le_trans (hAll 0) (le_max_left _ _)

private lemma sumFinOp_evalShift_uniform {K : Type*} [CommRing K] {n : ℕ}
    (f : MvPolynomial (Fin n) K) :
    ∀ {m : ℕ} (Ps : Fin (m + 1) → DiffOp K n)
      (hs : Fin (m + 1) → MvPolynomial (Fin n) (Polynomial K)),
      (∀ i, 2 ≤ (Ps i).order) →
      (∀ i, (Ps i).evalShift f 1 1 = hs i * liftPoly f ^ ((Ps i).order - 2)) →
      (sumFinOp Ps).evalShift f 1 1 =
        (∑ i : Fin (m + 1), hs i) * liftPoly f ^ ((sumFinOp Ps).order - 2)
  | 0, Ps, hs, _, hevals => by
    change (Ps 0).evalShift f 1 1 = (∑ i : Fin 1, hs i) * liftPoly f ^ ((Ps 0).order - 2)
    rw [Fin.sum_univ_one]
    exact hevals 0
  | m + 1, Ps, hs, hords, hevals => by
    have ih := sumFinOp_evalShift_uniform f (fun i => Ps i.succ) (fun i => hs i.succ)
      (fun i => hords i.succ) (fun i => hevals i.succ)
    have hord0 : 2 ≤ (Ps 0).order := hords 0
    have hordS : 2 ≤ (sumFinOp (fun i => Ps i.succ)).order :=
      sumFinOp_order_ge (fun i => Ps i.succ) 2 (fun i => hords i.succ)
    change (DiffOp.add (Ps 0) (sumFinOp (fun i => Ps i.succ))).evalShift f 1 1 =
      (∑ i : Fin (m + 2), hs i) * liftPoly f ^ ((DiffOp.add (Ps 0) (sumFinOp (fun i => Ps i.succ))).order - 2)
    rw [Fin.sum_univ_succ]
    simp only [DiffOp.evalShift, DiffOp.order]
    rw [hevals 0, ih, mul_assoc, mul_assoc, ← pow_add, ← pow_add]
    have h1 : (Ps 0).order - 2 + (max (Ps 0).order (sumFinOp (fun i => Ps i.succ)).order - (Ps 0).order) =
        max (Ps 0).order (sumFinOp (fun i => Ps i.succ)).order - 2 := by omega
    have h2 : (sumFinOp (fun i => Ps i.succ)).order - 2 +
        (max (Ps 0).order (sumFinOp (fun i => Ps i.succ)).order - (sumFinOp (fun i => Ps i.succ)).order) =
        max (Ps 0).order (sumFinOp (fun i => Ps i.succ)).order - 2 := by omega
    rw [h1, h2, add_mul]

/-! ### Section 5: Jacobian Ideal Base Case & Part 4 (Smooth Hypersurface) -/

private lemma strongActs_jacobian {K : Type*} [CommRing K] {n : ℕ} (hn : 0 < n)
    (f h : MvPolynomial (Fin n) K) (hh : InJacobianIdeal f h) :
    ∃ P : DiffOp K n, P.order = 1 ∧
      StrongActs f P (MvPolynomial.C (Polynomial.X + 1) * liftPoly h) := by
  rcases hh with ⟨g, rfl⟩
  cases n with
  | zero => exact absurd hn (lt_irrefl 0)
  | succ m =>
    let Ps : Fin (m + 1) → DiffOp K (m + 1) :=
      fun i => DiffOp.comp (DiffOp.mul (liftPoly (g i))) (DiffOp.deriv i)
    have hord_i : ∀ i : Fin (m + 1), (Ps i).order = 1 := fun _ => rfl
    have hord_sum : (sumFinOp Ps).order = 1 := by
      have aux : ∀ {k : ℕ} (Qs : Fin (k + 1) → DiffOp K (m + 1)),
          (∀ i, (Qs i).order = 1) → (sumFinOp Qs).order = 1 := by
        intro k Qs hQ
        induction k with
        | zero => exact hQ 0
        | succ k' ih =>
          simp only [sumFinOp, DiffOp.order, hQ 0, ih (fun i => Qs i.succ) (fun i => hQ i.succ), max_self]
      exact aux Ps hord_i
    have hacts_i : ∀ i : Fin (m + 1),
        StrongActs f (Ps i) (MvPolynomial.C (Polynomial.X + 1) * liftPoly (g i * MvPolynomial.pderiv i f)) := by
      intro i
      refine ⟨by simp [Ps, DiffOp.order], ?_⟩
      simp only [Ps, DiffOp.evalShift, DiffOp.order, zero_add, Nat.sub_self, pow_zero, mul_one,
        MvPolynomial.pderiv_one, zero_mul, zero_add, mul_one, liftPoly_mul]
      ring
    have hsum := strongActs_sumFinOp Ps _ hacts_i
    rw [← Finset.mul_sum, ← liftPoly_sum] at hsum
    exact ⟨sumFinOp Ps, hord_sum, hsum⟩

private lemma part4_smooth {K : Type*} [Field K] [CharZero K] {n : ℕ}
    (f : MvPolynomial (Fin n) K) (h1 : InJacobianIdeal f 1) :
    ∃ P : DiffOp K n, P.order ≤ 1 ∧ SatisfiesBS f P (Polynomial.X + 1) := by
  cases n with
  | zero =>
    rcases h1 with ⟨g, hg⟩
    simp only [Finset.univ_eq_empty, Finset.sum_empty] at hg
    have h01 : (1 : MvPolynomial (Fin 0) K) ≠ 0 := one_ne_zero
    exact absurd hg h01
  | succ m =>
    rcases strongActs_jacobian (Nat.zero_lt_succ m) f 1 h1 with ⟨P, hord, hacts⟩
    rw [liftPoly_one, mul_one] at hacts
    exact ⟨P, le_of_eq hord, strongActs_satisfiesBS hacts⟩

/-! ### Section 6: Part 2 — General Quasi-Homogeneous Constructive Algorithm -/

private lemma dual_euler_step {K : Type*} [CommRing K] {n : ℕ}
    (w : Fin n → ℕ) (d ℓ : ℕ)
    (f h : MvPolynomial (Fin n) K)
    (hf : IsWeightedHomog w d f) (hh : IsWeightedHomog w ℓ h)
    (b : Polynomial K) :
    (∑ i : Fin n,
        MvPolynomial.C (Polynomial.C (w i : K)) *
          (DiffOp.deriv i).evalShift f 0 (MvPolynomial.C b * liftPoly (MvPolynomial.X i * h))) =
      MvPolynomial.C (b * (Polynomial.C (d : K) * Polynomial.X +
        Polynomial.C ((((∑ i : Fin n, w i) + ℓ : ℕ) : K)))) *
        liftPoly h * liftPoly f := by
  have hterm : ∀ i : Fin n,
      MvPolynomial.C (Polynomial.C (w i : K)) *
        (DiffOp.deriv i).evalShift f 0 (MvPolynomial.C b * liftPoly (MvPolynomial.X i * h)) =
      MvPolynomial.C b * liftPoly f *
        (MvPolynomial.C (Polynomial.C (w i : K)) * liftPoly h +
          liftPoly (MvPolynomial.C (w i : K) * MvPolynomial.X i * MvPolynomial.pderiv i h)) +
      MvPolynomial.C (b * Polynomial.X) * liftPoly h *
        liftPoly (MvPolynomial.C (w i : K) * MvPolynomial.X i * MvPolynomial.pderiv i f) := by
    intro i
    simp only [DiffOp.evalShift, add_zero, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_C,
      zero_mul, zero_add, pderiv_liftPoly, liftPoly_mul, liftPoly_X, liftPoly_C,
      MvPolynomial.pderiv_X, Pi.single_eq_same, one_mul, map_mul]
    ring
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib,
    ← Finset.sum_mul, ← liftPoly_sum, ← liftPoly_sum, euler_identity w ℓ h hh,
    euler_identity w d f hf, liftPoly_mul, liftPoly_mul, liftPoly_C, liftPoly_C]
  have hsumw : (∑ i : Fin n, (MvPolynomial.C (Polynomial.C (w i : K)) : MvPolynomial (Fin n) (Polynomial K))) =
      MvPolynomial.C (Polynomial.C ((∑ i : Fin n, w i : ℕ) : K)) := by
    simp [Nat.cast_sum, map_sum]
  rw [hsumw]
  simp only [Nat.cast_add, map_add, map_mul]
  ring

private noncomputable def bsTail {K : Type*} [Field K] {n : ℕ}
    (w : Fin n → ℕ) (d : ℕ) (W : Finset ℕ) (ℓ : ℕ) : Polynomial K :=
  (Polynomial.X + 1) *
    ∏ j ∈ W.filter (fun j => ℓ ≤ j),
      (Polynomial.X + Polynomial.C ((((∑ i : Fin n, w i) + j : ℕ) : K) / (d : K)))

private lemma bsTail_zero {K : Type*} [Field K] {n : ℕ}
    (w : Fin n → ℕ) (d : ℕ) (W : Finset ℕ) :
    bsTail (K := K) w d W 0 = bsPolyOfWeights w d W := by
  unfold bsTail bsPolyOfWeights
  have hfilt : W.filter (fun j => 0 ≤ j) = W := by
    ext j
    simp
  rw [hfilt]

private lemma bsTail_split_gt {K : Type*} [Field K] {n : ℕ}
    (w : Fin n → ℕ) (d : ℕ) (W : Finset ℕ) (ℓ₁ ℓ₂ : ℕ) (hle : ℓ₁ ≤ ℓ₂) :
    ∃ q : Polynomial K, bsTail (K := K) w d W ℓ₁ = q * bsTail (K := K) w d W ℓ₂ := by
  unfold bsTail
  have hsub : W.filter (fun j => ℓ₂ ≤ j) ⊆ W.filter (fun j => ℓ₁ ≤ j) := by
    intro j hj
    simp only [Finset.mem_filter] at hj ⊢
    exact ⟨hj.1, le_trans hle hj.2⟩
  refine ⟨∏ j ∈ (W.filter (fun j => ℓ₁ ≤ j)) \ (W.filter (fun j => ℓ₂ ≤ j)),
    (Polynomial.X + Polynomial.C ((((∑ i : Fin n, w i) + j : ℕ) : K) / (d : K))), ?_⟩
  rw [← Finset.prod_sdiff hsub]
  ring

private lemma bsTail_insert_self {K : Type*} [Field K] {n : ℕ}
    (w : Fin n → ℕ) (d : ℕ) (W : Finset ℕ) (ℓ : ℕ) (hmem : ℓ ∈ W) :
    bsTail (K := K) w d W ℓ =
      (Polynomial.X + Polynomial.C ((((∑ i : Fin n, w i) + ℓ : ℕ) : K) / (d : K))) *
        bsTail (K := K) w d W (ℓ + 1) := by
  unfold bsTail
  have hfilt : W.filter (fun j => ℓ ≤ j) = insert ℓ (W.filter (fun j => ℓ + 1 ≤ j)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨hjW, hjle⟩
      by_cases hjeq : j = ℓ
      · left; exact hjeq
      · right; exact ⟨hjW, by omega⟩
    · rintro (rfl | ⟨hjW, hjle⟩)
      · exact ⟨hmem, le_rfl⟩
      · exact ⟨hjW, by omega⟩
  have hnot : ℓ ∉ W.filter (fun j => ℓ + 1 ≤ j) := by
    simp
  rw [hfilt, Finset.prod_insert hnot]
  ring

private lemma quasi_homog_induction {K : Type*} [Field K] [CharZero K] {n : ℕ} (hn : 0 < n)
    (w : Fin n → ℕ) (hw : ∀ i, 0 < w i) (d : ℕ) (hd : 0 < d)
    (f : MvPolynomial (Fin n) K) (hf : IsWeightedHomog w d f)
    (W : Finset ℕ)
    (hW : ∀ ℓ h, ℓ ∉ W → IsWeightedHomog w ℓ h → InJacobianIdeal f h)
    (M : ℕ) (hM : ∀ j ∈ W, j < M) :
    ∀ (k : ℕ) (ℓ : ℕ) (h : MvPolynomial (Fin n) K),
      M - ℓ ≤ k → IsWeightedHomog w ℓ h →
      ∃ P : DiffOp K n, StrongActs f P (MvPolynomial.C (bsTail (K := K) w d W ℓ) * liftPoly h) := by
  intro k
  induction k with
  | zero =>
    intro ℓ h hle hh
    have hnot : ℓ ∉ W := by
      intro hmem
      have := hM ℓ hmem
      omega
    rcases strongActs_jacobian hn f h (hW ℓ h hnot hh) with ⟨P, _, hP⟩
    have hfilt : W.filter (fun j => ℓ ≤ j) = ∅ := by
      ext j
      simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro hjW
      have := hM j hjW
      omega
    have hbs : bsTail (K := K) w d W ℓ = Polynomial.X + 1 := by
      unfold bsTail
      rw [hfilt, Finset.prod_empty, mul_one]
    rw [hbs]
    exact ⟨P, hP⟩
  | succ k ih =>
    intro ℓ h hle hh
    by_cases hmem : ℓ ∈ W
    · cases n with
      | zero => exact absurd hn (lt_irrefl 0)
      | succ m =>
        have hstep_i : ∀ i : Fin (m + 1),
            ∃ P_i : DiffOp K (m + 1),
              StrongActs f P_i (MvPolynomial.C (bsTail (K := K) w d W (ℓ + 1)) *
                liftPoly (MvPolynomial.X i * h)) := by
          intro i
          have hwi : 0 < w i := hw i
          have hle_i : M - (ℓ + w i) ≤ k := by omega
          have hh_i : IsWeightedHomog w (ℓ + w i) (MvPolynomial.X i * h) :=
            isWeightedHomog_X_mul w ℓ i h hh
          rcases ih (ℓ + w i) (MvPolynomial.X i * h) hle_i hh_i with ⟨P_i, hP_i⟩
          rcases bsTail_split_gt (K := K) w d W (ℓ + 1) (ℓ + w i) (by omega) with ⟨q, hq⟩
          refine ⟨DiffOp.comp (DiffOp.mul (MvPolynomial.C q)) P_i, ?_⟩
          have hmul := strongActs_mul_left (MvPolynomial.C q) hP_i
          rw [← mul_assoc, ← map_mul, ← hq] at hmul
          exact hmul
        choose Ps hPs using hstep_i
        let Qs : Fin (m + 1) → DiffOp K (m + 1) :=
          fun i => DiffOp.comp (DiffOp.mul (MvPolynomial.C (Polynomial.C (w i : K))))
            (DiffOp.comp (DiffOp.deriv i) (Ps i))
        have hQord : ∀ i : Fin (m + 1), 2 ≤ (Qs i).order := by
          intro i
          have h1 := (hPs i).1
          simp only [Qs, DiffOp.order]
          omega
        have hQeval : ∀ i : Fin (m + 1),
            (Qs i).evalShift f 1 1 =
              (MvPolynomial.C (Polynomial.C (w i : K)) *
                (DiffOp.deriv i).evalShift f 0
                  (MvPolynomial.C (bsTail (K := K) w d W (ℓ + 1)) * liftPoly (MvPolynomial.X i * h))) *
              liftPoly f ^ ((Qs i).order - 2) := by
          intro i
          rcases hPs i with ⟨hord_i, heval_i⟩
          change MvPolynomial.C (Polynomial.C (w i : K)) *
              (DiffOp.deriv i).evalShift f (1 - ((Ps i).order : Polynomial K)) ((Ps i).evalShift f 1 1) =
            MvPolynomial.C (Polynomial.C (w i : K)) *
              (DiffOp.deriv i).evalShift f 0 (MvPolynomial.C (bsTail (K := K) w d W (ℓ + 1)) * liftPoly (MvPolynomial.X i * h)) *
              liftPoly f ^ (0 + (1 + (Ps i).order) - 2)
          rw [heval_i, evalShift_mul_pow]
          have hzero : (1 : Polynomial K) - ((Ps i).order : Polynomial K) + (((Ps i).order - 1 : ℕ) : Polynomial K) = 0 := by
            have h1 : (((Ps i).order - 1 : ℕ) : Polynomial K) + 1 = ((Ps i).order : Polynomial K) := by
              exact_mod_cast Nat.sub_add_cancel hord_i
            rw [← h1]
            ring
          rw [hzero]
          have hexp : 0 + (1 + (Ps i).order) - 2 = (Ps i).order - 1 := by omega
          rw [hexp, mul_assoc]
        let Q := sumFinOp Qs
        have hQ_ge2 : 2 ≤ Q.order := sumFinOp_order_ge Qs 2 hQord
        have hQ_eval := sumFinOp_evalShift_uniform f Qs _ hQord hQeval
        rw [dual_euler_step w d ℓ f h hf hh (bsTail (K := K) w d W (ℓ + 1))] at hQ_eval
        have hQ_strong : StrongActs f Q
            (MvPolynomial.C (bsTail (K := K) w d W (ℓ + 1) *
              (Polynomial.C (d : K) * Polynomial.X +
                Polynomial.C ((((∑ i : Fin (m + 1), w i) + ℓ : ℕ) : K)))) * liftPoly h) := by
          refine ⟨by omega, ?_⟩
          rw [hQ_eval, mul_assoc, mul_assoc, ← pow_succ']
          have hexp : Q.order - 2 + 1 = Q.order - 1 := by omega
          rw [hexp, ← mul_assoc]
        have hd_ne : (d : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd)
        let P := DiffOp.comp (DiffOp.mul (MvPolynomial.C (Polynomial.C (d : K)⁻¹))) Q
        refine ⟨P, ?_⟩
        have hP := strongActs_mul_left (MvPolynomial.C (Polynomial.C (d : K)⁻¹)) hQ_strong
        rw [← mul_assoc, ← map_mul] at hP
        have hpoly : Polynomial.C (d : K)⁻¹ *
            (bsTail (K := K) w d W (ℓ + 1) *
              (Polynomial.C (d : K) * Polynomial.X +
                Polynomial.C ((((∑ i : Fin (m + 1), w i) + ℓ : ℕ) : K)))) =
            bsTail (K := K) w d W ℓ := by
          rw [bsTail_insert_self (K := K) w d W ℓ hmem]
          have h1 : Polynomial.C (d : K)⁻¹ * Polynomial.C (d : K) = 1 := by
            rw [← map_mul, inv_mul_cancel₀ hd_ne, map_one]
          have h2 : Polynomial.C (d : K)⁻¹ * Polynomial.C ((((∑ i : Fin (m + 1), w i) + ℓ : ℕ) : K)) =
              Polynomial.C ((((∑ i : Fin (m + 1), w i) + ℓ : ℕ) : K) / (d : K)) := by
            rw [← map_mul, div_eq_inv_mul]
          calc Polynomial.C (d : K)⁻¹ * (bsTail (K := K) w d W (ℓ + 1) *
                (Polynomial.C (d : K) * Polynomial.X +
                  Polynomial.C ((((∑ i : Fin (m + 1), w i) + ℓ : ℕ) : K))))
              = (Polynomial.C (d : K)⁻¹ * Polynomial.C (d : K) * Polynomial.X +
                  Polynomial.C (d : K)⁻¹ * Polynomial.C ((((∑ i : Fin (m + 1), w i) + ℓ : ℕ) : K))) *
                bsTail (K := K) w d W (ℓ + 1) := by ring
            _ = (Polynomial.X + Polynomial.C ((((∑ i : Fin (m + 1), w i) + ℓ : ℕ) : K) / (d : K))) *
                bsTail (K := K) w d W (ℓ + 1) := by rw [h1, one_mul, h2]
        rw [hpoly] at hP
        exact hP
    · rcases strongActs_jacobian hn f h (hW ℓ h hmem hh) with ⟨P, _, hP⟩
      let q := ∏ j ∈ W.filter (fun j => ℓ ≤ j),
        (Polynomial.X + Polynomial.C ((((∑ i : Fin n, w i) + j : ℕ) : K) / (d : K)))
      refine ⟨DiffOp.comp (DiffOp.mul (MvPolynomial.C q)) P, ?_⟩
      have hmul := strongActs_mul_left (MvPolynomial.C q) hP
      rw [← mul_assoc, ← map_mul] at hmul
      have hcomm : q * (Polynomial.X + 1) = bsTail (K := K) w d W ℓ := by
        unfold bsTail
        ring
      rw [hcomm] at hmul
      exact hmul

private lemma part2_quasi_homog {K : Type*} [Field K] [CharZero K] {n : ℕ} (hn : 0 < n)
    (w : Fin n → ℕ) (hw : ∀ i, 0 < w i) (d : ℕ) (hd : 0 < d)
    (f : MvPolynomial (Fin n) K) (hf : IsWeightedHomog w d f)
    (W : Finset ℕ)
    (hW : ∀ ℓ h, ℓ ∉ W → IsWeightedHomog w ℓ h → InJacobianIdeal f h) :
    ∃ P : DiffOp K n, SatisfiesBS f P (bsPolyOfWeights w d W) := by
  let M : ℕ := (W.sup id) + 1
  have hM : ∀ j ∈ W, j < M := by
    intro j hj
    have hle : j ≤ W.sup id := Finset.le_sup (f := id) hj
    omega
  rcases quasi_homog_induction hn w hw d hd f hf W hW M hM M 0 1 (by omega)
      (isWeightedHomog_one w) with ⟨P, hP⟩
  rw [bsTail_zero, liftPoly_one, mul_one] at hP
  exact ⟨P, strongActs_satisfiesBS hP⟩

/-! ### Section 7: Part 3 — Brieskorn–Pham Diagonal Quasi-Homogeneous Polynomials -/

private lemma brieskornPham_weighted_homog {K : Type*} [CommRing K] {n : ℕ}
    (c : Fin n → K) (a : Fin n → ℕ) :
    let d := ∏ i : Fin n, a i
    let w : Fin n → ℕ := fun i => d / a i
    IsWeightedHomog w d (brieskornPham c a) := by
  intro d w m hm
  unfold brieskornPham at hm
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_sum] at hm
  have hex : ∃ i ∈ (Finset.univ : Finset (Fin n)),
      MvPolynomial.coeff m (MvPolynomial.C (c i) * MvPolynomial.X i ^ a i) ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hm (Finset.sum_eq_zero hall)
  rcases hex with ⟨i, _, hne⟩
  have hmon : MvPolynomial.C (c i) * (MvPolynomial.X i : MvPolynomial (Fin n) K) ^ a i =
      MvPolynomial.monomial (Finsupp.single i (a i)) (c i) := by
    rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.C_mul_monomial, mul_one]
  rw [hmon, MvPolynomial.coeff_monomial] at hne
  have hm_eq : Finsupp.single i (a i) = m := by
    by_contra hneq
    exact hne (if_neg hneq)
  subst hm_eq
  rw [Finset.sum_eq_single i]
  · simp only [Finsupp.single_eq_same]
    have hdvd : a i ∣ d := Finset.dvd_prod_of_mem a (Finset.mem_univ i)
    exact Nat.div_mul_cancel hdvd
  · intro j _ hji
    simp [Finsupp.single_eq_of_ne hji]
  · intro hi; exact absurd (Finset.mem_univ i) hi

private lemma pderiv_brieskornPham {K : Type*} [CommRing K] {n : ℕ}
    (c : Fin n → K) (a : Fin n → ℕ) (i : Fin n) :
    MvPolynomial.pderiv i (brieskornPham c a) =
      MvPolynomial.C (c i * (a i : K)) * MvPolynomial.X i ^ (a i - 1) := by
  unfold brieskornPham
  rw [map_sum, Finset.sum_eq_single i]
  · rw [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_C, zero_mul, zero_add,
      pderiv_pow_nat, MvPolynomial.pderiv_X, Pi.single_eq_same, mul_one, map_mul,
      ← map_natCast MvPolynomial.C (a i)]
    ring
  · intro j _ hji
    rw [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_C, zero_mul, zero_add,
      pderiv_pow_nat, MvPolynomial.pderiv_X, Pi.single_eq_of_ne hji, mul_zero, mul_zero]
  · intro hi; exact absurd (Finset.mem_univ i) hi

private lemma inJacobianIdeal_add {K : Type*} [CommRing K] {n : ℕ}
    {f h₁ h₂ : MvPolynomial (Fin n) K}
    (H₁ : InJacobianIdeal f h₁) (H₂ : InJacobianIdeal f h₂) :
    InJacobianIdeal f (h₁ + h₂) := by
  rcases H₁ with ⟨g₁, rfl⟩
  rcases H₂ with ⟨g₂, rfl⟩
  refine ⟨fun i => g₁ i + g₂ i, ?_⟩
  simp_rw [add_mul, Finset.sum_add_distrib]

private lemma inJacobianIdeal_zero {K : Type*} [CommRing K] {n : ℕ}
    (f : MvPolynomial (Fin n) K) :
    InJacobianIdeal f 0 :=
  ⟨fun _ => 0, by simp⟩

private lemma inJacobianIdeal_sum {K : Type*} [CommRing K] {n : ℕ} {ι : Type*}
    (f : MvPolynomial (Fin n) K) (s : Finset ι) (hs : ι → MvPolynomial (Fin n) K)
    (hAll : ∀ x ∈ s, InJacobianIdeal f (hs x)) :
    InJacobianIdeal f (∑ x ∈ s, hs x) := by
  induction s using Finset.cons_induction with
  | empty => simpa using inJacobianIdeal_zero f
  | cons a s ha ih =>
    rw [Finset.sum_cons]
    exact inJacobianIdeal_add (hAll a (Finset.mem_cons_self a s))
      (ih (fun x hx => hAll x (Finset.mem_cons_of_mem hx)))

private lemma part3_brieskornPham {K : Type*} [Field K] [CharZero K] {n : ℕ} (hn : 0 < n)
    (c : Fin n → K) (hc : ∀ i, c i ≠ 0)
    (a : Fin n → ℕ) (ha : ∀ i, 2 ≤ a i) :
    let d := ∏ i : Fin n, a i
    let w : Fin n → ℕ := fun i => d / a i
    ∃ P : DiffOp K n,
      SatisfiesBS (brieskornPham c a) P (bsPolyOfWeights w d (brieskornWeights w a)) := by
  intro d w
  have ha_pos : ∀ i, 0 < a i := fun i => by have := ha i; omega
  have hd_pos : 0 < d := Finset.prod_pos (fun i _ => ha_pos i)
  have hw_pos : ∀ i, 0 < w i := by
    intro i
    have hdvd : a i ∣ d := Finset.dvd_prod_of_mem a (Finset.mem_univ i)
    have hmul : w i * a i = d := Nat.div_mul_cancel hdvd
    by_contra h0
    have hw0 : w i = 0 := by omega
    rw [hw0, zero_mul] at hmul
    omega
  have hf : IsWeightedHomog w d (brieskornPham c a) := brieskornPham_weighted_homog c a
  have hW : ∀ ℓ h, ℓ ∉ brieskornWeights w a → IsWeightedHomog w ℓ h →
      InJacobianIdeal (brieskornPham c a) h := by
    intro ℓ h hnot hh
    rw [h.as_sum]
    apply inJacobianIdeal_sum
    intro m hm
    have hex : ∃ i : Fin n, a i - 1 ≤ m i := by
      by_contra hall
      push Not at hall
      apply hnot
      unfold brieskornWeights
      rw [Finset.mem_image]
      refine ⟨fun i => m i, ?_, ?_⟩
      · rw [Fintype.mem_piFinset]
        intro i
        rw [Finset.mem_range]
        exact hall i
      · exact hh m hm
    rcases hex with ⟨i, hmi⟩
    have hca_ne : c i * (a i : K) ≠ 0 :=
      mul_ne_zero (hc i) (Nat.cast_ne_zero.mpr (Nat.ne_of_gt (ha_pos i)))
    let g : Fin n → MvPolynomial (Fin n) K :=
      fun j => if j = i then
        MvPolynomial.monomial (m - Finsupp.single i (a i - 1))
          (MvPolynomial.coeff m h * (c i * (a i : K))⁻¹)
      else 0
    refine ⟨g, ?_⟩
    rw [Finset.sum_eq_single i]
    · simp only [g, ↓reduceIte, pderiv_brieskornPham]
      rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.C_mul_monomial, mul_one,
        MvPolynomial.monomial_mul]
      have hsub : m - Finsupp.single i (a i - 1) + Finsupp.single i (a i - 1) = m := by
        ext j
        by_cases hji : j = i
        · subst hji; simp [Finsupp.single_eq_same]; omega
        · simp [Finsupp.single_eq_of_ne hji]
      rw [hsub, mul_assoc, inv_mul_cancel₀ hca_ne, mul_one]
    · intro j _ hji
      simp [g, hji]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  exact part2_quasi_homog hn w hw_pos d hd_pos (brieskornPham c a) hf (brieskornWeights w a) hW

end OMA.P_mo_319797

theorem OMA.solution : type_of% @OMA.S_mo_319797.main :=
  ⟨fun f => ⟨OMA.P_mo_319797.evalShift_mul_pow f, OMA.P_mo_319797.weyl_commutator f⟩,
   fun hn w hw d hd f hf W hW => OMA.P_mo_319797.part2_quasi_homog hn w hw d hd f hf W hW,
   fun hn c hc a ha => OMA.P_mo_319797.part3_brieskornPham hn c hc a ha,
   fun f h1 => OMA.P_mo_319797.part4_smooth f h1⟩
