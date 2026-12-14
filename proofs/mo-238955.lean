import OMAStatements.S_mo_238955
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Polynomial.Roots

/-!
# Proof of MathOverflow 238955: Intersecting a Weyl Algebra Left Ideal with `k[theta_1, ..., theta_n]`

We prove all three parts of the Weyl algebra elimination theorem:
1. Weyl and Euler commutation relations in `WeylAlg n`, diagonal action of `evalEuler` on
   monomials, and injectivity of `evalEuler : MvPolynomial (Fin n) Q -> WeylAlg n`.
2. Centrality of `elimS i - elimIncl (wTheta i)`, Ore-shift relations in `ElimAlg n`, and
   the universal elimination theorem `evalEuler f ∈ I <-> evalElimS f ∈ elimIdeal I` via the
   constant-term ring homomorphism `evZero : ElimAlg n ->+* WeylAlg n`.
3. Exact `n = 1` falling/rising factorial identities and the explicit generator formula for
   `D_1 * (x^m * evalEuler f) ∩ Q[theta]` via the Weyl normal form span.
-/

namespace OMA.P_mo_238955

open OMA.S_mo_238955

/-! ## Section 1: Weyl & Euler Commutation Relations and Faithfulness -/

private lemma weyl_ext {n : ℕ} {P Q : WeylAlg n}
    (h : ∀ p : MvPolynomial (Fin n) ℚ, (P : Module.End ℚ (MvPolynomial (Fin n) ℚ)) p =
      (Q : Module.End ℚ (MvPolynomial (Fin n) ℚ)) p) : P = Q :=
  Subtype.ext (LinearMap.ext h)

private lemma wX_apply {n : ℕ} (i : Fin n) (p : MvPolynomial (Fin n) ℚ) :
    (wX i : Module.End ℚ (MvPolynomial (Fin n) ℚ)) p = MvPolynomial.X i * p := rfl

private lemma wD_apply {n : ℕ} (i : Fin n) (p : MvPolynomial (Fin n) ℚ) :
    (wD i : Module.End ℚ (MvPolynomial (Fin n) ℚ)) p = MvPolynomial.pderiv i p := rfl

private lemma wTheta_apply {n : ℕ} (i : Fin n) (p : MvPolynomial (Fin n) ℚ) :
    (wTheta i : Module.End ℚ (MvPolynomial (Fin n) ℚ)) p =
      MvPolynomial.X i * MvPolynomial.pderiv i p := rfl

private lemma wScalar_apply {n : ℕ} (c : ℚ) (p : MvPolynomial (Fin n) ℚ) :
    ((wScalar (n := n) c : WeylAlg n) : Module.End ℚ (MvPolynomial (Fin n) ℚ)) p = c • p := rfl

private lemma pderiv_monomial_eq {n : ℕ} (i : Fin n) (α : Fin n →₀ ℕ) (c : ℚ) :
    MvPolynomial.pderiv i (MvPolynomial.monomial α c) =
      MvPolynomial.monomial (α - Finsupp.single i 1) (c * (α i : ℚ)) :=
  MvPolynomial.pderiv_monomial

private lemma wTheta_monomial {n : ℕ} (i : Fin n) (α : Fin n →₀ ℕ) (c : ℚ) :
    (wTheta i : Module.End ℚ (MvPolynomial (Fin n) ℚ)) (MvPolynomial.monomial α c) =
      (α i : ℚ) • MvPolynomial.monomial α c := by
  rw [wTheta_apply, pderiv_monomial_eq]
  by_cases h : α i = 0
  · simp [h]
  · rw [MvPolynomial.X, MvPolynomial.monomial_mul, one_mul, MvPolynomial.smul_monomial,
      smul_eq_mul, mul_comm (α i : ℚ) c]
    refine congrArg (fun β => MvPolynomial.monomial β (c * (α i : ℚ))) ?_
    refine Finsupp.ext fun j => ?_
    simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
    by_cases hj : i = j
    · subst hj
      simp only [↓reduceIte]
      omega
    · simp [hj]

private lemma wD_wX_comm {n : ℕ} (i j : Fin n) :
    wD i * wX j - wX j * wD i = (if i = j then 1 else 0) := by
  apply weyl_ext
  intro p
  change MvPolynomial.pderiv i (MvPolynomial.X j * p) -
      MvPolynomial.X j * MvPolynomial.pderiv i p = _
  rw [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X]
  by_cases h : i = j
  · subst h
    simp [Pi.single_eq_same]
  · simp [h]

private lemma wX_comm {n : ℕ} (i j : Fin n) : wX i * wX j = wX j * wX i := by
  apply weyl_ext
  intro p
  change MvPolynomial.X i * (MvPolynomial.X j * p) = MvPolynomial.X j * (MvPolynomial.X i * p)
  rw [mul_left_comm]

private lemma wD_comm {n : ℕ} (i j : Fin n) : wD i * wD j = wD j * wD i := by
  apply weyl_ext
  intro p
  change MvPolynomial.pderiv i (MvPolynomial.pderiv j p) =
    MvPolynomial.pderiv j (MvPolynomial.pderiv i p)
  refine MvPolynomial.induction_on' p (fun α c => ?_) (fun p₁ p₂ h₁ h₂ => ?_)
  · rw [pderiv_monomial_eq, pderiv_monomial_eq, pderiv_monomial_eq, pderiv_monomial_eq]
    by_cases hij : i = j
    · subst hij; rfl
    · have h1 : (α - Finsupp.single j (1 : ℕ)) i = α i := by
        simp [Finsupp.tsub_apply, Ne.symm hij]
      have h2 : (α - Finsupp.single i (1 : ℕ)) j = α j := by
        simp [Finsupp.tsub_apply, hij]
      rw [h1, h2, mul_right_comm]
      refine congrArg (fun β => MvPolynomial.monomial β (c * (α i : ℚ) * (α j : ℚ))) ?_
      refine Finsupp.ext fun k => ?_
      simp only [Finsupp.tsub_apply, Finsupp.single_apply]
      omega
  · simp only [map_add, h₁, h₂]

private lemma wTheta_comm {n : ℕ} (i j : Fin n) :
    wTheta i * wTheta j = wTheta j * wTheta i := by
  apply weyl_ext
  intro p
  change (wTheta i : Module.End ℚ _) ((wTheta j : Module.End ℚ _) p) =
    (wTheta j : Module.End ℚ _) ((wTheta i : Module.End ℚ _) p)
  refine MvPolynomial.induction_on' p (fun α c => ?_) (fun p₁ p₂ h₁ h₂ => ?_)
  · rw [wTheta_monomial, map_smul, wTheta_monomial, map_smul, wTheta_monomial, smul_comm]
  · simp only [map_add, h₁, h₂]

private lemma wTheta_wX_comm {n : ℕ} (i j : Fin n) :
    wTheta i * wX j = wX j * (wTheta i + if i = j then 1 else 0) := by
  have hd : wD i * wX j = wX j * wD i + (if i = j then 1 else 0) :=
    (eq_add_of_sub_eq (wD_wX_comm i j)).trans (add_comm _ _)
  unfold wTheta
  calc wX i * wD i * wX j = wX i * (wD i * wX j) := by rw [mul_assoc]
    _ = wX i * (wX j * wD i + (if i = j then 1 else 0)) := by rw [hd]
    _ = (wX i * wX j) * wD i + wX i * (if i = j then 1 else 0) := by rw [mul_add, mul_assoc]
    _ = (wX j * wX i) * wD i + wX j * (if i = j then 1 else 0) := by
        rw [wX_comm i j]
        by_cases h : i = j
        · subst h; rfl
        · simp [h]
    _ = wX j * (wX i * wD i + if i = j then 1 else 0) := by rw [mul_add, mul_assoc]

private lemma wTheta_wD_comm {n : ℕ} (i j : Fin n) :
    wTheta i * wD j = wD j * (wTheta i - if i = j then 1 else 0) := by
  have hd : wD j * wX i = wX i * wD j + (if j = i then 1 else 0) :=
    (eq_add_of_sub_eq (wD_wX_comm j i)).trans (add_comm _ _)
  have hxw : wX i * wD j = wD j * wX i - (if i = j then 1 else 0) := by
    have hif : (if j = i then (1 : WeylAlg n) else 0) = if i = j then 1 else 0 := by
      by_cases h : i = j <;> simp [h, eq_comm]
    rw [hif] at hd
    exact (eq_sub_of_add_eq hd.symm)
  unfold wTheta
  calc wX i * wD i * wD j = wX i * (wD i * wD j) := by rw [mul_assoc]
    _ = wX i * (wD j * wD i) := by rw [wD_comm i j]
    _ = (wX i * wD j) * wD i := by rw [mul_assoc]
    _ = (wD j * wX i - (if i = j then 1 else 0)) * wD i := by rw [hxw]
    _ = wD j * (wX i * wD i) - (if i = j then 1 else 0) * wD i := by rw [sub_mul, mul_assoc]
    _ = wD j * (wX i * wD i - if i = j then 1 else 0) := by
        rw [mul_sub]
        by_cases h : i = j
        · subst h; simp
        · simp [h]

private lemma wTheta_pow_monomial {n : ℕ} (i : Fin n) (k : ℕ) (α : Fin n →₀ ℕ) (c : ℚ) :
    ((wTheta i ^ k : WeylAlg n) : Module.End ℚ (MvPolynomial (Fin n) ℚ))
      (MvPolynomial.monomial α c) = ((α i : ℚ) ^ k) • MvPolynomial.monomial α c := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ']
    change (wTheta i : Module.End ℚ _)
      (((wTheta i ^ k : WeylAlg n) : Module.End ℚ _) (MvPolynomial.monomial α c)) = _
    rw [ih, map_smul, wTheta_monomial, smul_smul, mul_comm, pow_succ']

private lemma list_prod_wTheta_monomial {n : ℕ} (β α : Fin n →₀ ℕ) (c : ℚ) :
    (((List.ofFn fun i : Fin n => wTheta i ^ β i).prod : WeylAlg n) :
      Module.End ℚ (MvPolynomial (Fin n) ℚ)) (MvPolynomial.monomial α c) =
      (∏ i : Fin n, (α i : ℚ) ^ β i) • MvPolynomial.monomial α c := by
  have hgen : ∀ (l : List (Fin n)),
      (((l.map fun i : Fin n => wTheta i ^ β i).prod : WeylAlg n) :
        Module.End ℚ (MvPolynomial (Fin n) ℚ)) (MvPolynomial.monomial α c) =
      (l.map fun i : Fin n => (α i : ℚ) ^ β i).prod • MvPolynomial.monomial α c := by
    intro l
    induction l with
    | nil => simp
    | cons i tl ih =>
      simp only [List.map_cons, List.prod_cons]
      change ((wTheta i ^ β i : WeylAlg n) : Module.End ℚ _)
        ((((tl.map fun j => wTheta j ^ β j).prod : WeylAlg n) : Module.End ℚ _)
          (MvPolynomial.monomial α c)) = _
      rw [ih, map_smul, wTheta_pow_monomial, smul_smul, mul_comm]
  have hof : (List.ofFn fun i : Fin n => wTheta i ^ β i) =
      (List.finRange n).map fun i : Fin n => wTheta i ^ β i := by
    rw [← List.ofFn_eq_map]
  rw [hof, hgen (List.finRange n)]
  congr 1

private lemma evalEuler_monomial {n : ℕ} (f : MvPolynomial (Fin n) ℚ) (α : Fin n →₀ ℕ) (c : ℚ) :
    ((evalEuler f : WeylAlg n) : Module.End ℚ (MvPolynomial (Fin n) ℚ))
      (MvPolynomial.monomial α c) =
      (MvPolynomial.eval (fun i => (α i : ℚ)) f) • MvPolynomial.monomial α c := by
  unfold evalEuler
  have hsum_apply : ∀ (s : Finset (Fin n →₀ ℕ)) (g : (Fin n →₀ ℕ) → WeylAlg n)
      (p : MvPolynomial (Fin n) ℚ),
      ((∑ β ∈ s, g β : WeylAlg n) : Module.End ℚ (MvPolynomial (Fin n) ℚ)) p =
        ∑ β ∈ s, ((g β : WeylAlg n) : Module.End ℚ (MvPolynomial (Fin n) ℚ)) p := by
    intro s g p
    classical
    induction s using Finset.induction with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      change ((g a : WeylAlg n) : Module.End ℚ _) p +
          ((∑ β ∈ s, g β : WeylAlg n) : Module.End ℚ _) p = _
      rw [ih]
  rw [hsum_apply]
  have hterm : ∀ β ∈ f.support,
      ((wScalar (f.coeff β) * (List.ofFn fun i : Fin n => wTheta i ^ β i).prod : WeylAlg n) :
        Module.End ℚ (MvPolynomial (Fin n) ℚ)) (MvPolynomial.monomial α c) =
      (f.coeff β * ∏ i : Fin n, (α i : ℚ) ^ β i) • MvPolynomial.monomial α c := by
    intro β _
    change ((wScalar (f.coeff β) : WeylAlg n) : Module.End ℚ (MvPolynomial (Fin n) ℚ))
      ((((List.ofFn fun i : Fin n => wTheta i ^ β i).prod : WeylAlg n) : Module.End ℚ _)
        (MvPolynomial.monomial α c)) = _
    rw [list_prod_wTheta_monomial, wScalar_apply, smul_smul]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_smul]
  congr 1
  rw [MvPolynomial.eval_eq']

private lemma poly_eq_zero_of_eval_nat {p : Polynomial ℚ}
    (h : ∀ k : ℕ, p.eval (k : ℚ) = 0) : p = 0 := by
  by_contra hp
  have hsub : (Finset.range (p.natDegree + 1)).image (fun k : ℕ => (k : ℚ)) ⊆ p.roots.toFinset := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨k, _, rfl⟩
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hp]
    exact h k
  have hcard1 : ((Finset.range (p.natDegree + 1)).image (fun k : ℕ => (k : ℚ))).card =
      p.natDegree + 1 := by
    rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
  have hcard2 : p.roots.toFinset.card ≤ p.natDegree :=
    le_trans (Multiset.toFinset_card_le _) (Polynomial.card_roots' p)
  have hle : p.natDegree + 1 ≤ p.natDegree := by
    rw [← hcard1]
    exact le_trans (Finset.card_le_card hsub) hcard2
  omega

private lemma mvpoly_eq_zero_of_eval_nat :
    ∀ {n : ℕ} {f : MvPolynomial (Fin n) ℚ},
      (∀ α : Fin n → ℕ, MvPolynomial.eval (fun i => (α i : ℚ)) f = 0) → f = 0
  | 0, f, h => by
    have h0 := h (fun i => Fin.elim0 i)
    have hf : f = MvPolynomial.C (MvPolynomial.eval (fun i : Fin 0 => ((Fin.elim0 i : ℕ) : ℚ)) f) := by
      refine MvPolynomial.induction_on
        (motive := fun g => g = MvPolynomial.C (MvPolynomial.eval (fun i : Fin 0 => ((Fin.elim0 i : ℕ) : ℚ)) g))
        f (fun c => ?_) (fun p q hp hq => ?_) (fun _ i _ => Fin.elim0 i)
      · simp
      · rw [map_add, map_add, ← hp, ← hq]
    rw [hf, h0, map_zero]
  | n + 1, f, h => by
    let e := MvPolynomial.finSuccEquiv ℚ n
    suffices he : e f = 0 by
      exact e.injective (by simpa using he)
    refine Polynomial.ext fun d => ?_
    simp only [Polynomial.coeff_zero]
    apply mvpoly_eq_zero_of_eval_nat
    intro α'
    let p : Polynomial ℚ := (e f).map (MvPolynomial.eval (fun i : Fin n => (α' i : ℚ)))
    have hp_zero : p = 0 := by
      apply poly_eq_zero_of_eval_nat
      intro k
      have heval : p.eval (k : ℚ) =
          MvPolynomial.eval (Fin.cons (k : ℚ) (fun i => (α' i : ℚ))) f := by
        simpa [p, e] using (MvPolynomial.eval_eq_eval_mv_eval' (s := fun i => (α' i : ℚ))
          (y := (k : ℚ)) f).symm
      rw [heval]
      have hcons : Fin.cons (k : ℚ) (fun i : Fin n => (α' i : ℚ)) =
          fun j : Fin (n + 1) => ((Fin.cons (α := fun _ => ℕ) k α' j : ℕ) : ℚ) := by
        funext j
        refine Fin.cases ?_ (fun i => ?_) j <;> simp
      rw [hcons]
      exact h (Fin.cons k α')
    have hcoeff := congrArg (fun q : Polynomial ℚ => q.coeff d) hp_zero
    simpa [p, Polynomial.coeff_map] using hcoeff

private theorem evalEuler_injective (n : ℕ) : Function.Injective (evalEuler (n := n)) := by
  intro f g hfg
  apply sub_eq_zero.mp
  apply mvpoly_eq_zero_of_eval_nat
  intro α
  have h1 := congrArg (fun P : WeylAlg n =>
    MvPolynomial.coeff (Finsupp.equivFunOnFinite.symm α)
      ((P : Module.End ℚ (MvPolynomial (Fin n) ℚ))
        (MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm α) 1))) hfg
  rw [evalEuler_monomial, evalEuler_monomial] at h1
  simp only [MvPolynomial.smul_monomial, smul_eq_mul, mul_one, MvPolynomial.coeff_monomial,
    ↓reduceIte] at h1
  have hfun : (fun i : Fin n => ((Finsupp.equivFunOnFinite.symm α i : ℕ) : ℚ)) =
      fun i : Fin n => (α i : ℚ) := by
    funext i; simp
  rw [hfun] at h1
  rw [map_sub, h1, sub_self]

/-! ## Section 2: Ore-Shift Relations & Universal Elimination Theorem -/

private noncomputable def zGen {n : ℕ} (i : Fin n) : ElimAlg n :=
  MonoidAlgebra.single (Multiplicative.ofAdd (Finsupp.single i 1)) 1

private lemma elimS_sub_incl {n : ℕ} (i : Fin n) :
    elimS i - elimIncl (wTheta i) = zGen i := by
  unfold elimS elimIncl zGen
  rw [add_sub_cancel_left]

private lemma elimIncl_mul {n : ℕ} (P Q : WeylAlg n) :
    elimIncl P * elimIncl Q = elimIncl (P * Q) := by
  unfold elimIncl
  rw [MonoidAlgebra.single_mul_single, one_mul]

private lemma elimIncl_add {n : ℕ} (P Q : WeylAlg n) :
    elimIncl (P + Q) = elimIncl P + elimIncl Q := by
  unfold elimIncl
  rw [MonoidAlgebra.single_add]

private lemma elimIncl_sub {n : ℕ} (P Q : WeylAlg n) :
    elimIncl (P - Q) = elimIncl P - elimIncl Q := by
  unfold elimIncl
  rw [MonoidAlgebra.single_sub]

private lemma elimIncl_one {n : ℕ} : elimIncl (1 : WeylAlg n) = 1 := rfl

private lemma elimIncl_zero {n : ℕ} : elimIncl (0 : WeylAlg n) = 0 := by
  unfold elimIncl
  simp

private lemma single_one_central {n : ℕ} (m : Multiplicative (Fin n →₀ ℕ)) (R : ElimAlg n) :
    MonoidAlgebra.single m (1 : WeylAlg n) * R = R * MonoidAlgebra.single m 1 := by
  refine MonoidAlgebra.induction_linear R ?_ ?_ ?_
  · simp
  · intro f g hf hg
    rw [mul_add, add_mul, hf, hg]
  · intro m' c
    change MonoidAlgebra.single m (1 : WeylAlg n) * MonoidAlgebra.single m' c =
      MonoidAlgebra.single m' c * MonoidAlgebra.single m 1
    rw [MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single,
      one_mul, mul_one, mul_comm m m']

private lemma zGen_central {n : ℕ} (i : Fin n) (R : ElimAlg n) :
    zGen i * R = R * zGen i :=
  single_one_central _ R

private theorem elimS_relations (n : ℕ) (i j : Fin n) :
    elimS i * elimS j = elimS j * elimS i ∧
    elimS i * elimIncl (wX j) =
      elimIncl (wX j) * (elimS i + if i = j then 1 else 0) ∧
    elimS i * elimIncl (wD j) =
      elimIncl (wD j) * (elimS i - if i = j then 1 else 0) ∧
    (∀ R : ElimAlg n,
      (elimS i - elimIncl (wTheta i)) * R = R * (elimS i - elimIncl (wTheta i))) := by
  have hs : ∀ k : Fin n, elimS k = elimIncl (wTheta k) + zGen k := fun _ => rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hs i, hs j, add_mul, mul_add, mul_add, add_mul, mul_add, mul_add,
      elimIncl_mul, elimIncl_mul, wTheta_comm i j,
      zGen_central i (elimIncl (wTheta j)), zGen_central i (zGen j),
      zGen_central j (elimIncl (wTheta i))]
    rw [add_assoc (elimIncl (wTheta j * wTheta i)),
      add_left_comm (elimIncl (wTheta i) * zGen j), ← add_assoc]
  · rw [hs i, add_mul, elimIncl_mul, wTheta_wX_comm i j,
      zGen_central i (elimIncl (wX j))]
    have hif : elimIncl (if i = j then (1 : WeylAlg n) else 0) =
        if i = j then (1 : ElimAlg n) else 0 := by
      by_cases h : i = j <;> simp [h, elimIncl_one, elimIncl_zero]
    rw [mul_add, elimIncl_add, ← elimIncl_mul, ← elimIncl_mul, hif, mul_add, mul_add,
      add_assoc, add_comm (elimIncl (wX j) * (if i = j then 1 else 0)), ← add_assoc]
  · rw [hs i, add_mul, elimIncl_mul, wTheta_wD_comm i j,
      zGen_central i (elimIncl (wD j))]
    have hif : elimIncl (if i = j then (1 : WeylAlg n) else 0) =
        if i = j then (1 : ElimAlg n) else 0 := by
      by_cases h : i = j <;> simp [h, elimIncl_one, elimIncl_zero]
    rw [mul_sub, elimIncl_sub, ← elimIncl_mul, ← elimIncl_mul, hif, mul_sub, mul_add,
      sub_add_eq_add_sub]
  · intro R
    rw [elimS_sub_incl]
    exact zGen_central i R

private lemma elimAlg_sum_single {n : ℕ} (R : ElimAlg n) :
    R = ∑ m ∈ R.coeff.support, MonoidAlgebra.single m (R.coeff m) :=
  (MonoidAlgebra.sum_coeff_single R).symm

private noncomputable def evZero {n : ℕ} : ElimAlg n →+* WeylAlg n where
  toFun R := R.coeff 1
  map_one' := MonoidAlgebra.coeff_one_one
  map_mul' R S := by
    have hR := elimAlg_sum_single R
    have hS := elimAlg_sum_single S
    have hprod : R * S =
        ∑ a ∈ R.coeff.support, ∑ b ∈ S.coeff.support,
          MonoidAlgebra.single (a * b) (R.coeff a * S.coeff b) := by
      conv_lhs => rw [hR, hS]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [MonoidAlgebra.single_mul_single]
    rw [hprod]
    simp only [MonoidAlgebra.coeff_sum, Finsupp.coe_finsetSum, Finset.sum_apply,
      MonoidAlgebra.coeff_single, Finsupp.single_apply]
    have h1 : ∀ a ∈ R.coeff.support, ∀ b ∈ S.coeff.support,
        (if a * b = 1 then R.coeff a * S.coeff b else 0) =
          if a = 1 ∧ b = 1 then R.coeff 1 * S.coeff 1 else 0 := by
      intro a _ b _
      have hab : a * b = 1 ↔ a = 1 ∧ b = 1 := by
        constructor
        · intro h
          have hadd : Multiplicative.toAdd a + Multiplicative.toAdd b = 0 := by
            have := congrArg Multiplicative.toAdd h
            simpa using this
          have hpair := add_eq_zero.mp hadd
          exact ⟨by simpa using congrArg Multiplicative.ofAdd hpair.1,
                 by simpa using congrArg Multiplicative.ofAdd hpair.2⟩
        · rintro ⟨rfl, rfl⟩; exact one_mul 1
      by_cases h : a = 1 ∧ b = 1
      · rcases h with ⟨rfl, rfl⟩
        simp
      · have hne : a * b ≠ 1 := mt hab.mp h
        simp [h, hne]
    calc ∑ a ∈ R.coeff.support, ∑ b ∈ S.coeff.support,
            (if a * b = 1 then R.coeff a * S.coeff b else 0)
        = ∑ a ∈ R.coeff.support, ∑ b ∈ S.coeff.support,
            (if a = 1 ∧ b = 1 then R.coeff 1 * S.coeff 1 else 0) := by
          refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => h1 a ha b hb
      _ = R.coeff 1 * S.coeff 1 := by
          by_cases ha : (1 : Multiplicative (Fin n →₀ ℕ)) ∈ R.coeff.support
          · rw [Finset.sum_eq_single 1]
            · by_cases hb : (1 : Multiplicative (Fin n →₀ ℕ)) ∈ S.coeff.support
              · rw [Finset.sum_eq_single 1]
                · simp
                · intro b _ hb1; simp [hb1]
                · intro h; exact absurd hb h
              · have hS0 : S.coeff 1 = 0 := Finsupp.notMem_support_iff.mp hb
                rw [hS0, mul_zero]
                refine Finset.sum_eq_zero fun b hb' => ?_
                have hb1 : b ≠ 1 := fun h => hb (h ▸ hb')
                simp [hb1]
            · intro a _ ha1
              refine Finset.sum_eq_zero fun b _ => by simp [ha1]
            · intro h; exact absurd ha h
          · have hR0 : R.coeff 1 = 0 := Finsupp.notMem_support_iff.mp ha
            rw [hR0, zero_mul]
            refine Finset.sum_eq_zero fun a ha' => Finset.sum_eq_zero fun b _ => ?_
            have ha1 : a ≠ 1 := fun h => ha (h ▸ ha')
            simp [ha1]
  map_zero' := by simp
  map_add' R S := by simp

private lemma evZero_elimIncl {n : ℕ} (P : WeylAlg n) : evZero (elimIncl P) = P := by
  change (MonoidAlgebra.single (1 : Multiplicative (Fin n →₀ ℕ)) P).coeff 1 = P
  simp

private lemma evZero_zGen {n : ℕ} (i : Fin n) : evZero (zGen i) = 0 := by
  change (MonoidAlgebra.single (Multiplicative.ofAdd (Finsupp.single i 1)) (1 : WeylAlg n)).coeff 1 = 0
  rw [MonoidAlgebra.coeff_single, Finsupp.single_apply, if_neg]
  intro h
  have h1 : Finsupp.single i 1 = (0 : Fin n →₀ ℕ) := by
    have := congrArg Multiplicative.toAdd h
    simp at this
  have h2 := congrArg (fun g : Fin n →₀ ℕ => g i) h1
  simp at h2

private lemma evZero_elimS {n : ℕ} (i : Fin n) : evZero (elimS i) = wTheta i := by
  have hs : elimS i = elimIncl (wTheta i) + zGen i := rfl
  rw [hs, map_add, evZero_elimIncl, evZero_zGen, add_zero]

private lemma evZero_evalElimS {n : ℕ} (f : MvPolynomial (Fin n) ℚ) :
    evZero (evalElimS f) = evalEuler f := by
  unfold evalElimS evalEuler
  rw [map_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [map_mul, evZero_elimIncl]
  congr 1
  rw [map_list_prod]
  congr 1
  rw [List.map_ofFn]
  congr 1
  funext i
  simp only [Function.comp_apply, map_pow, evZero_elimS]

private lemma ker_evZero_subset_elimIdeal {n : ℕ} (I : Submodule (WeylAlg n) (WeylAlg n))
    (R : ElimAlg n) (hR : evZero R = 0) : R ∈ elimIdeal I := by
  rw [elimAlg_sum_single R]
  refine Submodule.sum_mem _ fun m hm => ?_
  have hm1 : m ≠ 1 := by
    intro h
    subst h
    exact Finsupp.mem_support_iff.mp hm hR
  have hadd_ne : Multiplicative.toAdd m ≠ 0 := by
    intro h
    apply hm1
    simpa using congrArg Multiplicative.ofAdd h
  have hex : ∃ i : Fin n, Multiplicative.toAdd m i ≠ 0 := by
    by_contra hall
    apply hadd_ne
    ext i
    by_contra hi
    exact hall ⟨i, hi⟩
  rcases hex with ⟨i, hi⟩
  let m' : Multiplicative (Fin n →₀ ℕ) :=
    Multiplicative.ofAdd (Multiplicative.toAdd m - Finsupp.single i 1)
  have hmul_m : m' * Multiplicative.ofAdd (Finsupp.single i 1) = m := by
    apply Multiplicative.toAdd.injective
    simp only [m', toAdd_mul, toAdd_ofAdd]
    ext j
    simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
    by_cases hj : i = j
    · subst hj
      simp only [↓reduceIte]
      omega
    · simp [hj]
  have hterm : MonoidAlgebra.single m (R.coeff m) =
      MonoidAlgebra.single m' (R.coeff m) * zGen i := by
    unfold zGen
    rw [MonoidAlgebra.single_mul_single, hmul_m, mul_one]
  rw [hterm]
  have hz_mem : zGen i ∈ elimIdeal I := by
    rw [← elimS_sub_incl]
    exact Submodule.subset_span (Or.inr ⟨i, rfl⟩)
  exact Submodule.smul_mem (elimIdeal I) (MonoidAlgebra.single m' (R.coeff m)) hz_mem

private theorem elimination_iff (n : ℕ) (I : Submodule (WeylAlg n) (WeylAlg n))
    (f : MvPolynomial (Fin n) ℚ) :
    evalEuler f ∈ I ↔ evalElimS f ∈ elimIdeal I := by
  constructor
  · intro hf
    have hdiff : evalElimS f - elimIncl (evalEuler f) ∈ elimIdeal I := by
      apply ker_evZero_subset_elimIdeal
      rw [map_sub, evZero_evalElimS, evZero_elimIncl, sub_self]
    have hincl : elimIncl (evalEuler f) ∈ elimIdeal I :=
      Submodule.subset_span (Or.inl ⟨evalEuler f, hf, rfl⟩)
    have hsum := Submodule.add_mem (elimIdeal I) hdiff hincl
    simpa [sub_add_cancel] using hsum
  · intro hf
    have hmap : ∀ R ∈ elimIdeal I, evZero R ∈ I := by
      intro R hR
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hR
      · rintro x (⟨P, hP, rfl⟩ | ⟨i, rfl⟩)
        · rw [evZero_elimIncl]; exact hP
        · dsimp only; rw [elimS_sub_incl, evZero_zGen]; exact I.zero_mem
      · rw [map_zero]; exact I.zero_mem
      · intro x y _ _ hx hy
        rw [map_add]; exact I.add_mem hx hy
      · intro c x _ hx
        change evZero (c * x) ∈ I
        rw [map_mul]
        exact I.smul_mem (evZero c) hx
    rw [← evZero_evalElimS]
    exact hmap _ hf

/-! ## Section 3: `n = 1` Falling/Rising Factorials and Principal Homogeneous Ideal Formula -/

private lemma wTheta_mul_wD_pow (m : ℕ) :
    wTheta (0 : Fin 1) * wD (0 : Fin 1) ^ m =
      wD (0 : Fin 1) ^ m * (wTheta (0 : Fin 1) - (m : WeylAlg 1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, ← mul_assoc, ih, mul_assoc, sub_mul, wTheta_wD_comm 0 0]
    simp only [↓reduceIte, Nat.cast_add, Nat.cast_one]
    have hcomm : (m : WeylAlg 1) * wD 0 = wD 0 * (m : WeylAlg 1) := by
      rw [Nat.cast_comm]
    rw [hcomm, ← mul_sub, mul_assoc, sub_sub, add_comm (1 : WeylAlg 1) (m : WeylAlg 1)]

private lemma wTheta_add_one_mul_wX_pow (m : ℕ) :
    (wTheta (0 : Fin 1) + 1) * wX (0 : Fin 1) ^ m =
      wX (0 : Fin 1) ^ m * (wTheta (0 : Fin 1) + ((m + 1 : ℕ) : WeylAlg 1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, ← mul_assoc, ih, mul_assoc, add_mul, wTheta_wX_comm 0 0]
    simp only [↓reduceIte, Nat.cast_add, Nat.cast_one]
    have hcomm : (((m : WeylAlg 1) + 1) * wX 0) = wX 0 * ((m : WeylAlg 1) + 1) := by
      rw [add_mul, mul_add, Nat.cast_comm, one_mul, mul_one]
    rw [hcomm, ← mul_add, mul_assoc, add_assoc, add_comm (1 : WeylAlg 1) ((m : WeylAlg 1) + 1)]

private theorem n1_factorial_identities (m : ℕ) :
    wX (0 : Fin 1) ^ m * wD (0 : Fin 1) ^ m =
      ((List.range m).map fun j => wTheta (0 : Fin 1) - (j : WeylAlg 1)).prod ∧
    wD (0 : Fin 1) ^ m * wX (0 : Fin 1) ^ m =
      ((List.range m).map fun j => wTheta (0 : Fin 1) + ((j + 1 : ℕ) : WeylAlg 1)).prod := by
  constructor
  · induction m with
    | zero => simp
    | succ m ih =>
      have hlist : ((List.range (m + 1)).map fun j => wTheta (0 : Fin 1) - (j : WeylAlg 1)).prod =
          ((List.range m).map fun j => wTheta (0 : Fin 1) - (j : WeylAlg 1)).prod *
            (wTheta (0 : Fin 1) - (m : WeylAlg 1)) := by
        simp [List.range_succ, List.prod_append]
      rw [hlist, ← ih]
      calc wX 0 ^ (m + 1) * wD 0 ^ (m + 1)
          = (wX 0 ^ m * wX 0) * (wD 0 * wD 0 ^ m) := by rw [pow_succ, pow_succ']
        _ = wX 0 ^ m * (wTheta 0 * wD 0 ^ m) := by unfold wTheta; simp only [mul_assoc]
        _ = wX 0 ^ m * (wD 0 ^ m * (wTheta 0 - (m : WeylAlg 1))) := by rw [wTheta_mul_wD_pow]
        _ = wX 0 ^ m * wD 0 ^ m * (wTheta 0 - (m : WeylAlg 1)) := by rw [mul_assoc]
  · induction m with
    | zero => simp
    | succ m ih =>
      rw [List.range_succ, List.map_append, List.map_singleton, List.prod_append,
        List.prod_singleton, ← ih]
      have hdx : wD (0 : Fin 1) * wX 0 = wTheta 0 + 1 := by
        have h := eq_add_of_sub_eq (wD_wX_comm (0 : Fin 1) 0)
        simpa [wTheta, add_comm] using h
      calc wD 0 ^ (m + 1) * wX 0 ^ (m + 1)
          = (wD 0 ^ m * wD 0) * (wX 0 * wX 0 ^ m) := by rw [pow_succ, pow_succ']
        _ = wD 0 ^ m * ((wTheta 0 + 1) * wX 0 ^ m) := by rw [← hdx]; simp only [mul_assoc]
        _ = wD 0 ^ m * (wX 0 ^ m * (wTheta 0 + ((m + 1 : ℕ) : WeylAlg 1))) := by
            rw [wTheta_add_one_mul_wX_pow]
        _ = wD 0 ^ m * wX 0 ^ m * (wTheta 0 + ((m + 1 : ℕ) : WeylAlg 1)) := by rw [mul_assoc]

private lemma evalEuler_mul {n : ℕ} (f g : MvPolynomial (Fin n) ℚ) :
    evalEuler (f * g) = evalEuler f * evalEuler g := by
  apply weyl_ext
  intro p
  refine MvPolynomial.induction_on' p (fun α c => ?_) (fun p₁ p₂ h₁ h₂ => ?_)
  · change ((evalEuler (f * g) : WeylAlg n) : Module.End ℚ _) (MvPolynomial.monomial α c) =
      ((evalEuler f : WeylAlg n) : Module.End ℚ _)
        (((evalEuler g : WeylAlg n) : Module.End ℚ _) (MvPolynomial.monomial α c))
    rw [evalEuler_monomial, evalEuler_monomial, map_smul, evalEuler_monomial, smul_smul,
      map_mul, mul_comm]
  · simp only [map_add, h₁, h₂]

private noncomputable def risingPoly (m : ℕ) : MvPolynomial (Fin 1) ℚ :=
  ∏ j ∈ Finset.range m, (MvPolynomial.X (0 : Fin 1) + MvPolynomial.C ((j + 1 : ℕ) : ℚ))

private lemma evalEuler_risingPoly (m : ℕ) :
    evalEuler (risingPoly m) = wD (0 : Fin 1) ^ m * wX (0 : Fin 1) ^ m := by
  rw [(n1_factorial_identities m).2]
  unfold risingPoly
  induction m with
  | zero =>
    apply weyl_ext
    intro p
    refine MvPolynomial.induction_on' p (fun α c => ?_) (fun p₁ p₂ h₁ h₂ => ?_)
    · rw [Finset.range_zero, Finset.prod_empty, evalEuler_monomial]
      simp
    · simp only [map_add, h₁, h₂]
  | succ m ih =>
    rw [Finset.prod_range_succ, evalEuler_mul, ih, List.range_succ, List.map_append,
      List.map_singleton, List.prod_append, List.prod_singleton]
    congr 1
    apply weyl_ext
    intro p
    refine MvPolynomial.induction_on' p (fun α c => ?_) (fun p₁ p₂ h₁ h₂ => ?_)
    · rw [evalEuler_monomial]
      simp only [map_add, MvPolynomial.eval_X, MvPolynomial.eval_C, Subring.coe_add,
        LinearMap.add_apply, wTheta_monomial, add_smul]
      congr 1
    · simp only [map_add, h₁, h₂]

private lemma wD_mul_wX_pow (a : ℕ) :
    wD (0 : Fin 1) * wX (0 : Fin 1) ^ a =
      wX (0 : Fin 1) ^ a * wD (0 : Fin 1) + (a : WeylAlg 1) * wX (0 : Fin 1) ^ (a - 1) := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [pow_succ', ← mul_assoc, eq_add_of_sub_eq (wD_wX_comm (0 : Fin 1) 0)]
    simp only [↓reduceIte, add_mul, one_mul, mul_assoc, ih, mul_add]
    have hcomm : wX (0 : Fin 1) * (a : WeylAlg 1) = (a : WeylAlg 1) * wX 0 := by
      rw [Nat.cast_comm]
    cases a with
    | zero =>
      simp only [pow_zero, Nat.cast_zero, zero_mul, mul_zero, add_zero, Nat.zero_add, Nat.cast_one,
        one_mul]
      exact add_comm (1 : WeylAlg 1) (wX 0 * wD 0)
    | succ a' =>
      simp only [Nat.add_sub_cancel]
      rw [← mul_assoc (wX 0) ((a' + 1 : ℕ) : WeylAlg 1), hcomm, mul_assoc, ← pow_succ']
      rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_left_comm]
      congr 1
      rw [Nat.cast_add, Nat.cast_add, Nat.cast_one, add_mul, add_mul, one_mul]
      exact add_comm (wX (0 : Fin 1) ^ (a' + 1)) _

private lemma weyl1_normal_span (Q : WeylAlg 1) :
    Q.1 ∈ Submodule.span ℚ
      (Set.range fun p : ℕ × ℕ => (wX (0 : Fin 1) ^ p.1 * wD (0 : Fin 1) ^ p.2).1) := by
  let S : Submodule ℚ (Module.End ℚ (MvPolynomial (Fin 1) ℚ)) :=
    Submodule.span ℚ (Set.range fun p : ℕ × ℕ => (wX (0 : Fin 1) ^ p.1 * wD (0 : Fin 1) ^ p.2).1)
  have hmem_mon : ∀ a b : ℕ, (wX (0 : Fin 1) ^ a * wD (0 : Fin 1) ^ b).1 ∈ S :=
    fun a b => Submodule.subset_span ⟨(a, b), rfl⟩
  have hmulX : ∀ A ∈ S, mulX (0 : Fin 1) * A ∈ S := by
    intro A hA
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hA
    · rintro _ ⟨⟨a, b⟩, rfl⟩
      have heq : mulX (0 : Fin 1) * (wX 0 ^ a * wD 0 ^ b).1 =
          (wX 0 ^ (a + 1) * wD 0 ^ b).1 := by
        change (wX 0 * (wX 0 ^ a * wD 0 ^ b)).1 = _
        rw [← mul_assoc, ← pow_succ']
      rw [heq]
      exact hmem_mon (a + 1) b
    · rw [mul_zero]; exact S.zero_mem
    · intro x y _ _ hx hy; rw [mul_add]; exact S.add_mem hx hy
    · intro c x _ hx; rw [mul_smul_comm]; exact S.smul_mem c hx
  have hmulD : ∀ A ∈ S, derX (0 : Fin 1) * A ∈ S := by
    intro A hA
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hA
    · rintro _ ⟨⟨a, b⟩, rfl⟩
      have heq : derX (0 : Fin 1) * (wX 0 ^ a * wD 0 ^ b).1 =
          (wX 0 ^ a * wD 0 ^ (b + 1)).1 +
            (a : ℚ) • (wX 0 ^ (a - 1) * wD 0 ^ b).1 := by
        have h := congrArg Subtype.val (congrArg (· * wD (0 : Fin 1) ^ b) (wD_mul_wX_pow a))
        simp only [add_mul, mul_assoc, ← pow_succ', Subring.coe_mul, Subring.coe_add] at h
        change (wD (0 : Fin 1)).1 * ((wX 0 ^ a).1 * (wD 0 ^ b).1) = _
        rw [h]
        congr 1
      rw [heq]
      exact S.add_mem (hmem_mon a (b + 1)) (S.smul_mem (a : ℚ) (hmem_mon (a - 1) b))
    · rw [mul_zero]; exact S.zero_mem
    · intro x y _ _ hx hy; rw [mul_add]; exact S.add_mem hx hy
    · intro c x _ hx; rw [mul_smul_comm]; exact S.smul_mem c hx
  have hmul : ∀ A ∈ S, ∀ B ∈ S, A * B ∈ S := by
    intro A hA
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hA
    · rintro _ ⟨⟨a, b⟩, rfl⟩ B hB
      have hXpow : ∀ k : ℕ, ∀ C ∈ S, (wX (0 : Fin 1) ^ k).1 * C ∈ S := by
        intro k
        induction k with
        | zero => intro C hC; simpa using hC
        | succ k ih =>
          intro C hC
          have : (wX (0 : Fin 1) ^ (k + 1)).1 * C = mulX 0 * ((wX 0 ^ k).1 * C) := by
            rw [pow_succ', Subring.coe_mul, mul_assoc]; rfl
          rw [this]
          exact hmulX _ (ih C hC)
      have hDpow : ∀ k : ℕ, ∀ C ∈ S, (wD (0 : Fin 1) ^ k).1 * C ∈ S := by
        intro k
        induction k with
        | zero => intro C hC; simpa using hC
        | succ k ih =>
          intro C hC
          have : (wD (0 : Fin 1) ^ (k + 1)).1 * C = derX 0 * ((wD 0 ^ k).1 * C) := by
            rw [pow_succ', Subring.coe_mul, mul_assoc]; rfl
          rw [this]
          exact hmulD _ (ih C hC)
      change (wX 0 ^ a).1 * (wD 0 ^ b).1 * B ∈ S
      rw [mul_assoc]
      exact hXpow a _ (hDpow b B hB)
    · intro B _; rw [zero_mul]; exact S.zero_mem
    · intro x y _ _ hx hy B hB; rw [add_mul]; exact S.add_mem (hx B hB) (hy B hB)
    · intro c x _ hx B hB; rw [smul_mul_assoc]; exact S.smul_mem c (hx B hB)
  have hQ : Q.1 ∈ Algebra.adjoin ℚ (Set.range (mulX (n := 1)) ∪ Set.range (derX (n := 1))) := Q.2
  refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hQ
  · rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · fin_cases i
      have h10 := hmem_mon 1 0
      simp only [pow_one, pow_zero, mul_one] at h10
      exact h10
    · fin_cases i
      have h01 := hmem_mon 0 1
      simp only [pow_zero, pow_one, one_mul] at h01
      exact h01
  · intro r
    have h1 : (1 : Module.End ℚ (MvPolynomial (Fin 1) ℚ)) ∈ S := by
      simpa using hmem_mon 0 0
    have hr : algebraMap ℚ (Module.End ℚ (MvPolynomial (Fin 1) ℚ)) r = r • (1 : Module.End ℚ _) := by
      rw [Algebra.algebraMap_eq_smul_one]
    rw [hr]
    exact S.smul_mem r h1
  · intro x y _ _ hx hy; exact S.add_mem hx hy
  · intro x y _ _ hx hy; exact hmul x hx y hy

private lemma wX_pow_monomial1 (a k : ℕ) (c : ℚ) :
    ((wX (0 : Fin 1) ^ a : WeylAlg 1) : Module.End ℚ (MvPolynomial (Fin 1) ℚ))
      (MvPolynomial.monomial (Finsupp.single 0 k) c) =
      MvPolynomial.monomial (Finsupp.single 0 (k + a)) c := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [pow_succ']
    change MvPolynomial.X (0 : Fin 1) *
      (((wX 0 ^ a : WeylAlg 1) : Module.End ℚ _) (MvPolynomial.monomial (Finsupp.single 0 k) c)) = _
    rw [ih, MvPolynomial.X, MvPolynomial.monomial_mul, one_mul]
    have hadd : Finsupp.single (0 : Fin 1) 1 + Finsupp.single 0 (k + a) =
        Finsupp.single 0 (k + (a + 1)) := by
      rw [← Finsupp.single_add]
      congr 1
      omega
    rw [hadd]

private lemma wD_pow_monomial1 (b k : ℕ) (c : ℚ) :
    ((wD (0 : Fin 1) ^ b : WeylAlg 1) : Module.End ℚ (MvPolynomial (Fin 1) ℚ))
      (MvPolynomial.monomial (Finsupp.single 0 k) c) =
      if b ≤ k then
        MvPolynomial.monomial (Finsupp.single 0 (k - b))
          (c * ∏ j ∈ Finset.range b, ((k - j : ℕ) : ℚ))
      else 0 := by
  induction b generalizing k with
  | zero => simp
  | succ b ih =>
    rw [pow_succ']
    change MvPolynomial.pderiv (0 : Fin 1)
      (((wD 0 ^ b : WeylAlg 1) : Module.End ℚ _) (MvPolynomial.monomial (Finsupp.single 0 k) c)) = _
    rw [ih k]
    by_cases hbk : b ≤ k
    · rw [if_pos hbk, pderiv_monomial_eq]
      by_cases hsk : b + 1 ≤ k
      · rw [if_pos hsk, Finset.prod_range_succ, mul_assoc]
        have hsub : Finsupp.single (0 : Fin 1) (k - b) - Finsupp.single 0 1 =
            Finsupp.single 0 (k - (b + 1)) := by
          refine Finsupp.ext fun i => ?_; fin_cases i; simp [Finsupp.tsub_apply]; omega
        rw [hsub, Finsupp.single_eq_same]
      · have heq : k - b = 0 := by omega
        rw [if_neg hsk, heq, Finsupp.single_eq_same]
        simp
    · have hsk : ¬(b + 1 ≤ k) := by omega
      rw [if_neg hbk, if_neg hsk, map_zero]

private lemma normal_monomial_coeff_shift (m a b : ℕ) :
    ∃ q : MvPolynomial (Fin 1) ℚ, ∀ k : ℕ,
      MvPolynomial.coeff (Finsupp.single 0 k)
        (((wX (0 : Fin 1) ^ a * wD (0 : Fin 1) ^ b : WeylAlg 1) :
          Module.End ℚ (MvPolynomial (Fin 1) ℚ))
          (MvPolynomial.monomial (Finsupp.single 0 (k + m)) 1)) =
      MvPolynomial.eval (fun _ => (k : ℚ)) (q * risingPoly m) := by
  by_cases hba : b = m + a
  · subst hba
    refine ⟨∏ j ∈ Finset.range a, (MvPolynomial.X (0 : Fin 1) - MvPolynomial.C (j : ℚ)), ?_⟩
    intro k
    change MvPolynomial.coeff (Finsupp.single 0 k)
      (((wX 0 ^ a : WeylAlg 1) : Module.End ℚ (MvPolynomial (Fin 1) ℚ))
        (((wD 0 ^ (m + a) : WeylAlg 1) : Module.End ℚ (MvPolynomial (Fin 1) ℚ))
          (MvPolynomial.monomial (Finsupp.single 0 (k + m)) 1))) = _
    rw [wD_pow_monomial1]
    by_cases hak : a ≤ k
    · have hle : m + a ≤ k + m := by omega
      rw [if_pos hle, wX_pow_monomial1]
      have hdeg : k + m - (m + a) + a = k := by omega
      rw [hdeg, MvPolynomial.coeff_monomial, if_pos rfl, one_mul]
      rw [map_mul, risingPoly, map_prod, map_prod]
      have hsplit : (∏ j ∈ Finset.range (m + a), ((k + m - j : ℕ) : ℚ)) =
          (∏ j ∈ Finset.range m, ((k + m - j : ℕ) : ℚ)) *
            (∏ j ∈ Finset.range a, ((k - j : ℕ) : ℚ)) := by
        rw [Finset.prod_range_add]
        congr 1
        refine Finset.prod_congr rfl fun j _ => ?_
        have : k + m - (m + j) = k - j := by omega
        rw [this]
      rw [hsplit, mul_comm]
      congr 1
      · refine Finset.prod_congr rfl fun j hj => ?_
        have hjk : j ≤ k := by have := Finset.mem_range.mp hj; omega
        rw [map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C, Nat.cast_sub hjk]
      · have hrev : (∏ j ∈ Finset.range m, ((k + m - j : ℕ) : ℚ)) =
            ∏ j ∈ Finset.range m, ((k : ℚ) + ((j + 1 : ℕ) : ℚ)) := by
          rw [← Finset.prod_range_reflect (fun j => ((k : ℚ) + ((j + 1 : ℕ) : ℚ))) m]
          refine Finset.prod_congr rfl fun j hj => ?_
          have hjm : j < m := Finset.mem_range.mp hj
          have hnat : k + m - j = k + (m - 1 - j + 1) := by omega
          rw [hnat, Nat.cast_add]
        rw [hrev]
        refine Finset.prod_congr rfl fun j _ => by
          rw [map_add, MvPolynomial.eval_X, MvPolynomial.eval_C]
    · have hlt : ¬(m + a ≤ k + m) := by omega
      rw [if_neg hlt, map_zero, MvPolynomial.coeff_zero]
      have hka : k < a := by omega
      rw [map_mul, map_prod]
      have hzero : (∏ j ∈ Finset.range a,
          MvPolynomial.eval (fun _ : Fin 1 => (k : ℚ))
            (MvPolynomial.X 0 - MvPolynomial.C (j : ℚ))) = 0 := by
        refine Finset.prod_eq_zero (Finset.mem_range.mpr hka) ?_
        simp
      rw [hzero, zero_mul]
  · refine ⟨0, ?_⟩
    intro k
    rw [zero_mul, map_zero]
    change MvPolynomial.coeff (Finsupp.single 0 k)
      (((wX 0 ^ a : WeylAlg 1) : Module.End ℚ (MvPolynomial (Fin 1) ℚ))
        (((wD 0 ^ b : WeylAlg 1) : Module.End ℚ (MvPolynomial (Fin 1) ℚ))
          (MvPolynomial.monomial (Finsupp.single 0 (k + m)) 1))) = 0
    rw [wD_pow_monomial1]
    by_cases hle : b ≤ k + m
    · rw [if_pos hle, wX_pow_monomial1, MvPolynomial.coeff_monomial, if_neg]
      intro h
      have hval := congrArg (fun g : Fin 1 →₀ ℕ => g 0) h
      simp only [Finsupp.single_eq_same] at hval
      omega
    · rw [if_neg hle, map_zero, MvPolynomial.coeff_zero]

private theorem n1_principal_homogeneous_iff (m : ℕ) (f g : MvPolynomial (Fin 1) ℚ) :
    evalEuler g ∈ Submodule.span (WeylAlg 1) ({wX (0 : Fin 1) ^ m * evalEuler f} : Set (WeylAlg 1)) ↔
      (∏ j ∈ Finset.range m, (MvPolynomial.X (0 : Fin 1) + MvPolynomial.C ((j + 1 : ℕ) : ℚ))) *
        f ∣ g := by
  change evalEuler g ∈ Submodule.span (WeylAlg 1) ({wX (0 : Fin 1) ^ m * evalEuler f} : Set (WeylAlg 1)) ↔
    risingPoly m * f ∣ g
  constructor
  · intro hg
    rw [Submodule.mem_span_singleton] at hg
    rcases hg with ⟨Q, hQ⟩
    have hQ_exists : ∃ q : MvPolynomial (Fin 1) ℚ, ∀ k : ℕ,
        MvPolynomial.coeff (Finsupp.single 0 k)
          ((Q : Module.End ℚ (MvPolynomial (Fin 1) ℚ))
            (MvPolynomial.monomial (Finsupp.single 0 (k + m)) 1)) =
        MvPolynomial.eval (fun _ => (k : ℚ)) (q * risingPoly m) := by
      refine Submodule.span_induction ?_ ?_ ?_ ?_ (weyl1_normal_span Q)
      · rintro _ ⟨⟨a, b⟩, rfl⟩
        exact normal_monomial_coeff_shift m a b
      · exact ⟨0, fun k => by simp⟩
      · rintro A B _ _ ⟨q₁, hq₁⟩ ⟨q₂, hq₂⟩
        refine ⟨q₁ + q₂, fun k => ?_⟩
        simp only [LinearMap.add_apply, MvPolynomial.coeff_add, hq₁ k, hq₂ k, add_mul, map_add]
      · rintro c A _ ⟨q, hq⟩
        refine ⟨MvPolynomial.C c * q, fun k => ?_⟩
        simp only [LinearMap.smul_apply, MvPolynomial.coeff_smul, smul_eq_mul, hq k, mul_assoc,
          map_mul, MvPolynomial.eval_C]
    rcases hQ_exists with ⟨q, hq⟩
    refine ⟨q, ?_⟩
    apply sub_eq_zero.mp
    apply mvpoly_eq_zero_of_eval_nat
    intro α
    let k : ℕ := α 0
    have hα : (fun _ : Fin 1 => (k : ℚ)) = fun i : Fin 1 => (α i : ℚ) := by
      funext i; fin_cases i; rfl
    have heval := congrArg (fun P : WeylAlg 1 =>
      MvPolynomial.coeff (Finsupp.single 0 k)
        ((P : Module.End ℚ (MvPolynomial (Fin 1) ℚ))
          (MvPolynomial.monomial (Finsupp.single 0 k) 1))) hQ
    rw [evalEuler_monomial] at heval
    simp only [MvPolynomial.smul_monomial, smul_eq_mul, mul_one, MvPolynomial.coeff_monomial,
      ↓reduceIte] at heval
    have hrhs :
        MvPolynomial.coeff (Finsupp.single (0 : Fin 1) k)
          (((Q * (wX (0 : Fin 1) ^ m * evalEuler f) : WeylAlg 1) :
            Module.End ℚ (MvPolynomial (Fin 1) ℚ))
            (MvPolynomial.monomial (Finsupp.single (0 : Fin 1) k) (1 : ℚ))) =
        MvPolynomial.eval (fun _ => (k : ℚ)) (risingPoly m * f * q) := by
      change MvPolynomial.coeff (Finsupp.single (0 : Fin 1) k)
        ((Q : Module.End ℚ (MvPolynomial (Fin 1) ℚ))
          (((wX (0 : Fin 1) ^ m : WeylAlg 1) : Module.End ℚ (MvPolynomial (Fin 1) ℚ))
            (((evalEuler f : WeylAlg 1) : Module.End ℚ (MvPolynomial (Fin 1) ℚ))
              (MvPolynomial.monomial (Finsupp.single (0 : Fin 1) k) (1 : ℚ))))) = _
      rw [evalEuler_monomial, map_smul, map_smul, MvPolynomial.coeff_smul, smul_eq_mul,
        wX_pow_monomial1, hq k]
      have hfun0 : (fun i : Fin 1 => ((Finsupp.single (0 : Fin 1) k i : ℕ) : ℚ)) =
          fun _ => (k : ℚ) := by
        funext i; fin_cases i; simp
      rw [hfun0]
      simp only [map_mul]
      ring
    rw [hrhs] at heval
    have hfun0 : (fun i : Fin 1 => ((Finsupp.single (0 : Fin 1) k i : ℕ) : ℚ)) =
        fun _ => (k : ℚ) := by
      funext i; fin_cases i; simp
    rw [hfun0] at heval
    rw [map_sub, ← hα, ← heval, sub_self]
  · rintro ⟨q, rfl⟩
    rw [Submodule.mem_span_singleton]
    refine ⟨evalEuler q * wD (0 : Fin 1) ^ m, ?_⟩
    change (evalEuler q * wD 0 ^ m) * (wX 0 ^ m * evalEuler f) = evalEuler (risingPoly m * f * q)
    rw [mul_assoc, ← mul_assoc (wD 0 ^ m), ← evalEuler_risingPoly m,
      ← evalEuler_mul, ← evalEuler_mul]
    congr 1
    ring

end OMA.P_mo_238955

theorem OMA.solution : type_of% @OMA.S_mo_238955.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n i j
    exact ⟨OMA.P_mo_238955.wD_wX_comm i j,
      OMA.P_mo_238955.wX_comm i j,
      OMA.P_mo_238955.wD_comm i j,
      OMA.P_mo_238955.wTheta_comm i j,
      OMA.P_mo_238955.wTheta_wX_comm i j,
      OMA.P_mo_238955.wTheta_wD_comm i j⟩
  · exact OMA.P_mo_238955.evalEuler_injective
  · exact OMA.P_mo_238955.elimS_relations
  · exact OMA.P_mo_238955.elimination_iff
  · exact OMA.P_mo_238955.n1_factorial_identities
  · exact OMA.P_mo_238955.n1_principal_homogeneous_iff
