import OMAStatements.S_mo_247953

/-
Crux.
∃ (K C : CDGA.{0,0} ℚ), K.graded = C.graded ∧ Acyclic K ∧
  ∃ (z : C), z ∈ C.graded.grade (-1) ∧ C.d z = 1

Use ℚ[X] ⊕ ℚ[X] ε with deg X = -2, deg ε = -1, and ε² = 0.
The differential of K sends X to ε and ε to zero. On an even monomial
of positive exponent n it acts by multiplication by n onto the
corresponding odd component. The differential of C sends ε to one
and X to zero.
-/

open OMA.S_mo_247953
open scoped DirectSum TensorProduct Polynomial BigOperators

noncomputable section

-- A homogeneous basis specifies the grading by the span of each degree fiber.

private def basisGrade {ι V : Type*} [AddCommGroup V] [Module ℚ V]
    (b : Module.Basis ι ℚ V) (deg : ι → ℤ) (i : ℤ) : Submodule ℚ V :=
  Submodule.span ℚ (b '' {j | deg j = i})

private theorem basis_mem_grade {ι V : Type*} [AddCommGroup V] [Module ℚ V]
    (b : Module.Basis ι ℚ V) (deg : ι → ℤ) (j : ι) : b j ∈ basisGrade b deg (deg j) :=
  Submodule.subset_span ⟨j, rfl, rfl⟩

private theorem mem_basisGrade {ι V : Type*} [AddCommGroup V] [Module ℚ V]
    (b : Module.Basis ι ℚ V) {deg : ι → ℤ} (hdeg : Function.Injective deg)
    {i : ℤ} {x : V} (hx : x ∈ basisGrade b deg i) :
    x = 0 ∨ ∃ (j : ι) (r : ℚ), deg j = i ∧ x = r • b j := by
  by_cases h : ∃ j, deg j = i
  · obtain ⟨j, hj⟩ := h
    have he : b '' {l | deg l = i} = {b j} := by
      ext y
      simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨l, hl, rfl⟩
        rw [hdeg (hl.trans hj.symm)]
      · rintro rfl
        exact ⟨j, hj, rfl⟩
    rw [basisGrade, he, Submodule.mem_span_singleton] at hx
    obtain ⟨r, hr⟩ := hx
    exact Or.inr ⟨j, r, hj, hr.symm⟩
  · have he : b '' {l | deg l = i} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro y ⟨j, hj, rfl⟩
      exact h ⟨j, hj⟩
    rw [basisGrade, he, Submodule.span_empty, Submodule.mem_bot] at hx
    exact Or.inl hx

private abbrev basisDecomposition {ι V : Type*} [AddCommGroup V] [Module ℚ V]
    (b : Module.Basis ι ℚ V) {deg : ι → ℤ} (hdeg : Function.Injective deg) :
    DirectSum.Decomposition (basisGrade b deg) := by
  let G := basisGrade b deg
  let e : V →ₗ[ℚ] ⨁ i, G i :=
    b.constr ℚ (fun j => DirectSum.of (fun i => G i) (deg j) ⟨b j, basis_mem_grade b deg j⟩)
  have he (j : ι) :
      e (b j) = DirectSum.of (fun i => G i) (deg j) ⟨b j, basis_mem_grade b deg j⟩ :=
    b.constr_basis ℚ _ j
  refine DirectSum.Decomposition.ofLinearMap G e ?_ ?_
  · apply b.ext
    intro j
    simp [he, DirectSum.coeLinearMap_of]
  · apply DirectSum.linearMap_ext
    intro i
    ext x : 1
    change e (DirectSum.coeLinearMap G (DirectSum.of (fun i => G i) i x)) =
      DirectSum.of (fun i => G i) i x
    rw [DirectSum.coeLinearMap_of]
    obtain ⟨x, hx⟩ := x
    rcases mem_basisGrade b hdeg hx with rfl | ⟨j, r, rfl, rfl⟩
    · change e 0 = DirectSum.of (fun i => G i) i (0 : G i)
      simp
    · rw [map_smul, he]
      exact (DirectSum.lof ℚ ℤ (fun i => G i) (deg j)).map_smul r
        (⟨b j, basis_mem_grade b deg j⟩ : G (deg j)) |>.symm

private abbrev P := ℚ[X]
private abbrev S := TrivSqZeroExt P P

private def polyPair : (P × P) ≃ₗ[ℚ] S where
  toFun x := (x.1, x.2)
  invFun x := (x.fst, x.snd)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def terms : Module.Basis (ℕ ⊕ ℕ) ℚ S :=
  ((Polynomial.basisMonomials ℚ).prod (Polynomial.basisMonomials ℚ)).map polyPair

private def evenTerm (n : ℕ) (r : ℚ) : S := TrivSqZeroExt.inl (Polynomial.monomial n r)
private def oddTerm (n : ℕ) (r : ℚ) : S := TrivSqZeroExt.inr (Polynomial.monomial n r)

private theorem smul_even_basis (n : ℕ) (r : ℚ) :
    r • terms (.inl n) = evenTerm n r := by
  have hm : r • (Polynomial.monomial n 1 : P) = Polynomial.monomial n r := by
    rw [← map_smul, smul_eq_mul, mul_one]
  have ht : terms (.inl n) = TrivSqZeroExt.inl (Polynomial.monomial n 1) := by
    rw [terms, Module.Basis.map_apply]
    apply TrivSqZeroExt.ext
    · change (((Polynomial.basisMonomials ℚ).prod (Polynomial.basisMonomials ℚ)) (.inl n)).1 = _
      rw [Module.Basis.prod_apply_inl_fst]
      rfl
    · exact Module.Basis.prod_apply_inl_snd _ _ n
  rw [ht, ← TrivSqZeroExt.inl_smul, hm]
  rfl

private theorem smul_odd_basis (n : ℕ) (r : ℚ) :
    r • terms (.inr n) = oddTerm n r := by
  have hm : r • (Polynomial.monomial n 1 : P) = Polynomial.monomial n r := by
    rw [← map_smul, smul_eq_mul, mul_one]
  have ht : terms (.inr n) = TrivSqZeroExt.inr (Polynomial.monomial n 1) := by
    rw [terms, Module.Basis.map_apply]
    apply TrivSqZeroExt.ext
    · exact Module.Basis.prod_apply_inr_fst _ _ n
    · change (((Polynomial.basisMonomials ℚ).prod (Polynomial.basisMonomials ℚ)) (.inr n)).2 = _
      rw [Module.Basis.prod_apply_inr_snd]
      rfl
  rw [ht, ← TrivSqZeroExt.inr_smul, hm]
  rfl

private def termDegree : ℕ ⊕ ℕ → ℤ
  | .inl n => -2 * n
  | .inr n => -2 * n - 1

private theorem termDegree_injective : Function.Injective termDegree := by
  intro j l h
  cases j <;> cases l <;> simp only [termDegree] at h <;> congr <;> omega

private def sGrade := basisGrade terms termDegree

private theorem even_mem (n : ℕ) (r : ℚ) : evenTerm n r ∈ sGrade (-2 * n) := by
  rw [← smul_even_basis]
  exact Submodule.smul_mem _ _ (basis_mem_grade terms termDegree (.inl n))

private theorem odd_mem (n : ℕ) (r : ℚ) : oddTerm n r ∈ sGrade (-2 * n - 1) := by
  rw [← smul_odd_basis]
  exact Submodule.smul_mem _ _ (basis_mem_grade terms termDegree (.inr n))

private theorem cases_grade {i : ℤ} {x : S} (hx : x ∈ sGrade i) :
    x = 0 ∨ (∃ (n : ℕ) (r : ℚ), i = -2 * n ∧ x = evenTerm n r) ∨
      ∃ (n : ℕ) (r : ℚ), i = -2 * n - 1 ∧ x = oddTerm n r := by
  rcases mem_basisGrade terms termDegree_injective hx with h | ⟨j, r, hj, rfl⟩
  · exact Or.inl h
  · cases j with
    | inl n => exact Or.inr (Or.inl ⟨n, r, hj.symm, (smul_even_basis n r)⟩)
    | inr n => exact Or.inr (Or.inr ⟨n, r, hj.symm, (smul_odd_basis n r)⟩)

private theorem even_even_mul (n m : ℕ) (r s : ℚ) :
    evenTerm n r * evenTerm m s = evenTerm (n + m) (r * s) := by
  rw [evenTerm, evenTerm, evenTerm, TrivSqZeroExt.inl_mul_inl, Polynomial.monomial_mul_monomial]

private theorem even_odd_mul (n m : ℕ) (r s : ℚ) :
    evenTerm n r * oddTerm m s = oddTerm (n + m) (r * s) := by
  rw [evenTerm, oddTerm, oddTerm, TrivSqZeroExt.inl_mul_inr, smul_eq_mul,
    Polynomial.monomial_mul_monomial]

private theorem odd_odd_mul (n m : ℕ) (r s : ℚ) : oddTerm n r * oddTerm m s = 0 :=
  TrivSqZeroExt.inr_mul_inr _ _ _

private theorem even_zero_eq (r : ℚ) : evenTerm 0 r = algebraMap ℚ S r := by
  change TrivSqZeroExt.inl (Polynomial.monomial 0 r) = TrivSqZeroExt.inl (Polynomial.C r)
  rw [Polynomial.monomial_zero_left]

private theorem sign_even (n : ℕ) : (-1 : ℚ) ^ (-2 * (n : ℤ)) = 1 :=
  (show Even (-2 * (n : ℤ)) from ⟨- (n : ℤ), by ring⟩).neg_one_zpow

private theorem sign_odd (n : ℕ) : (-1 : ℚ) ^ (-2 * (n : ℤ) - 1) = -1 :=
  (show Odd (-2 * (n : ℤ) - 1) from ⟨- (n : ℤ) - 1, by ring⟩).neg_one_zpow

private abbrev sGrading : GradedAlgebra sGrade where
  toDecomposition := basisDecomposition terms termDegree_injective
  one_mem := by
    simpa [even_zero_eq] using even_mem 0 1
  mul_mem := by
    intro i j x y hx hy
    rcases cases_grade hx with rfl | ⟨n, r, rfl, rfl⟩ | ⟨n, r, rfl, rfl⟩ <;>
      rcases cases_grade hy with rfl | ⟨m, s, rfl, rfl⟩ | ⟨m, s, rfl, rfl⟩
    all_goals try simp only [zero_mul, mul_zero, odd_odd_mul, Submodule.zero_mem]
    · rw [even_even_mul, show -2 * (n : ℤ) + -2 * (m : ℤ) = -2 * ((n + m : ℕ) : ℤ) by push_cast; ring]
      exact even_mem _ _
    · rw [even_odd_mul, show -2 * (n : ℤ) + (-2 * (m : ℤ) - 1) =
          -2 * ((n + m : ℕ) : ℤ) - 1 by push_cast; ring]
      exact odd_mem _ _
    · rw [mul_comm (oddTerm n r) (evenTerm m s), even_odd_mul, show -2 * (n : ℤ) - 1 + -2 * (m : ℤ) =
          -2 * ((m + n : ℕ) : ℤ) - 1 by push_cast; ring]
      exact odd_mem _ _

private def sGraded : GradedCommAlg ℚ where
  carrier := S
  grade := sGrade
  grading := sGrading
  gradedComm := by
    intro i j x y hx hy
    change x * y = (-1 : ℚ) ^ (i * j) • (y * x)
    rcases cases_grade hx with rfl | ⟨n, r, rfl, rfl⟩ | ⟨n, r, rfl, rfl⟩
    · simp
    · have h : Even (-2 * (n : ℤ) * j) := ⟨- (n : ℤ) * j, by ring⟩
      rw [h.neg_one_zpow, one_smul, mul_comm]
    · rcases cases_grade hy with rfl | ⟨m, s, rfl, rfl⟩ | ⟨m, s, rfl, rfl⟩
      · simp
      · have h : Even ((-2 * (n : ℤ) - 1) * (-2 * (m : ℤ))) :=
          ⟨(-2 * (n : ℤ) - 1) * (- (m : ℤ)), by ring⟩
        rw [h.neg_one_zpow, one_smul, mul_comm]
      · simp only [odd_odd_mul, smul_zero]

private def dK : S →ₗ[ℚ] S where
  toFun x := TrivSqZeroExt.inr (Polynomial.derivative x.fst)
  map_add' x y := by
    simp only [TrivSqZeroExt.fst_add, map_add, TrivSqZeroExt.inr_add]
  map_smul' r x := by
    simp only [TrivSqZeroExt.fst_smul, map_smul, TrivSqZeroExt.inr_smul, RingHom.id_apply]

private def dC : S →ₗ[ℚ] S where
  toFun x := TrivSqZeroExt.inl x.snd
  map_add' x y := by simp only [TrivSqZeroExt.snd_add, TrivSqZeroExt.inl_add]
  map_smul' r x := by simp only [TrivSqZeroExt.snd_smul, TrivSqZeroExt.inl_smul, RingHom.id_apply]

private theorem dK_apply (x : S) :
    dK x = TrivSqZeroExt.inr (Polynomial.derivative x.fst) := rfl

private theorem dC_apply (x : S) : dC x = TrivSqZeroExt.inl x.snd := rfl

private theorem dK_even_succ (n : ℕ) (r : ℚ) :
    dK (evenTerm (n + 1) r) = oddTerm n (r * (n + 1)) := by
  simp [dK_apply, evenTerm, oddTerm, Polynomial.derivative_monomial_succ]

private theorem dC_odd (n : ℕ) (r : ℚ) : dC (oddTerm n r) = evenTerm n r := rfl

private def exampleK : CDGA ℚ where
  graded := sGraded
  d := dK
  d_mem := by
    intro i x hx
    change dK x ∈ sGrade (i + 1)
    rcases cases_grade hx with rfl | ⟨n, r, rfl, rfl⟩ | ⟨n, r, rfl, rfl⟩
    · simp
    · cases n with
      | zero => simp [dK_apply, evenTerm, Polynomial.monomial_zero_left]
      | succ n =>
        rw [dK_even_succ,
          show -2 * ((n + 1 : ℕ) : ℤ) + 1 = -2 * (n : ℤ) - 1 by push_cast; ring]
        exact odd_mem _ _
    · simp [dK_apply, oddTerm]
  d_sq := by
    intro x
    change S at x
    change dK (dK x) = 0
    rw [dK_apply, dK_apply, TrivSqZeroExt.fst_inr, map_zero, TrivSqZeroExt.inr_zero]
  leibniz := by
    intro i x y hx
    change S at x y
    change dK (x * y) = dK x * y + (-1 : ℚ) ^ i • (x * dK y)
    rcases cases_grade hx with rfl | ⟨n, r, rfl, rfl⟩ | ⟨n, r, rfl, rfl⟩
    · simp
    · rw [sign_even, one_smul]
      apply TrivSqZeroExt.ext
      · simp [dK_apply, evenTerm]
      · simp [dK_apply, evenTerm, TrivSqZeroExt.snd_mul, Polynomial.derivative_mul, smul_eq_mul, mul_comm, add_comm]
    · apply TrivSqZeroExt.ext
      · simp [dK_apply, oddTerm]
      · simp [dK_apply, oddTerm]

private def exampleC : CDGA ℚ where
  graded := sGraded
  d := dC
  d_mem := by
    intro i x hx
    change dC x ∈ sGrade (i + 1)
    rcases cases_grade hx with rfl | ⟨n, r, rfl, rfl⟩ | ⟨n, r, rfl, rfl⟩
    · simp
    · simp [dC_apply, evenTerm]
    · rw [dC_odd, sub_add_cancel]
      exact even_mem _ _
  d_sq := by
    intro x
    change S at x
    change dC (dC x) = 0
    rw [dC_apply, dC_apply, TrivSqZeroExt.snd_inl, TrivSqZeroExt.inl_zero]
  leibniz := by
    intro i x y hx
    change S at x y
    change dC (x * y) = dC x * y + (-1 : ℚ) ^ i • (x * dC y)
    rcases cases_grade hx with rfl | ⟨n, r, rfl, rfl⟩ | ⟨n, r, rfl, rfl⟩
    · simp
    · rw [sign_even, one_smul]
      apply TrivSqZeroExt.ext
      · simp [dC_apply, evenTerm, TrivSqZeroExt.snd_mul, smul_eq_mul]
      · simp [dC_apply, evenTerm, TrivSqZeroExt.snd_mul]
    · rw [sign_odd, neg_smul, one_smul]
      apply TrivSqZeroExt.ext
      · simp [dC_apply, oddTerm, TrivSqZeroExt.snd_mul, smul_eq_mul, mul_comm]
      · simp [dC_apply, oddTerm, TrivSqZeroExt.snd_mul, smul_eq_mul, mul_comm]

private theorem acyclic_exampleK : Acyclic exampleK := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx _
    rcases cases_grade hx with rfl | ⟨n, r, hn, rfl⟩ | ⟨n, r, hn, rfl⟩
    · exact ⟨0, 0, Submodule.zero_mem _, by change 0 = algebraMap ℚ S 0 + dK 0; simp⟩
    · have : n = 0 := by omega
      subst n
      exact ⟨r, 0, Submodule.zero_mem _, by
        change evenTerm 0 r = algebraMap ℚ S r + dK 0
        rw [even_zero_eq, map_zero, add_zero]⟩
    · omega
  · intro r y _ h
    have h' := congrArg (fun x : S => x.fst.coeff 0) h
    change (Polynomial.C r).coeff 0 = (0 : P).coeff 0 at h'
    simpa using h'
  · intro i hi x hx hdx
    change dK x = 0 at hdx
    rcases cases_grade hx with rfl | ⟨n, r, rfl, rfl⟩ | ⟨n, r, rfl, rfl⟩
    · exact ⟨0, Submodule.zero_mem _, (map_zero _).symm⟩
    · cases n with
      | zero => exact (hi (by norm_num)).elim
      | succ n =>
        rw [dK_even_succ] at hdx
        have h' := congrArg (fun x : S => x.snd.coeff n) hdx
        have hr : r * ((n : ℚ) + 1) = 0 := by simpa [oddTerm] using h'
        have hn : (n : ℚ) + 1 ≠ 0 := by positivity
        have hr0 : r = 0 := (mul_eq_zero.mp hr).resolve_right hn
        subst r
        exact ⟨0, Submodule.zero_mem _, by change evenTerm _ 0 = dK 0; simp [evenTerm]⟩
    · have hn : (n : ℚ) + 1 ≠ 0 := by positivity
      refine ⟨evenTerm (n + 1) (r / ((n : ℚ) + 1)), ?_, ?_⟩
      · change evenTerm (n + 1) (r / ((n : ℚ) + 1)) ∈ sGrade (-2 * (n : ℤ) - 1 - 1)
        rw [show -2 * (n : ℤ) - 1 - 1 = -2 * ((n + 1 : ℕ) : ℤ) by push_cast; ring]
        exact even_mem _ _
      · change oddTerm n r = dK (evenTerm (n + 1) (r / ((n : ℚ) + 1)))
        rw [dK_even_succ, div_mul_cancel₀ _ hn]

private def qBasis : Module.Basis Unit ℚ ℚ := Module.Basis.singleton Unit ℚ
private def qDegree (_ : Unit) : ℤ := 0
private theorem qDegree_injective : Function.Injective qDegree :=
  fun _ _ _ => Subsingleton.elim _ _

private def qGrade := basisGrade qBasis qDegree

private theorem q_mem_zero (x : ℚ) : x ∈ qGrade 0 := by
  have h : qBasis () ∈ qGrade 0 := basis_mem_grade qBasis qDegree ()
  have hs := Submodule.smul_mem (qGrade 0) x h
  simpa [qBasis] using hs

private theorem q_cases {i : ℤ} {x : ℚ} (hx : x ∈ qGrade i) : x = 0 ∨ i = 0 := by
  rcases mem_basisGrade qBasis qDegree_injective hx with h | ⟨j, _, hj, _⟩
  · exact Or.inl h
  · exact Or.inr hj.symm

private def qGraded : GradedCommAlg ℚ where
  carrier := ℚ
  grade := qGrade
  grading := {
    toDecomposition := basisDecomposition qBasis qDegree_injective
    one_mem := q_mem_zero 1
    mul_mem := by
      intro i j x y hx hy
      rcases q_cases hx with rfl | rfl <;> rcases q_cases hy with rfl | rfl
      all_goals first | simp only [zero_mul, mul_zero, Submodule.zero_mem] | exact q_mem_zero _ }
  gradedComm := by
    intro i j x y hx hy
    rcases q_cases hx with rfl | rfl
    · simp
    · simp [mul_comm]

private def exampleQ : CDGA ℚ where
  graded := qGraded
  d := 0
  d_mem := by intros; exact Submodule.zero_mem _
  d_sq := by intros; rfl
  leibniz := by intros; simp

private def unitInclusion : Hom exampleQ exampleC := by
  refine ⟨{ Algebra.ofId ℚ S with map_mem := ?_ }, ?_⟩
  · intro i x hx
    change ℚ at x
    change algebraMap ℚ S x ∈ sGrade i
    rcases q_cases hx with rfl | rfl
    · simp
    · rw [← even_zero_eq]
      simpa using even_mem 0 x
  · intro x
    change ℚ at x
    change algebraMap ℚ S 0 = dC (algebraMap ℚ S x)
    simp [dC_apply, TrivSqZeroExt.algebraMap_eq_inl']

private def idHom {k : Type*} [Field k] (B : CDGA k) : Hom B B :=
  ⟨GradedAlgHom.id k B.graded.grade, fun _ => rfl⟩

private theorem comp_idHom {k : Type*} [Field k] {A B : CDGA k} (f : Hom A B) :
    f.comp (idHom A) = f := by
  exact Subtype.ext (GradedAlgHom.comp_id _)

private def pointForms {k : Type*} [Field k] (B : CDGA k) : SimplexForms B 0 where
  obj := B
  incl := idHom B
  coord := fun _ => 1
  coord_mem := fun _ => SetLike.one_mem_graded B.graded.grade
  sum_coord := by simp
  universal := by
    intro D g t ht hs
    have h0 : t 0 = 1 := by simpa [Fin.sum_univ_one] using hs
    refine ⟨g, ⟨comp_idHom _, ?_⟩, ?_⟩
    · intro i
      have hi : i = 0 := Fin.eq_zero i
      subst i
      rw [map_one, h0]
    · intro f hf
      simpa only [comp_idHom] using hf.1

universe u v

-- Lift the scalar and carrier universes independently.

local instance liftAlgebra (R : Type) [Ring R] [Algebra ℚ R] :
    Algebra (ULift.{u} ℚ) (ULift.{v} R) where
  smul r x := ⟨r.down • x.down⟩
  algebraMap := (ULift.ringEquiv : ULift.{v} R ≃+* R).symm.toRingHom.comp
    ((algebraMap ℚ R).comp (ULift.ringEquiv : ULift.{u} ℚ ≃+* ℚ).toRingHom)
  commutes' r x := congrArg ULift.up (Algebra.commutes r.down x.down)
  smul_def' r x := congrArg ULift.up (Algebra.smul_def r.down x.down)

private def liftGrade (A : GradedCommAlg ℚ) (i : ℤ) :
    Submodule (ULift.{u} ℚ) (ULift.{v} A) where
  carrier := {x | x.down ∈ A.grade i}
  zero_mem' := Submodule.zero_mem _
  add_mem' := fun hx hy => Submodule.add_mem _ hx hy
  smul_mem' r _ hx := Submodule.smul_mem _ r.down hx

private def gradeDown (A : GradedCommAlg ℚ) (i : ℤ) :
    liftGrade.{u,v} A i ≃+ A.grade i where
  toFun x := ⟨x.val.down, x.property⟩
  invFun x := ⟨⟨x.val⟩, x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

private abbrev liftGrading (A : GradedCommAlg ℚ) : GradedAlgebra (liftGrade.{u,v} A) where
  one_mem := SetLike.one_mem_graded A.grade
  mul_mem i j x y hx hy := by
    change x.down * y.down ∈ A.grade (i + j)
    exact SetLike.mul_mem_graded (show x.down ∈ A.grade i from hx)
      (show y.down ∈ A.grade j from hy)
  toDecomposition := by
    let E := DirectSum.congrAddEquiv (gradeDown.{u,v} A)
    let down : ULift.{v} A ≃+ A := ULift.ringEquiv.toAddEquiv
    have h :
        down.toAddMonoidHom.comp (DirectSum.coeAddMonoidHom (liftGrade.{u,v} A)) =
        (DirectSum.coeAddMonoidHom A.grade).comp E.toAddMonoidHom := by
      apply DirectSum.addHom_ext
      intro i x
      simp only [AddMonoidHom.comp_apply, DirectSum.coeAddMonoidHom_of,
        E, DirectSum.coe_congrAddEquiv, DirectSum.map_of]
      rfl
    refine {
      decompose' := fun x => E.symm (DirectSum.decompose A.grade x.down)
      left_inv := ?_
      right_inv := ?_ }
    · intro x
      apply down.injective
      change (down.toAddMonoidHom.comp (DirectSum.coeAddMonoidHom (liftGrade.{u,v} A)))
          (E.symm (DirectSum.decompose A.grade x.down)) = x.down
      rw [h, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom, E.apply_symm_apply]
      exact (DirectSum.decompose A.grade).left_inv _
    · intro a
      apply E.injective
      change E (E.symm (DirectSum.decompose A.grade
        ((down.toAddMonoidHom.comp (DirectSum.coeAddMonoidHom (liftGrade.{u,v} A))) a))) = E a
      rw [E.apply_symm_apply, h, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom]
      exact (DirectSum.decompose A.grade).right_inv _

private def liftGraded (A : GradedCommAlg ℚ) : GradedCommAlg.{u,v} (ULift.{u} ℚ) where
  carrier := ULift.{v} A
  algebra := liftAlgebra A
  grade := liftGrade.{u,v} A
  grading := liftGrading A
  gradedComm := by
    intro i j x y hx hy
    apply ULift.down_injective
    change x.down * y.down = (((-1 : ULift.{u} ℚ) ^ (i * j)).down) • (y.down * x.down)
    rw [show ((-1 : ULift.{u} ℚ) ^ (i * j)).down = (-1 : ℚ) ^ (i * j) from
      map_zpow₀ (ULift.ringEquiv : ULift.{u} ℚ ≃+* ℚ) (-1) (i * j)]
    exact A.gradedComm i j _ _ hx hy

private def liftCDGA (A : CDGA ℚ) : CDGA.{u,v} (ULift.{u} ℚ) where
  graded := liftGraded A.graded
  d := {
    toFun := fun x => ⟨A.d x.down⟩
    map_add' := fun x y => congrArg ULift.up (A.d.map_add x.down y.down)
    map_smul' := fun r x => congrArg ULift.up (A.d.map_smul r.down x.down) }
  d_mem := fun i x hx => A.d_mem i x.down hx
  d_sq := fun x => congrArg ULift.up (A.d_sq x.down)
  leibniz := by
    intro i x y hx
    apply ULift.down_injective
    change A.d (x.down * y.down) = A.d x.down * y.down +
      (((-1 : ULift.{u} ℚ) ^ i).down) • (x.down * A.d y.down)
    rw [show ((-1 : ULift.{u} ℚ) ^ i).down = (-1 : ℚ) ^ i from
      map_zpow₀ (ULift.ringEquiv : ULift.{u} ℚ ≃+* ℚ) (-1) i]
    exact A.leibniz i _ _ hx

private def liftHom {A B : CDGA ℚ} (f : Hom A B) :
    Hom (liftCDGA.{u,v} A) (liftCDGA.{u,v} B) := by
  refine ⟨{ toFun := fun x => ⟨f.val x.down⟩
            map_one' := congrArg ULift.up (map_one f.val)
            map_mul' := fun x y => congrArg ULift.up (map_mul f.val x.down y.down)
            map_zero' := congrArg ULift.up (map_zero f.val)
            map_add' := fun x y => congrArg ULift.up (map_add f.val x.down y.down)
            commutes' := fun r => congrArg ULift.up (AlgHom.commutes f.val.toAlgHom r.down)
            map_mem := fun hx => f.val.map_mem hx },
    fun x => congrArg ULift.up (f.property x.down)⟩

private theorem liftAcyclic {A : CDGA ℚ} (h : Acyclic A) : Acyclic (liftCDGA.{u,v} A) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx hd
    obtain ⟨r, y, hy, he⟩ := h.1 x.down hx (congrArg ULift.down hd)
    exact ⟨⟨r⟩, ⟨y⟩, hy, congrArg ULift.up he⟩
  · intro r y hy he
    exact congrArg ULift.up (h.2.1 r.down y.down hy (congrArg ULift.down he))
  · intro i hi x hx hd
    obtain ⟨y, hy, he⟩ := h.2.2 i hi x.down hx (congrArg ULift.down hd)
    exact ⟨⟨y⟩, hy, congrArg ULift.up he⟩

private theorem unit_tensor_inclusion :
    IsGradedTensorInclusion (liftHom.{u,v} unitInclusion) (liftCDGA.{u,v} exampleK) := by
  let k := ULift.{u} ℚ
  let A := liftCDGA.{u,v} exampleQ
  let C := liftCDGA.{u,v} exampleC
  let K := liftCDGA.{u,v} exampleK
  let f := liftHom.{u,v} unitInclusion
  let g : GradedAlgHom k K.graded.grade C.graded.grade :=
    GradedAlgHom.id k K.graded.grade
  refine ⟨g, ?_⟩
  let e : A ≃ₗ[k] k := {
    toFun := fun x => ⟨x.down⟩
    invFun := fun r => ⟨r.down⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  let E := (TensorProduct.congr e (LinearEquiv.refl k C)).trans (TensorProduct.lid k C)
  have he :
      (TensorProduct.lift (LinearMap.mul k C)).comp
        (TensorProduct.map f.val.toAlgHom.toLinearMap g.toAlgHom.toLinearMap) =
      E.toLinearMap := by
    apply TensorProduct.ext'
    intro x y
    rw [LinearMap.comp_apply, TensorProduct.map_tmul, TensorProduct.lift.tmul]
    change C at y
    change algebraMap k C (e x) * y = E (x ⊗ₜ[k] y)
    rw [LinearEquiv.trans_apply, TensorProduct.congr_tmul, TensorProduct.lid_tmul]
    exact (Algebra.smul_def (e x) y).symm
  change Function.Bijective ((TensorProduct.lift (LinearMap.mul k C)).comp
    (TensorProduct.map f.val.toAlgHom.toLinearMap g.toAlgHom.toLinearMap))
  rw [he]
  exact E.bijective

private theorem no_vertex_lift : ¬ IsTrivialKanFibration (liftHom.{u,v} unitInclusion) (liftCDGA.{u,v} exampleQ) := by
  let Q := liftCDGA.{u,v} exampleQ
  intro h
  let X (m : ℕ) (hm : m ≤ 0) : SimplexForms Q m := by
    have : m = 0 := Nat.eq_zero_of_le_zero hm
    subst m
    exact pointForms Q
  obtain ⟨a, _, _⟩ :=
    h 0 X (idHom Q) (fun m hm _ => (Nat.not_lt_zero m hm).elim)
      (fun m hm _ => (Nat.not_lt_zero m hm).elim)
      (fun l _ hl _ _ _ => (Nat.not_lt_zero l hl).elim)
  change Hom (liftCDGA.{u,v} exampleC) Q at a
  let z : liftCDGA.{u,v} exampleC := ⟨oddTerm 0 1⟩
  have hh := a.property z
  have hu : (liftCDGA.{u,v} exampleC).d z = 1 := by
    apply ULift.down_injective
    change dC (oddTerm 0 1) = 1
    rw [dC_odd, even_zero_eq, map_one]
  rw [hu, map_one] at hh
  exact (one_ne_zero : (1 : ℚ) ≠ 0) (congrArg ULift.down hh)

local instance : CharZero (ULift.{u} ℚ) :=
  ⟨fun _ _ h => Nat.cast_injective (R := ℚ) (congrArg ULift.down h)⟩

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_247953.main) := by
  intro h
  exact no_vertex_lift (h (ULift ℚ) (liftCDGA exampleQ) (liftCDGA exampleQ)
    (liftCDGA exampleC) (liftCDGA exampleK) (liftHom unitInclusion)
    (liftAcyclic acyclic_exampleK) unit_tensor_inclusion)
