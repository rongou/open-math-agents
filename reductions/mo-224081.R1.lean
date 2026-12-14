import OMAStatements.S_mo_224081

/-!
Credit: @bigdegenenergy.

For upper triangular two-by-two matrices, the diagonal projection is a ring
homomorphism onto a product of reduced rings and has a square-zero kernel.
The diagonal section thus gives an exact splitting. The other hypothesis is
restricted to rings having no such triangular presentation.
-/

namespace OMA.R_mo_224081_R1

universe u v

open OMA.S_mo_224081 (IsNilElem nilRadical)

/-- In the triangular case we identify the nilradical as well as splitting it.
Neither torsion-freeness nor finite rank is needed for this exact splitting. -/
def H1 : Prop :=
  ∀ (R : Type) [NonUnitalRing R] (A : Type) [CommRing A] [IsReduced A]
    (e : R ≃+* ↥(Matrix.blockTriangularSubalgebra A A (id : Fin 2 → Fin 2))),
    (∀ x : R, x ∈ nilRadical R ↔
      Matrix.diag (↑(e x) : Matrix (Fin 2) (Fin 2) A) = 0) ∧
    ∃ S : NonUnitalSubring R,
      (∀ x ∈ S, x ∈ nilRadical R → x = 0) ∧
      ∀ r : R, ∃ s ∈ S, ∃ t ∈ nilRadical R, r = s + t

/-- The quasi-splitting problem for the complementary class. -/
def H2 : Prop :=
  ∀ (R : Type) [NonUnitalRing R],
    (∀ (A : Type) [CommRing A] [IsReduced A],
      IsEmpty (R ≃+* ↥(Matrix.blockTriangularSubalgebra A A (id : Fin 2 → Fin 2)))) →
    (∀ (n : ℤ) (x : R), n • x = 0 → n = 0 ∨ x = 0) →
    Module.rank ℤ R < Cardinal.aleph0 →
    ∃ S : NonUnitalSubring R,
      (∀ x ∈ S, x ∈ nilRadical R → x = 0) ∧
      ∃ n : ℕ, 0 < n ∧ ∀ r : R, ∃ s ∈ S, ∃ t ∈ nilRadical R, n • r = s + t

lemma nilRadical_eq_zero_fiber {R D : Type u} [NonUnitalRing R] [Ring D]
    [IsReduced D] (f : R →ₙ+* D) (hnil : ∀ x, f x = 0 → x * x = 0) (x : R) :
    x ∈ nilRadical R ↔ f x = 0 := by
  constructor
  · rintro ⟨I, hx, hI⟩
    obtain ⟨k, hk⟩ := hI x hx
    have hpow (j : ℕ) : f ((fun y => x * y)^[j] x) = f x ^ (j + 1) := by
      induction j with
      | zero => simp
      | succ j ih =>
        rw [Function.iterate_succ_apply']
        rw [map_mul, ih]
        exact (pow_succ' (f x) (j + 1)).symm
    exact eq_zero_of_pow_eq_zero (by simpa only [hk, map_zero] using (hpow k).symm)
  · intro hx
    refine ⟨TwoSidedIdeal.ker f, (TwoSidedIdeal.mem_ker f).mpr hx, ?_⟩
    intro y hy
    exact ⟨1, hnil y ((TwoSidedIdeal.mem_ker f).mp hy)⟩

private lemma splitting_of_section {R D : Type u} [NonUnitalRing R] [NonUnitalRing D]
    (f : R →ₙ+* D) (g : D →ₙ+* R) (hfg : ∀ d, f (g d) = d)
    (hker : ∀ x, x ∈ nilRadical R ↔ f x = 0) :
    ∃ S : NonUnitalSubring R,
      (∀ x ∈ S, x ∈ nilRadical R → x = 0) ∧
      ∀ r : R, ∃ s ∈ S, ∃ t ∈ nilRadical R, r = s + t := by
  refine ⟨g.range, ?_, ?_⟩
  · intro x hx hxnil
    obtain ⟨d, rfl⟩ := NonUnitalRingHom.mem_range.mp hx
    have hd : d = 0 := (hfg d).symm.trans ((hker _).mp hxnil)
    simp [hd]
  · intro r
    refine ⟨g (f r), g.mem_range_self _, r - g (f r), (hker _).mpr ?_, ?_⟩
    · rw [map_sub, hfg, sub_self]
    · rw [add_comm, sub_add_cancel]

/-- The triangular hypothesis is proved independently of the remainder. -/
theorem triangular_case : H1 := by
  intro R _ A _ _ e
  let T := Matrix.blockTriangularSubalgebra A A (id : Fin 2 → Fin 2)
  let M (x : R) : Matrix (Fin 2) (Fin 2) A := (e x : T)
  have below (x : R) : M x 1 0 = 0 := by
    have ht : (M x).IsUpperTriangular := Matrix.mem_blockTriangularSubalgebra.mp (e x).property
    exact ht (show (0 : Fin 2) < 1 by decide)
  have mmul (x y : R) (i j : Fin 2) :
      M (x * y) i j = M x i 0 * M y 0 j + M x i 1 * M y 1 j := by
    have he : M (x * y) = M x * M y := congrArg Subtype.val (map_mul e x y)
    rw [he, Matrix.mul_apply, Fin.sum_univ_two]
  let f : R →ₙ+* A × A :=
    { toFun := fun x => (M x 0 0, M x 1 1)
      map_zero' := by simp [M]
      map_add' := by simp [M, map_add]
      map_mul' := fun x y => by
        change (M (x * y) 0 0, M (x * y) 1 1) = (M x 0 0 * M y 0 0, M x 1 1 * M y 1 1)
        simp [mmul, below] }
  let d (a : A × A) : Fin 2 → A := fun i => if i = 0 then a.1 else a.2
  let D (a : A × A) : T :=
    ⟨Matrix.diagonal (d a), Matrix.mem_blockTriangularSubalgebra.mpr
      (Matrix.blockTriangular_diagonal (d a))⟩
  let g : A × A →ₙ+* R :=
    { toFun := fun a => e.symm (D a)
      map_zero' := by
        change e.symm (D 0) = 0
        rw [← map_zero e.symm]
        congr 1
        apply Subtype.ext
        change Matrix.diagonal (d 0) = 0
        simp [d]
      map_add' := fun a b => by
        change e.symm (D (a + b)) = e.symm (D a) + e.symm (D b)
        rw [← map_add]
        congr 1
        apply Subtype.ext
        change Matrix.diagonal (d (a + b)) = Matrix.diagonal (d a) + Matrix.diagonal (d b)
        rw [Matrix.diagonal_add]
        congr 1
        funext i
        by_cases hi : i = 0 <;> simp [d, hi]
      map_mul' := fun a b => by
        change e.symm (D (a * b)) = e.symm (D a) * e.symm (D b)
        rw [← map_mul]
        congr 1
        apply Subtype.ext
        change Matrix.diagonal (d (a * b)) = Matrix.diagonal (d a) * Matrix.diagonal (d b)
        rw [Matrix.diagonal_mul_diagonal]
        congr 1
        funext i
        by_cases hi : i = 0 <;> simp [d, hi] }
  have hfg (a : A × A) : f (g a) = a := by
    change (M (e.symm (D a)) 0 0, M (e.symm (D a)) 1 1) = a
    simp [M, D, d]
  have hdiag (x : R) : f x = 0 ↔ Matrix.diag (M x) = 0 := by
    constructor
    · intro hx
      have h0 : M x 0 0 = 0 := congrArg Prod.fst hx
      have h1 : M x 1 1 = 0 := congrArg Prod.snd hx
      funext i
      fin_cases i
      · exact h0
      · exact h1
    · intro hx
      exact Prod.ext (congrFun hx 0) (congrFun hx 1)
  have hnil (x : R) (hx : f x = 0) : x * x = 0 := by
    have h0 : M x 0 0 = 0 := congrArg Prod.fst hx
    have h1 : M x 1 1 = 0 := congrArg Prod.snd hx
    have hm : M (x * x) = 0 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [mmul, below, h0, h1]
    apply e.injective
    rw [map_zero]
    exact Subtype.ext hm
  have hker := nilRadical_eq_zero_fiber f hnil
  exact ⟨fun x => (hker x).trans (hdiag x), splitting_of_section f g hfg hker⟩

private lemma combine_cases : H1 → H2 →
    (∀ (R : Type) [NonUnitalRing R],
      (∀ (n : ℤ) (x : R), n • x = 0 → n = 0 ∨ x = 0) →
      Module.rank ℤ R < Cardinal.aleph0 →
      ∃ S : NonUnitalSubring R,
        (∀ x ∈ S, x ∈ nilRadical R → x = 0) ∧
        ∃ n : ℕ, 0 < n ∧ ∀ r : R, ∃ s ∈ S, ∃ t ∈ nilRadical R, n • r = s + t) := by
  classical
  intro h₁ h₂ R instR htf hrank
  by_cases h : ∃ (A : Type) (a : CommRing A),
      letI := a
      IsReduced A ∧ Nonempty (R ≃+* ↥(Matrix.blockTriangularSubalgebra A A (id : Fin 2 → Fin 2)))
  · obtain ⟨A, a, ha, ⟨e⟩⟩ := h
    obtain ⟨S, hS, hsplit⟩ := (@h₁ R instR A a ha e).2
    refine ⟨S, hS, 1, Nat.one_pos, fun r => ?_⟩
    simpa only [one_nsmul] using hsplit r
  · refine @h₂ R instR (fun A a ha => ?_) htf hrank
    exact ⟨fun e => h ⟨A, a, ha, ⟨e⟩⟩⟩

open scoped TensorProduct

/-- Rationalization embeds the additive group into a finite-dimensional
rational vector space, so the ring has a model in `Type 0`. -/
private lemma countable_of_rank {R : Type u} [NonUnitalRing R]
    (htf : ∀ (n : ℤ) (x : R), n • x = 0 → n = 0 ∨ x = 0)
    (hr : Module.rank ℤ R < Cardinal.aleph0) : Countable R := by
  let f : R →ₗ[ℤ] ℚ ⊗[ℤ] R := TensorProduct.mk ℤ ℚ R 1
  letI : IsLocalizedModule (nonZeroDivisors ℤ) f :=
    IsLocalization.tensorProduct_isLocalizedModule (nonZeroDivisors ℤ) ℚ
  have hf : Function.Injective f := by
    apply (IsLocalizedModule.injective_iff_isRegular (S := nonZeroDivisors ℤ) (f := f)).mpr
    intro c
    apply IsSMulRegular.of_right_eq_zero_of_smul
    intro x hx
    exact (htf c x hx).resolve_left (mem_nonZeroDivisors_iff_ne_zero.mp c.property)
  have hq : Module.rank ℚ (ℚ ⊗[ℤ] R) < Cardinal.aleph0 := by
    rw [IsFractionRing.rank_right_eq (R := ℤ) (S := ℚ),
      IsLocalizedModule.rank_eq (p := nonZeroDivisors ℤ) le_rfl f]
    exact hr
  letI : Module.Finite ℚ (ℚ ⊗[ℤ] R) := Module.rank_lt_aleph0_iff.mp hq
  letI : Countable (ℚ ⊗[ℤ] R) := Finsupp.Countable.of_moduleFinite (R := ℚ)
  exact hf.countable

private lemma nilRadical_pullback {R : Type u} {B : Type v}
    [NonUnitalRing R] [NonUnitalRing B] (f : R →ₙ+* B)
    (hf : Function.Injective f) {x : R} (hx : f x ∈ nilRadical B) :
    x ∈ nilRadical R := by
  obtain ⟨I, hx, hI⟩ := hx
  refine ⟨I.comap f, (TwoSidedIdeal.mem_comap f).mpr hx, ?_⟩
  intro y hy
  obtain ⟨k, hk⟩ := hI (f y) ((TwoSidedIdeal.mem_comap f).mp hy)
  have hiter (j : ℕ) : f ((fun z => y * z)^[j] y) = (fun z => f y * z)^[j] (f y) := by
    induction j with
    | zero => rfl
    | succ j ih =>
      simp only [Function.iterate_succ_apply', map_mul, ih]
  exact ⟨k, hf (by rw [hiter, hk, map_zero])⟩

theorem main : H1 → H2 → type_of% @OMA.S_mo_224081.main := by
  intro h₁ h₂ R _ htf hrank
  letI : Countable R := countable_of_rank htf hrank
  letI : Small.{0} R := Countable.toSmall R
  let B := Shrink.{0} R
  let e : B ≃+* R := Shrink.ringEquiv R
  have htfB (n : ℤ) (x : B) (hx : n • x = 0) : n = 0 ∨ x = 0 := by
    have he : n • e x = 0 := by rw [← map_zsmul, hx, map_zero]
    refine (htf n (e x) he).imp_right fun hz => e.injective ?_
    rw [map_zero, hz]
  have hrankB : Module.rank ℤ B < Cardinal.aleph0 := by
    have he := e.toAddEquiv.toIntLinearEquiv.lift_rank_eq
    refine Cardinal.lift_lt.mp ?_
    rw [he, Cardinal.lift_aleph0]
    simpa using hrank
  obtain ⟨S, hS, n, hn, hs⟩ := combine_cases h₁ h₂ B htfB hrankB
  have hnil (x : R) : e.symm x ∈ nilRadical B ↔ x ∈ nilRadical R := by
    constructor
    · exact nilRadical_pullback (e.symm : R →ₙ+* B) e.symm.injective
    · intro hx
      exact nilRadical_pullback (e : B →ₙ+* R) e.injective (by simpa using hx)
  refine ⟨S.comap (e.symm : R →ₙ+* B), ?_, n, hn, ?_⟩
  · intro x hx hxn
    apply e.symm.injective
    rw [map_zero]
    exact hS _ hx ((hnil _).mpr hxn)
  · intro r
    obtain ⟨s, hsm, t, htm, hst⟩ := hs (e.symm r)
    refine ⟨e s, ?_, e t, (hnil _).mp (by simpa using htm), ?_⟩
    · change e.symm (e s) ∈ S
      simpa using hsm
    · simpa only [map_nsmul, map_add, e.apply_symm_apply] using congrArg e hst

end OMA.R_mo_224081_R1
