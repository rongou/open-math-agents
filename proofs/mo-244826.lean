import OMAStatements.S_mo_244826
import Mathlib


namespace OMA.Aux244826
open OMA.S_mo_244826 Polynomial
open scoped TensorProduct

lemma base_sq_ne (a : Base) : a * a ≠ -1 := by
  intro h
  have h1 := congrArg HahnSeries.leadingCoeff h
  rw [HahnSeries.leadingCoeff_mul] at h1
  have : (-1 : Base) = HahnSeries.C (-1 : ZMod 3) := by simp
  have h2 : (HahnSeries.C (-1 : ZMod 3) : Base).leadingCoeff = -1 := by
    rw [HahnSeries.leadingCoeff_eq, HahnSeries.order_C]; simp
  rw [this, h2] at h1
  generalize a.leadingCoeff = x at h1
  revert h1; revert x; decide

lemma two_ne_zero_closure : (2 : Closure) ≠ 0 := by
  have h2 : (2 : Base) ≠ 0 := by
    rw [← map_ofNat (HahnSeries.C (Γ := ℤ) (R := ZMod 3)) 2]; intro h
    have := congrArg (fun s => HahnSeries.coeff s 0) h
    simp at this
    revert this; decide
  intro h; apply h2
  have : algebraMap Base Closure 2 = 0 := by rw [map_ofNat]; exact h
  exact (FaithfulSMul.algebraMap_injective Base Closure) (this.trans (map_zero _).symm)

lemma exists_iC : ∃ x : Closure, x ^ 2 = -1 := by
  obtain ⟨x, hx⟩ := IsSepClosed.exists_root (X ^ 2 - C (-1 : Closure))
    (by rw [degree_X_pow_sub_C (by norm_num)]; norm_num)
    (separable_X_pow_sub_C (-1) (by exact_mod_cast two_ne_zero_closure) (by norm_num))
  refine ⟨x, ?_⟩
  simp [IsRoot] at hx
  linear_combination hx

noncomputable def iC : Closure := Classical.choose exists_iC

lemma iC_sq : iC ^ 2 = -1 := Classical.choose_spec exists_iC

lemma iC_mul : iC * iC = -1 := by rw [← sq, iC_sq]

lemma iC_not_base (e : Base) : algebraMap Base Closure e ≠ iC := by
  intro h
  apply base_sq_ne e
  apply FaithfulSMul.algebraMap_injective Base Closure
  rw [map_mul, h, iC_mul, map_neg, map_one]

lemma iC_ne_neg : iC ≠ -iC := by
  intro h
  have h2 : (2 : Closure) * iC = 0 := by linear_combination h
  rcases mul_eq_zero.1 h2 with h3 | h3
  · exact two_ne_zero_closure h3
  · have := iC_mul; rw [h3] at this; simp at this

lemma gal_cases (σ : Galois) : σ iC = iC ∨ σ iC = -iC := by
  have h : σ iC * σ iC = -1 := by rw [← map_mul, iC_mul, map_neg, map_one]
  have : (σ iC - iC) * (σ iC + iC) = 0 := by linear_combination h - iC_mul
  rcases mul_eq_zero.1 this with h1 | h1
  · left; linear_combination h1
  · right; linear_combination h1

lemma irr : Irreducible (X ^ 2 + 1 : Base[X]) := by
  apply irreducible_of_degree_le_three_of_not_isRoot
  · have : (X ^ 2 + 1 : Base[X]).natDegree = 2 := by
      have := natDegree_X_pow_add_C (n := 2) (r := (1 : Base)); simpa using this
    rw [this]; decide
  · intro a ha
    simp [IsRoot] at ha
    exact base_sq_ne a (by linear_combination ha)

lemma minpoly_eq (x : Closure) (hx : x * x = -1) : minpoly Base x = X ^ 2 + 1 := by
  symm
  apply minpoly.eq_of_irreducible_of_monic irr
  · simp; linear_combination hx
  · exact monic_X_pow_add_C 1 (by norm_num)

lemma exists_sig0 : ∃ σ : Galois, σ iC = -iC := by
  have h1 := minpoly_eq iC iC_mul
  have h2 := minpoly_eq (-iC) (by rw [neg_mul_neg, iC_mul])
  have := (Normal.minpoly_eq_iff_mem_orbit (F := Base) Closure (x := -iC) (y := iC)).1
    (h2.trans h1.symm)
  obtain ⟨g, hg⟩ := this
  exact ⟨g, by simpa [AlgEquiv.smul_def] using hg⟩

lemma mem_adj {x : Closure} (hx : x ∈ IntermediateField.adjoin Base {iC}) :
    ∃ α β : Base, x = algebraMap Base Closure α + algebraMap Base Closure β * iC := by
  have hint : IsIntegral Base iC := Algebra.IsIntegral.isIntegral iC
  let pb := IntermediateField.adjoin.powerBasis hint
  have hdim : pb.dim = 2 := by
    rw [IntermediateField.adjoin.powerBasis_dim, minpoly_eq iC iC_mul]
    have := natDegree_X_pow_add_C (n := 2) (r := (1 : Base)); simpa using this
  obtain ⟨f, hf, hfy⟩ := pb.exists_eq_aeval ⟨x, hx⟩
  rw [hdim] at hf
  have hf1 : f.natDegree ≤ 1 := by omega
  rw [eq_X_add_C_of_natDegree_le_one hf1] at hfy
  refine ⟨f.coeff 0, f.coeff 1, ?_⟩
  have := congrArg (fun y : IntermediateField.adjoin Base {iC} => (y : Closure)) hfy
  simp only at this
  rw [this]
  simp [pb, IntermediateField.adjoin.powerBasis_gen]
  ring

lemma mem_fix_iff (σ : Galois) :
    σ ∈ (IntermediateField.adjoin Base {iC}).fixingSubgroup ↔ σ iC = iC := by
  rw [IntermediateField.mem_fixingSubgroup_iff]
  constructor
  · intro h; exact h iC (IntermediateField.mem_adjoin_simple_self Base iC)
  · intro h x hx
    obtain ⟨α, β, rfl⟩ := mem_adj hx
    simp [h]


section Tensor
variable {A : Type} [CommRing A] [Algebra Base A]

variable (A) in
noncomputable def TB : Module.Basis (Module.Basis.ofVectorSpaceIndex Base A) Closure (Closure ⊗[Base] A) :=
  Algebra.TensorProduct.basis Closure (Module.Basis.ofVectorSpace Base A)

set_option synthInstance.maxHeartbeats 400000 in
lemma tens_inj (p q : A) (h : (1 : Closure) ⊗ₜ[Base] p + iC ⊗ₜ[Base] q = 0) : p = 0 ∧ q = 0 := by
  classical
  let B := Module.Basis.ofVectorSpace Base A
  have hc : ∀ j, algebraMap Base Closure (B.repr p j) +
      iC * algebraMap Base Closure (B.repr q j) = 0 := by
    intro j
    have := congrArg (fun z => (TB A).repr z j) h
    simpa [TB, B, Algebra.TensorProduct.basis_repr_tmul] using this
  have hq : ∀ j, B.repr q j = 0 := by
    intro j
    by_contra hne
    apply iC_not_base (-(B.repr p j) / B.repr q j)
    have hne' : algebraMap Base Closure (B.repr q j) ≠ 0 := by
      rwa [ne_eq, map_eq_zero]
    rw [map_div₀, map_neg, div_eq_iff hne']
    linear_combination -(hc j)
  have hp : ∀ j, B.repr p j = 0 := by
    intro j; have := hc j; rw [hq j] at this; simpa using this
  exact ⟨B.repr.injective (by ext j; simp [hp]), B.repr.injective (by ext j; simp [hq])⟩

set_option synthInstance.maxHeartbeats 400000 in
lemma repr_act (σ : Galois) (z : Closure ⊗[Base] A) (j) :
    (TB A).repr (Algebra.TensorProduct.map σ.toAlgHom (AlgHom.id Base A) z) j =
      σ ((TB A).repr z j) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul x a => simp [TB, Algebra.TensorProduct.basis_repr_tmul]
  | add x y hx hy => simp [hx, hy]

lemma descent (z : Closure ⊗[Base] A)
    (hz : ∀ σ : Galois, σ iC = iC →
      Algebra.TensorProduct.map σ.toAlgHom (AlgHom.id Base A) z = z) :
    ∃ p q : A, z = (1 : Closure) ⊗ₜ[Base] p + iC ⊗ₜ[Base] q := by
  classical
  let B := Module.Basis.ofVectorSpace Base A
  have hfix : ∀ j, (TB A).repr z j ∈ IntermediateField.adjoin Base {iC} := by
    intro j
    rw [← InfiniteGalois.fixedField_fixingSubgroup (IntermediateField.adjoin Base {iC}),
      IntermediateField.mem_fixedField_iff]
    intro σ hσ
    rw [mem_fix_iff] at hσ
    rw [← repr_act, hz σ hσ]
  choose α β hαβ using fun j => mem_adj (hfix j)
  let s := ((TB A).repr z).support
  refine ⟨∑ j ∈ s, α j • B j, ∑ j ∈ s, β j • B j, ?_⟩
  have hz' : z = ∑ j ∈ s, (TB A).repr z j • (TB A) j := by
    conv_lhs => rw [← (TB A).linearCombination_repr z]
    rw [Finsupp.linearCombination_apply, Finsupp.sum]
  rw [hz', TensorProduct.tmul_sum, TensorProduct.tmul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [hαβ j, TB, Algebra.TensorProduct.basis_apply, TensorProduct.smul_tmul', smul_eq_mul,
    mul_one, TensorProduct.add_tmul, Algebra.algebraMap_eq_smul_one (α j),
    ← Algebra.smul_def, TensorProduct.smul_tmul, TensorProduct.smul_tmul]

set_option synthInstance.maxHeartbeats 400000 in
lemma nf_mul (p q r s : A) :
    ((1 : Closure) ⊗ₜ[Base] p + iC ⊗ₜ[Base] q) * ((1 : Closure) ⊗ₜ[Base] r + iC ⊗ₜ[Base] s) =
      (1 : Closure) ⊗ₜ[Base] (p * r - q * s) + iC ⊗ₜ[Base] (p * s + q * r) := by
  simp only [add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, iC_mul,
    TensorProduct.tmul_sub, TensorProduct.tmul_add, TensorProduct.neg_tmul]
  abel

set_option synthInstance.maxHeartbeats 400000 in
lemma nf_eq {p q r s : A}
    (h : (1 : Closure) ⊗ₜ[Base] p + iC ⊗ₜ[Base] q = (1 : Closure) ⊗ₜ[Base] r + iC ⊗ₜ[Base] s) :
    p = r ∧ q = s := by
  have := tens_inj (p - r) (q - s) (by
    rw [TensorProduct.tmul_sub, TensorProduct.tmul_sub]; linear_combination h)
  exact ⟨sub_eq_zero.1 this.1, sub_eq_zero.1 this.2⟩

lemma act_nf (σ : Galois) (p q : A) :
    Algebra.TensorProduct.map σ.toAlgHom (AlgHom.id Base A)
      ((1 : Closure) ⊗ₜ[Base] p + iC ⊗ₜ[Base] q) = (1 : Closure) ⊗ₜ[Base] p + σ iC ⊗ₜ[Base] q := by
  simp

noncomputable def Tu (X Y : A) (hXY : X * X + Y * Y = 1) : (Closure ⊗[Base] A)ˣ where
  val := (1 : Closure) ⊗ₜ[Base] X + iC ⊗ₜ[Base] Y
  inv := (1 : Closure) ⊗ₜ[Base] X + iC ⊗ₜ[Base] (-Y)
  val_inv := by
    rw [nf_mul, show X * X - Y * -Y = 1 by linear_combination hXY,
      show X * -Y + Y * X = 0 by ring]
    simp [Algebra.TensorProduct.one_def]
  inv_val := by
    rw [nf_mul, show X * X - -Y * Y = 1 by linear_combination hXY,
      show X * Y + -Y * X = 0 by ring]
    simp [Algebra.TensorProduct.one_def]

variable (X Y : A) (hXY : X * X + Y * Y = 1)

lemma act_Tu_fix (σ : Galois) (h : σ iC = iC) : act σ (Tu X Y hXY) = Tu X Y hXY := by
  ext
  simp [act, Tu, h]

lemma act_Tu_neg (σ : Galois) (h : σ iC = -iC) : act σ (Tu X Y hXY) = (Tu X Y hXY)⁻¹ := by
  ext
  simp [act, Tu, h, Units.inv_mk, TensorProduct.neg_tmul, TensorProduct.tmul_neg]

open scoped Classical in
noncomputable def coc (σ : Galois) : (Closure ⊗[Base] A)ˣ :=
  if σ iC = iC then 1 else Tu X Y hXY

lemma isOpen_S : IsOpen {σ : Galois | σ iC = iC} := by
  have hint : IsIntegral Base iC := Algebra.IsIntegral.isIntegral iC
  have := IntermediateField.adjoin.finiteDimensional hint
  have : {σ : Galois | σ iC = iC} =
      ((IntermediateField.adjoin Base {iC}).fixingSubgroup : Set Galois) := by
    ext σ; simp only [Set.mem_setOf_eq, SetLike.mem_coe, mem_fix_iff]
  rw [this]; exact IntermediateField.fixingSubgroup_isOpen _

lemma isOpen_Sc : IsOpen {σ : Galois | ¬ σ iC = iC} := by
  have hint : IsIntegral Base iC := Algebra.IsIntegral.isIntegral iC
  have := IntermediateField.adjoin.finiteDimensional hint
  have : {σ : Galois | ¬ σ iC = iC} =
      ((IntermediateField.adjoin Base {iC}).fixingSubgroup : Set Galois)ᶜ := by
    ext σ; simp only [Set.mem_setOf_eq, Set.mem_compl_iff, SetLike.mem_coe, mem_fix_iff]
  rw [this]; exact (IntermediateField.fixingSubgroup_isClosed _).isOpen_compl

lemma coc_cont : letI : TopologicalSpace (Closure ⊗[Base] A)ˣ := ⊥
    Continuous (coc X Y hXY) := by
  letI : TopologicalSpace (Closure ⊗[Base] A)ˣ := ⊥
  rw [continuous_def]
  intro s _
  have key : coc X Y hXY ⁻¹' s =
      {σ : Galois | σ iC = iC ∧ (1 : (Closure ⊗[Base] A)ˣ) ∈ s} ∪
        {σ : Galois | ¬ σ iC = iC ∧ Tu X Y hXY ∈ s} := by
    ext σ
    simp only [coc, Set.mem_preimage, Set.mem_union, Set.mem_setOf_eq]
    split_ifs with h <;> simp [h]
  rw [key]
  apply IsOpen.union
  · by_cases h1 : (1 : (Closure ⊗[Base] A)ˣ) ∈ s
    · simpa [h1] using isOpen_S
    · simp [h1]
  · by_cases h1 : Tu X Y hXY ∈ s
    · simpa [h1] using isOpen_Sc
    · simp [h1]

lemma coc_cocycle (σ τ : Galois) :
    coc X Y hXY (σ * τ) = coc X Y hXY σ * act σ (coc X Y hXY τ) := by
  have hn : ¬ (-iC = iC) := fun h => iC_ne_neg h.symm
  rcases gal_cases σ with h1 | h1 <;> rcases gal_cases τ with h2 | h2
  · simp [coc, AlgEquiv.mul_apply, h1, h2]
  · simp [coc, AlgEquiv.mul_apply, h1, h2, hn, act_Tu_fix X Y hXY σ h1]
  · simp [coc, AlgEquiv.mul_apply, h1, h2, hn]
  · simp [coc, AlgEquiv.mul_apply, h1, h2, hn, act_Tu_neg X Y hXY σ h1]

lemma coc_not_cob
    (hno : ∀ a a' a'' a''' : A, a * a'' - a' * a''' = 1 → a * a''' + a' * a'' = 0 →
      a = a * X - a' * Y → -a' = a * Y + a' * X → False) :
    ¬ ∃ b : (Closure ⊗[Base] A)ˣ, ∀ σ, coc X Y hXY σ = b⁻¹ * act σ b := by
  rintro ⟨b, hb⟩
  obtain ⟨σ0, h0⟩ := exists_sig0
  have hn : ¬ (-iC = iC) := fun h => iC_ne_neg h.symm
  have hfixb : ∀ σ : Galois, σ iC = iC → act σ b = b := by
    intro σ hσ
    have := hb σ
    simp only [coc, hσ, if_true] at this
    exact (inv_mul_eq_one.1 this.symm).symm
  have hfixbi : ∀ σ : Galois, σ iC = iC → act σ b⁻¹ = b⁻¹ := by
    intro σ hσ; rw [map_inv, hfixb σ hσ]
  obtain ⟨a, a', ha⟩ := descent (b : Closure ⊗[Base] A)
    (fun σ hσ => congrArg Units.val (hfixb σ hσ))
  obtain ⟨a'', a''', ha'⟩ := descent ((b⁻¹ : (Closure ⊗[Base] A)ˣ) : Closure ⊗[Base] A)
    (fun σ hσ => congrArg Units.val (hfixbi σ hσ))
  have e1 := b.mul_inv
  rw [ha, ha', nf_mul] at e1
  have e1' : (1 : Closure) ⊗ₜ[Base] (a * a'' - a' * a''') + iC ⊗ₜ[Base] (a * a''' + a' * a'') =
      (1 : Closure) ⊗ₜ[Base] (1 : A) + iC ⊗ₜ[Base] (0 : A) := by
    rw [e1]; simp [Algebra.TensorProduct.one_def]
  obtain ⟨E1, E2⟩ := nf_eq e1'
  have h0b : act σ0 b = b * Tu X Y hXY := by
    have := hb σ0
    simp only [coc, h0, hn, if_false] at this
    exact (eq_inv_mul_iff_mul_eq.1 this).symm
  have lhs : ((act σ0 b : (Closure ⊗[Base] A)ˣ) : Closure ⊗[Base] A) =
      (1 : Closure) ⊗ₜ[Base] a + iC ⊗ₜ[Base] (-a') := by
    show (Algebra.TensorProduct.map σ0.toAlgHom (AlgHom.id Base A)) (b : Closure ⊗[Base] A) = _
    rw [ha, act_nf, h0, TensorProduct.neg_tmul, TensorProduct.tmul_neg]
  have rhs : ((b * Tu X Y hXY : (Closure ⊗[Base] A)ˣ) : Closure ⊗[Base] A) =
      (1 : Closure) ⊗ₜ[Base] (a * X - a' * Y) + iC ⊗ₜ[Base] (a * Y + a' * X) := by
    rw [Units.val_mul, ha]; exact nf_mul a a' X Y
  obtain ⟨E3, E4⟩ := nf_eq (lhs.symm.trans ((congrArg Units.val h0b).trans rhs))
  exact hno a a' a'' a''' E1 E2 E3 E4

end Tensor

abbrev F9 := GaloisField 3 2
abbrev Q := LaurentPolynomial F9

lemma exists_iota : ∃ ι : F9, ι * ι = -1 := by
  have := Fintype.ofFinite F9
  have hc : Fintype.card F9 = 9 := by
    rw [Fintype.card_eq_nat_card, GaloisField.card 3 2 (by norm_num)]; norm_num
  obtain ⟨r, hr⟩ := FiniteField.isSquare_neg_one_iff.2 (by rw [hc]; decide)
  exact ⟨r, hr.symm⟩

noncomputable def ι : F9 := Classical.choose exists_iota
lemma ι_mul : ι * ι = -1 := Classical.choose_spec exists_iota

noncomputable abbrev fr : F9 →+* F9 := frobenius F9 3

lemma fr_ι : fr ι = -ι := by
  rw [frobenius_def, pow_succ, pow_two, ι_mul]; ring

lemma fr_alg (z : ZMod 3) : fr (algebraMap (ZMod 3) F9 z) = algebraMap (ZMod 3) F9 z := by
  rw [frobenius_def, ← map_pow, ZMod.pow_card]

lemma fr_inj : Function.Injective fr := (frobenius F9 3).injective

lemma three_Q : (3 : Q) = 0 := by
  have : (3 : F9) = 0 := CharP.cast_eq_zero F9 3
  rw [← map_ofNat (LaurentPolynomial.C (R := F9)) 3, this, map_zero]

noncomputable def θ : Q →+* Q :=
  LaurentPolynomial.eval₂ ((LaurentPolynomial.C).comp fr) (LaurentPolynomial.isUnit_T (-1)).unit

lemma θ_C (c : F9) : θ (LaurentPolynomial.C c) = LaurentPolynomial.C (fr c) := by
  simp [θ, LaurentPolynomial.eval₂_C]

lemma θ_T1 : θ (LaurentPolynomial.T 1) = LaurentPolynomial.T (-1) := by
  simp [θ, LaurentPolynomial.eval₂_T]

lemma θ_Tm1 : θ (LaurentPolynomial.T (-1)) = LaurentPolynomial.T 1 := by
  have h : θ (LaurentPolynomial.T 1) * θ (LaurentPolynomial.T (-1)) = 1 := by
    rw [← map_mul, ← LaurentPolynomial.T_add]; simp
  rw [θ_T1] at h
  calc θ (LaurentPolynomial.T (-1)) =
      LaurentPolynomial.T 1 * (LaurentPolynomial.T (-1) * θ (LaurentPolynomial.T (-1))) := by
        rw [← mul_assoc, ← LaurentPolynomial.T_add]; simp
    _ = _ := by rw [h, mul_one]

lemma θ_T (n : ℤ) : θ (LaurentPolynomial.T n) = LaurentPolynomial.T (-n) := by
  induction n using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [LaurentPolynomial.T_add, map_mul, ih, θ_T1, ← LaurentPolynomial.T_add]; congr 1; ring
  | pred k ih =>
    rw [sub_eq_add_neg, LaurentPolynomial.T_add, map_mul, ih, θ_Tm1, ← LaurentPolynomial.T_add]
    congr 1; ring

lemma unit_mono {q q' : Q} (h : q * q' = 1) :
    ∃ c : F9, c ≠ 0 ∧ ∃ n : ℤ, q = LaurentPolynomial.C c * LaurentPolynomial.T n := by
  obtain ⟨k, f, hf⟩ := LaurentPolynomial.exists_T_pow q
  obtain ⟨m, g, hg⟩ := LaurentPolynomial.exists_T_pow q'
  have hfg : f * g = Polynomial.X ^ (k + m) := by
    apply Polynomial.toLaurent_injective
    rw [map_mul, hf, hg, Polynomial.toLaurent_X_pow]
    calc q * LaurentPolynomial.T k * (q' * LaurentPolynomial.T m)
        = (q * q') * (LaurentPolynomial.T k * LaurentPolynomial.T m) := by ring
      _ = LaurentPolynomial.T (↑(k + m)) := by
        rw [h, one_mul, ← LaurentPolynomial.T_add]; push_cast; rfl
  obtain ⟨i, -, hi⟩ := (dvd_prime_pow Polynomial.prime_X _).1 (Dvd.intro _ hfg)
  obtain ⟨u, hu⟩ := hi.symm
  obtain ⟨c, hc, hcu⟩ := Polynomial.isUnit_iff.1 u.isUnit
  refine ⟨c, hc.ne_zero, (i : ℤ) - k, ?_⟩
  have hf' : Polynomial.toLaurent f = LaurentPolynomial.C c * LaurentPolynomial.T i := by
    rw [← hu, ← hcu, map_mul, Polynomial.toLaurent_X_pow, Polynomial.toLaurent_C]; ring
  calc q = q * LaurentPolynomial.T k * LaurentPolynomial.T (-k) := by
        rw [mul_assoc, ← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero, mul_one]
    _ = Polynomial.toLaurent f * LaurentPolynomial.T (-k) := by rw [hf]
    _ = _ := by
        rw [hf', mul_assoc, ← LaurentPolynomial.T_add]; congr 2

noncomputable abbrev relP : MvPolynomial (Fin 2) (ZMod 3) :=
  MvPolynomial.X 0 * MvPolynomial.X 0 + MvPolynomial.X 1 * MvPolynomial.X 1 - 1

abbrev Rt := MvPolynomial (Fin 2) (ZMod 3) ⧸ Ideal.span {relP}

lemma rt_noeth : IsNoetherianRing Rt := inferInstance

noncomputable def xR : Rt := Ideal.Quotient.mk _ (MvPolynomial.X 0)
noncomputable def yR : Rt := Ideal.Quotient.mk _ (MvPolynomial.X 1)

lemma xy_rel : xR * xR + yR * yR = 1 := by
  have : Ideal.Quotient.mk (Ideal.span {relP}) relP = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span rfl)
  simp only [relP, map_sub, map_add, map_mul, map_one] at this
  rw [xR, yR]; linear_combination this

noncomputable def xq : Q := -(LaurentPolynomial.T 1 + LaurentPolynomial.T (-1))
noncomputable def yq : Q := LaurentPolynomial.C ι * (LaurentPolynomial.T 1 - LaurentPolynomial.T (-1))

lemma TT : (LaurentPolynomial.T 1 : Q) * LaurentPolynomial.T (-1) = 1 := by
  rw [← LaurentPolynomial.T_add]; simp

lemma Cι2 : (LaurentPolynomial.C ι : Q) * LaurentPolynomial.C ι = -1 := by
  rw [← map_mul, ι_mul]; simp

lemma xq_yq : xq * xq + yq * yq - 1 = 0 := by
  rw [xq, yq]
  linear_combination (LaurentPolynomial.T 1 - LaurentPolynomial.T (-1)) ^ 2 * Cι2 + 4 * TT + three_Q

lemma xq_yq_T : xq + LaurentPolynomial.C ι * yq = LaurentPolynomial.T 1 := by
  rw [xq, yq]
  linear_combination (LaurentPolynomial.T 1 - LaurentPolynomial.T (-1)) * Cι2 - LaurentPolynomial.T 1 * three_Q

noncomputable def φ : Rt →+* Q :=
  Ideal.Quotient.lift (Ideal.span {relP})
    (MvPolynomial.eval₂Hom (algebraMap (ZMod 3) Q) ![xq, yq]) (by
      intro a ha
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 ha
      simp only [map_mul, relP, map_sub, map_add, MvPolynomial.eval₂Hom_X', map_one]
      simp [xq_yq])

lemma φ_x : φ xR = xq := by simp [φ, xR]
lemma φ_y : φ yR = yq := by simp [φ, yR]

lemma θ_xq : θ xq = xq := by
  rw [xq, map_neg, map_add, θ_T1, θ_Tm1, add_comm]
lemma θ_yq : θ yq = yq := by
  rw [yq, map_mul, map_sub, θ_C, θ_T1, θ_Tm1, fr_ι, map_neg]; ring

lemma θφ (r : Rt) : θ (φ r) = φ r := by
  obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective r
  induction P using MvPolynomial.induction_on with
  | C z =>
    simp only [φ, Ideal.Quotient.lift_mk, MvPolynomial.eval₂Hom_C]
    rw [IsScalarTower.algebraMap_apply (ZMod 3) F9 Q, LaurentPolynomial.algebraMap_apply,
      Algebra.algebraMap_self, RingHom.id_apply, θ_C, fr_alg]
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p i hp =>
    have hX : θ (φ (Ideal.Quotient.mk (Ideal.span {relP}) (MvPolynomial.X i))) =
        φ (Ideal.Quotient.mk (Ideal.span {relP}) (MvPolynomial.X i)) := by
      fin_cases i
      · show θ (φ xR) = φ xR
        rw [φ_x, θ_xq]
      · show θ (φ yR) = φ yR
        rw [φ_y, θ_yq]
    rw [map_mul, map_mul, map_mul, hp, hX]

lemma mapSeries_coeff {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (x : LaurentSeries R)
    (n : ℤ) : (mapSeries f x).coeff n = f (x.coeff n) := rfl

lemma mapSeries_C {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (r : R) :
    mapSeries f (HahnSeries.C r) = HahnSeries.C (f r) := by
  ext n; rw [mapSeries_coeff]; by_cases hn : n = 0 <;> simp [hn]

lemma lc_C {R : Type} [CommRing R] (r : R) : (HahnSeries.C r : LaurentSeries R).leadingCoeff = r := by
  rw [HahnSeries.leadingCoeff_eq, HahnSeries.order_C]; simp

lemma hno_main : ∀ a a' a'' a''' : LaurentSeries Rt, a * a'' - a' * a''' = 1 →
    a * a''' + a' * a'' = 0 →
    a = a * HahnSeries.C xR - a' * HahnSeries.C yR →
    -a' = a * HahnSeries.C yR + a' * HahnSeries.C xR → False := by
  intro a a' a'' a''' E1 E2 E3 E4
  set Φ := mapSeries φ
  set Θ := mapSeries θ
  set I : LaurentSeries Q := HahnSeries.C (LaurentPolynomial.C ι)
  have hI : I * I = -1 := by rw [← map_mul, Cι2]; simp
  have hTI : Φ (HahnSeries.C xR) + I * Φ (HahnSeries.C yR) =
      HahnSeries.C (LaurentPolynomial.T 1) := by
    rw [mapSeries_C, mapSeries_C, φ_x, φ_y, ← map_mul, ← map_add, xq_yq_T]
  have hΘΦ : ∀ x, Θ (Φ x) = Φ x := by
    intro x; ext n; rw [mapSeries_coeff, mapSeries_coeff, θφ]
  have hΘI : Θ I = -I := by
    rw [mapSeries_C, θ_C, fr_ι, map_neg, map_neg]
  have e1 := congrArg Φ E1
  have e2 := congrArg Φ E2
  have e3 := congrArg Φ E3
  have e4 := congrArg Φ E4
  simp only [map_sub, map_mul, map_add, map_one, map_zero, map_neg] at e1 e2 e3 e4
  set α := Φ a + I * Φ a' with hα
  set γ := Φ a'' + I * Φ a''' with hγ
  set β := Φ a - I * Φ a' with hβdef
  have hαγ : α * γ = 1 := by
    rw [hα, hγ]; linear_combination e1 + I * e2 + Φ a' * Φ a''' * hI
  have hβ : β = α * HahnSeries.C (LaurentPolynomial.T 1) := by
    rw [← hTI, hβdef, hα]
    linear_combination e3 + I * e4 - Φ a' * Φ (HahnSeries.C yR) * hI
  have hΘα : Θ α = β := by
    rw [hα, hβdef, map_add, map_mul, hΘΦ, hΘΦ, hΘI]; ring
  have hα0 : α ≠ 0 := by
    intro h; rw [h, zero_mul] at hαγ; exact zero_ne_one hαγ
  have hC0 : (HahnSeries.C (LaurentPolynomial.T 1) : LaurentSeries Q) ≠ 0 := by
    intro h; have := congrArg HahnSeries.leadingCoeff h
    rw [lc_C, HahnSeries.leadingCoeff_zero] at this
    exact (LaurentPolynomial.isUnit_T 1).ne_zero this
  have hlc : α.leadingCoeff * γ.leadingCoeff = 1 := by
    rw [← HahnSeries.leadingCoeff_mul, hαγ, HahnSeries.leadingCoeff_one]
  have hord : β.order = α.order := by
    rw [hβ, HahnSeries.order_mul hα0 hC0, HahnSeries.order_C, add_zero]
  have h1 : β.coeff α.order = θ α.leadingCoeff := by
    rw [← hΘα, mapSeries_coeff, HahnSeries.leadingCoeff_eq]
  have h2 : β.coeff α.order = α.leadingCoeff * LaurentPolynomial.T 1 := by
    rw [← hord, ← HahnSeries.leadingCoeff_eq, hβ, HahnSeries.leadingCoeff_mul, lc_C]
  obtain ⟨c, hc, n, hq⟩ := unit_mono hlc
  have h3 := h1.symm.trans h2
  rw [hq, map_mul, θ_C, θ_T, mul_assoc, ← LaurentPolynomial.T_add] at h3
  have h4 := congrArg LaurentPolynomial.degree h3
  rw [LaurentPolynomial.degree_C_mul_T _ _ (by
      intro h; exact hc (fr_inj (h.trans (map_zero fr).symm))),
    LaurentPolynomial.degree_C_mul_T _ _ hc] at h4
  have h5 : -n = n + 1 := by exact_mod_cast h4
  omega

end OMA.Aux244826

open scoped TensorProduct in
theorem OMA.solution : type_of% @OMA.S_mo_244826.main := by
  refine ⟨OMA.Aux244826.Rt, inferInstance, inferInstance, ?_⟩
  have hXY : HahnSeries.C OMA.Aux244826.xR * HahnSeries.C OMA.Aux244826.xR +
      HahnSeries.C OMA.Aux244826.yR * HahnSeries.C OMA.Aux244826.yR =
      (1 : LaurentSeries OMA.Aux244826.Rt) := by
    rw [← map_mul, ← map_mul, ← map_add, OMA.Aux244826.xy_rel, map_one]
  letI : Algebra OMA.S_mo_244826.Base (LaurentSeries OMA.Aux244826.Rt) :=
    OMA.S_mo_244826.seriesAlgebra OMA.Aux244826.Rt
  exact ⟨OMA.Aux244826.rt_noeth, OMA.Aux244826.coc _ _ hXY, OMA.Aux244826.coc_cont _ _ hXY,
    OMA.Aux244826.coc_cocycle _ _ hXY, OMA.Aux244826.coc_not_cob _ _ hXY OMA.Aux244826.hno_main⟩
