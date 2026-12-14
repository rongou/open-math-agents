import OMAStatements.S_arxiv_2405_01166

-- Reduction R2 of arxiv-2405.01166 (e-positivity conjecture for theta graphs)
-- Credit: @dynamicwebpaige
-- Unconditionally proves the conic closure of e-positivity (including multiplication of
-- e-positive polynomials in arbitrary numbers of variables), the formal power series
-- logarithmic-derivative identities for the elementary symmetric generating function
-- E(Z) = prod_i (1 + X_i Z), Newton power-sum formulas through degree 5, and the
-- e-positivity of theta(2, 2, 2) = K_{2,3} via its exact expansion
-- e_2^2 e_1 + e_3 e_2 + 9 e_4 e_1 + 35 e_5.
-- Reduces the conjecture to H1 (the entire infinite family theta(a, 2, 1) for all a >= 2)
-- and H2 (the remaining theta graphs excluding (a, 2, 1) and (2, 2, 2)).

namespace OMA.R_arxiv_2405_01166_R2

/-! ### Conic and multiplicative algebra of e-positivity -/

lemma eProd_indiscrete (N n : ℕ) :
    OMA.S_arxiv_2405_01166.eProd N (Nat.Partition.indiscrete n) =
      MvPolynomial.esymm (Fin N) ℚ n := by
  simpa [OMA.S_arxiv_2405_01166.eProd, MvPolynomial.esymmPart] using
    MvPolynomial.esymmPart_indiscrete (Fin N) ℚ n

lemma eProd_mul_eProd (N m₁ m₂ : ℕ) (l₁ : Nat.Partition m₁) (l₂ : Nat.Partition m₂) :
    ∃ l : Nat.Partition (m₁ + m₂),
      OMA.S_arxiv_2405_01166.eProd N l₁ * OMA.S_arxiv_2405_01166.eProd N l₂ =
        OMA.S_arxiv_2405_01166.eProd N l := by
  refine ⟨⟨l₁.parts + l₂.parts, ?_, ?_⟩, ?_⟩
  · intro i hi
    rcases Multiset.mem_add.mp hi with h | h
    · exact l₁.parts_pos h
    · exact l₂.parts_pos h
  · rw [Multiset.sum_add, l₁.parts_sum, l₂.parts_sum]
  · simp only [OMA.S_arxiv_2405_01166.eProd, Multiset.map_add, Multiset.prod_add]

lemma eProd_cons (N k m : ℕ) (l : Nat.Partition m) :
    ∃ l' : Nat.Partition (k + m),
      MvPolynomial.esymm (Fin N) ℚ k * OMA.S_arxiv_2405_01166.eProd N l =
        OMA.S_arxiv_2405_01166.eProd N l' := by
  have h1 : MvPolynomial.esymm (Fin N) ℚ k =
      OMA.S_arxiv_2405_01166.eProd N (Nat.Partition.indiscrete k) :=
    (eProd_indiscrete N k).symm
  rw [h1]
  exact eProd_mul_eProd N k m (Nat.Partition.indiscrete k) l

lemma epos_zero (N n : ℕ) :
    ∃ coef : Nat.Partition n → ℚ, (∀ l, 0 ≤ coef l) ∧
      (0 : MvPolynomial (Fin N) ℚ) =
        ∑ l : Nat.Partition n, coef l • OMA.S_arxiv_2405_01166.eProd N l := by
  refine ⟨fun _ => 0, fun _ => le_rfl, ?_⟩
  simp

lemma epos_eProd (N n : ℕ) (l₀ : Nat.Partition n) :
    ∃ coef : Nat.Partition n → ℚ, (∀ l, 0 ≤ coef l) ∧
      OMA.S_arxiv_2405_01166.eProd N l₀ =
        ∑ l : Nat.Partition n, coef l • OMA.S_arxiv_2405_01166.eProd N l := by
  refine ⟨fun l => if l = l₀ then 1 else 0, ?_, ?_⟩
  · intro l
    dsimp only
    split_ifs <;> norm_num
  · simp

lemma epos_esymm (N n : ℕ) :
    ∃ coef : Nat.Partition n → ℚ, (∀ l, 0 ≤ coef l) ∧
      MvPolynomial.esymm (Fin N) ℚ n =
        ∑ l : Nat.Partition n, coef l • OMA.S_arxiv_2405_01166.eProd N l := by
  rw [← eProd_indiscrete N n]
  exact epos_eProd N n (Nat.Partition.indiscrete n)

lemma epos_add (N n : ℕ) {P Q : MvPolynomial (Fin N) ℚ}
    (hP : ∃ coef : Nat.Partition n → ℚ, (∀ l, 0 ≤ coef l) ∧
      P = ∑ l : Nat.Partition n, coef l • OMA.S_arxiv_2405_01166.eProd N l)
    (hQ : ∃ coef : Nat.Partition n → ℚ, (∀ l, 0 ≤ coef l) ∧
      Q = ∑ l : Nat.Partition n, coef l • OMA.S_arxiv_2405_01166.eProd N l) :
    ∃ coef : Nat.Partition n → ℚ, (∀ l, 0 ≤ coef l) ∧
      P + Q = ∑ l : Nat.Partition n, coef l • OMA.S_arxiv_2405_01166.eProd N l := by
  rcases hP with ⟨cP, hcP, rfl⟩
  rcases hQ with ⟨cQ, hcQ, rfl⟩
  refine ⟨fun l => cP l + cQ l, fun l => add_nonneg (hcP l) (hcQ l), ?_⟩
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [add_smul]

lemma epos_smul (N n : ℕ) {c : ℚ} (hc : 0 ≤ c) {P : MvPolynomial (Fin N) ℚ}
    (hP : ∃ coef : Nat.Partition n → ℚ, (∀ l, 0 ≤ coef l) ∧
      P = ∑ l : Nat.Partition n, coef l • OMA.S_arxiv_2405_01166.eProd N l) :
    ∃ coef : Nat.Partition n → ℚ, (∀ l, 0 ≤ coef l) ∧
      c • P = ∑ l : Nat.Partition n, coef l • OMA.S_arxiv_2405_01166.eProd N l := by
  rcases hP with ⟨cP, hcP, rfl⟩
  refine ⟨fun l => c * cP l, fun l => mul_nonneg hc (hcP l), ?_⟩
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [mul_smul]

lemma epos_sum {ι : Type*} [DecidableEq ι] (N n : ℕ) (s : Finset ι)
    (f : ι → MvPolynomial (Fin N) ℚ)
    (hf : ∀ i ∈ s, ∃ coef : Nat.Partition n → ℚ, (∀ l, 0 ≤ coef l) ∧
      f i = ∑ l : Nat.Partition n, coef l • OMA.S_arxiv_2405_01166.eProd N l) :
    ∃ coef : Nat.Partition n → ℚ, (∀ l, 0 ≤ coef l) ∧
      ∑ i ∈ s, f i = ∑ l : Nat.Partition n, coef l • OMA.S_arxiv_2405_01166.eProd N l := by
  induction s using Finset.induction_on with
  | empty =>
    simpa using epos_zero N n
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha]
    apply epos_add
    · exact hf a (Finset.mem_insert_self a t)
    · exact ih fun i hi => hf i (Finset.mem_insert_of_mem hi)

lemma epos_mul (N m₁ m₂ : ℕ) {P Q : MvPolynomial (Fin N) ℚ}
    (hP : ∃ coef : Nat.Partition m₁ → ℚ, (∀ l, 0 ≤ coef l) ∧
      P = ∑ l : Nat.Partition m₁, coef l • OMA.S_arxiv_2405_01166.eProd N l)
    (hQ : ∃ coef : Nat.Partition m₂ → ℚ, (∀ l, 0 ≤ coef l) ∧
      Q = ∑ l : Nat.Partition m₂, coef l • OMA.S_arxiv_2405_01166.eProd N l) :
    ∃ coef : Nat.Partition (m₁ + m₂) → ℚ, (∀ l, 0 ≤ coef l) ∧
      P * Q = ∑ l : Nat.Partition (m₁ + m₂), coef l • OMA.S_arxiv_2405_01166.eProd N l := by
  rcases hP with ⟨cP, hcP, rfl⟩
  rcases hQ with ⟨cQ, hcQ, rfl⟩
  have hrew :
      (∑ l₁ : Nat.Partition m₁, cP l₁ • OMA.S_arxiv_2405_01166.eProd N l₁) *
        (∑ l₂ : Nat.Partition m₂, cQ l₂ • OMA.S_arxiv_2405_01166.eProd N l₂) =
        ∑ l₁ : Nat.Partition m₁, ∑ l₂ : Nat.Partition m₂,
          (cP l₁ * cQ l₂) •
            (OMA.S_arxiv_2405_01166.eProd N l₁ * OMA.S_arxiv_2405_01166.eProd N l₂) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun l₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l₂ _ => ?_
    rw [smul_mul_smul_comm]
  rw [hrew]
  refine epos_sum N (m₁ + m₂) Finset.univ _ fun l₁ _ => ?_
  refine epos_sum N (m₁ + m₂) Finset.univ _ fun l₂ _ => ?_
  obtain ⟨l, hl⟩ := eProd_mul_eProd N m₁ m₂ l₁ l₂
  rw [hl]
  exact epos_smul N (m₁ + m₂) (mul_nonneg (hcP l₁) (hcQ l₂)) (epos_eProd N (m₁ + m₂) l)

lemma epos_cast (N m n : ℕ) (hmn : m = n) {P : MvPolynomial (Fin N) ℚ}
    (hP : ∃ coef : Nat.Partition m → ℚ, (∀ l, 0 ≤ coef l) ∧
      P = ∑ l : Nat.Partition m, coef l • OMA.S_arxiv_2405_01166.eProd N l) :
    ∃ coef : Nat.Partition n → ℚ, (∀ l, 0 ≤ coef l) ∧
      P = ∑ l : Nat.Partition n, coef l • OMA.S_arxiv_2405_01166.eProd N l := by
  subst hmn
  exact hP

lemma epos_esymm_mul (N k m : ℕ) {P : MvPolynomial (Fin N) ℚ}
    (hP : ∃ coef : Nat.Partition m → ℚ, (∀ l, 0 ≤ coef l) ∧
      P = ∑ l : Nat.Partition m, coef l • OMA.S_arxiv_2405_01166.eProd N l) :
    ∃ coef : Nat.Partition (k + m) → ℚ, (∀ l, 0 ≤ coef l) ∧
      MvPolynomial.esymm (Fin N) ℚ k * P =
        ∑ l : Nat.Partition (k + m), coef l • OMA.S_arxiv_2405_01166.eProd N l :=
  epos_mul N k m (epos_esymm N k) hP

/-! ### Formal power series toolkit for the elementary symmetric generating function -/

lemma coeff_prod_one_add_X_subset (N : ℕ) (s : Finset (Fin N)) (k : ℕ) :
    PowerSeries.coeff k
      (∏ i ∈ s, (1 + PowerSeries.C (MvPolynomial.X i : MvPolynomial (Fin N) ℚ) *
        (PowerSeries.X : PowerSeries (MvPolynomial (Fin N) ℚ)))) =
      ∑ t ∈ s.powersetCard k, ∏ i ∈ t, (MvPolynomial.X i : MvPolynomial (Fin N) ℚ) := by
  induction s using Finset.induction_on generalizing k with
  | empty =>
    cases k with
    | zero => simp
    | succ m =>
      have hempty : Finset.powersetCard (m + 1) (∅ : Finset (Fin N)) = ∅ := by
        ext u
        simp only [Finset.mem_powersetCard, Finset.subset_empty, Finset.notMem_empty, iff_false,
          not_and]
        rintro rfl
        simp
      simp [hempty]
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha]
    have hmul :
        (1 + PowerSeries.C (MvPolynomial.X a : MvPolynomial (Fin N) ℚ) * PowerSeries.X) *
          (∏ i ∈ t, (1 + PowerSeries.C (MvPolynomial.X i : MvPolynomial (Fin N) ℚ) *
            PowerSeries.X)) =
          (∏ i ∈ t, (1 + PowerSeries.C (MvPolynomial.X i : MvPolynomial (Fin N) ℚ) *
            PowerSeries.X)) +
          PowerSeries.C (MvPolynomial.X a : MvPolynomial (Fin N) ℚ) *
            (PowerSeries.X *
              (∏ i ∈ t, (1 + PowerSeries.C (MvPolynomial.X i : MvPolynomial (Fin N) ℚ) *
                PowerSeries.X))) := by
      ring
    rw [hmul, map_add]
    cases k with
    | zero =>
      rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_zero_X_mul, mul_zero, add_zero, ih 0]
      simp
    | succ m =>
      rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, ih (m + 1), ih m,
        Finset.powersetCard_succ_insert ha, Finset.sum_union]
      · rw [Finset.sum_image, Finset.mul_sum]
        · congr 1
          refine Finset.sum_congr rfl fun u hu => ?_
          have hau : a ∉ u := fun h => ha ((Finset.mem_powersetCard.mp hu).1 h)
          rw [Finset.prod_insert hau]
        · intro u₁ hu₁ u₂ hu₂ heq
          have ha₁ : a ∉ u₁ := fun h => ha ((Finset.mem_powersetCard.mp hu₁).1 h)
          have ha₂ : a ∉ u₂ := fun h => ha ((Finset.mem_powersetCard.mp hu₂).1 h)
          have := congrArg (fun w => w.erase a) heq
          simpa [Finset.erase_insert ha₁, Finset.erase_insert ha₂] using this
      · rw [Finset.disjoint_left]
        intro u hu₁ hu₂
        rcases Finset.mem_image.mp hu₂ with ⟨v, _, rfl⟩
        exact ha ((Finset.mem_powersetCard.mp hu₁).1 (Finset.mem_insert_self a v))

lemma coeff_prod_one_add_X (N k : ℕ) :
    PowerSeries.coeff k
      (∏ i : Fin N, (1 + PowerSeries.C (MvPolynomial.X i : MvPolynomial (Fin N) ℚ) *
        (PowerSeries.X : PowerSeries (MvPolynomial (Fin N) ℚ)))) =
      MvPolynomial.esymm (Fin N) ℚ k := by
  simpa [MvPolynomial.esymm] using coeff_prod_one_add_X_subset N Finset.univ k

lemma derivative_invOfUnit_one {R : Type*} [CommRing R] (φ : PowerSeries R)
    (hφ : PowerSeries.constantCoeff φ = 1) :
    PowerSeries.derivative R (PowerSeries.invOfUnit φ 1) =
      -(PowerSeries.invOfUnit φ 1) ^ 2 * PowerSeries.derivative R φ := by
  set ψ : PowerSeries R := PowerSeries.invOfUnit φ 1
  have hmul : φ * ψ = 1 := PowerSeries.mul_invOfUnit φ 1 (by simpa using hφ)
  have hderiv : PowerSeries.derivative R (φ * ψ) = 0 := by
    rw [hmul, PowerSeries.derivative_one]
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul] at hderiv
  have hstep : ψ * (φ * PowerSeries.derivative R ψ + ψ * PowerSeries.derivative R φ) = 0 := by
    rw [hderiv, mul_zero]
  have hmul' : ψ * φ = 1 := by rw [mul_comm, hmul]
  linear_combination hstep - PowerSeries.derivative R ψ * hmul'

lemma derivative_prod_of_mul_eq_one {R : Type*} [CommRing R] {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (f g : ι → PowerSeries R) (hfg : ∀ i ∈ s, f i * g i = 1) :
    PowerSeries.derivative R (∏ i ∈ s, f i) =
      (∏ i ∈ s, f i) * ∑ i ∈ s, g i * PowerSeries.derivative R (f i) := by
  induction s using Finset.induction_on with
  | empty =>
    simp
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    rw [ih (fun i hi => hfg i (Finset.mem_insert_of_mem hi))]
    have hfa : f a * g a = 1 := hfg a (Finset.mem_insert_self a t)
    linear_combination (∏ i ∈ t, f i) * PowerSeries.derivative R (f a) * (-hfa)

lemma constantCoeff_one_add_C_mul_X {R : Type*} [CommRing R] (r : R) :
    PowerSeries.constantCoeff (1 + PowerSeries.C r * (PowerSeries.X : PowerSeries R)) = 1 := by
  simp

lemma derivative_one_add_C_mul_X {R : Type*} [CommRing R] (r : R) :
    PowerSeries.derivative R (1 + PowerSeries.C r * (PowerSeries.X : PowerSeries R)) =
      PowerSeries.C r := by
  rw [map_add, PowerSeries.derivative_one, zero_add, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
    PowerSeries.derivative_X, PowerSeries.derivative_C, mul_one, mul_zero, add_zero]

lemma derivative_prod_one_add_C_mul_X {R : Type*} [CommRing R] {ι : Type*} [Fintype ι]
    [DecidableEq ι] (x : ι → R) :
    PowerSeries.derivative R
      (∏ i : ι, (1 + PowerSeries.C (x i) * (PowerSeries.X : PowerSeries R))) =
      (∏ i : ι, (1 + PowerSeries.C (x i) * (PowerSeries.X : PowerSeries R))) *
        ∑ i : ι,
          PowerSeries.C (x i) *
            PowerSeries.invOfUnit
              (1 + PowerSeries.C (x i) * (PowerSeries.X : PowerSeries R)) 1 := by
  rw [derivative_prod_of_mul_eq_one Finset.univ
    (fun i : ι => 1 + PowerSeries.C (x i) * (PowerSeries.X : PowerSeries R))
    (fun i : ι => PowerSeries.invOfUnit
      (1 + PowerSeries.C (x i) * (PowerSeries.X : PowerSeries R)) 1)]
  · congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [derivative_one_add_C_mul_X, mul_comm]
  · intro i _
    exact PowerSeries.mul_invOfUnit
      (1 + PowerSeries.C (x i) * (PowerSeries.X : PowerSeries R)) 1 (by simp)

lemma derivative_derivative_prod_one_add_C_mul_X {R : Type*} [CommRing R] {ι : Type*} [Fintype ι]
    [DecidableEq ι] (x : ι → R) :
    PowerSeries.derivative R
      (PowerSeries.derivative R
        (∏ i : ι, (1 + PowerSeries.C (x i) * (PowerSeries.X : PowerSeries R)))) =
      (∏ i : ι, (1 + PowerSeries.C (x i) * (PowerSeries.X : PowerSeries R))) *
        ((∑ i : ι,
            PowerSeries.C (x i) *
              PowerSeries.invOfUnit
                (1 + PowerSeries.C (x i) * (PowerSeries.X : PowerSeries R)) 1) ^ 2 -
          ∑ i : ι,
            (PowerSeries.C (x i) *
              PowerSeries.invOfUnit
                (1 + PowerSeries.C (x i) * (PowerSeries.X : PowerSeries R)) 1) ^ 2) := by
  set E : PowerSeries R := ∏ i : ι, (1 + PowerSeries.C (x i) * (PowerSeries.X : PowerSeries R))
  set a : ι → PowerSeries R := fun i =>
    PowerSeries.C (x i) *
      PowerSeries.invOfUnit (1 + PowerSeries.C (x i) * (PowerSeries.X : PowerSeries R)) 1
  have hE' : PowerSeries.derivative R E = E * ∑ i : ι, a i :=
    derivative_prod_one_add_C_mul_X x
  have hda : ∀ i : ι, PowerSeries.derivative R (a i) = -(a i) ^ 2 := by
    intro i
    change PowerSeries.derivative R
      (PowerSeries.C (x i) *
        PowerSeries.invOfUnit (1 + PowerSeries.C (x i) * (PowerSeries.X : PowerSeries R)) 1) =
      -(a i) ^ 2
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, PowerSeries.derivative_C, mul_zero, add_zero,
      derivative_invOfUnit_one _ (constantCoeff_one_add_C_mul_X _), derivative_one_add_C_mul_X]
    simp only [a]
    ring
  rw [hE', Derivation.leibniz, smul_eq_mul, smul_eq_mul, hE', map_sum]
  have hsum :
      ∑ i : ι, PowerSeries.derivative R (a i) = -(∑ i : ι, (a i) ^ 2) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => hda i
  rw [hsum]
  ring

/-! ### Newton power-sum identities through degree 5 -/

lemma psum_one_eq_esymm (N : ℕ) :
    MvPolynomial.psum (Fin N) ℚ 1 = MvPolynomial.esymm (Fin N) ℚ 1 := by
  rw [MvPolynomial.psum_one, MvPolynomial.esymm_one]

lemma psum_two_eq_esymm (N : ℕ) :
    MvPolynomial.psum (Fin N) ℚ 2 =
      (MvPolynomial.esymm (Fin N) ℚ 1) ^ 2 - 2 * MvPolynomial.esymm (Fin N) ℚ 2 := by
  have h := MvPolynomial.psum_eq_mul_esymm_sub_sum (Fin N) ℚ 2 (by norm_num)
  have hfilt :
      (Finset.HasAntidiagonal.antidiagonal (2 : ℕ)).filter (fun a => a.1 ∈ Set.Ioo 0 2) =
        {(1, 1)} := by
    ext ⟨i, j⟩
    simp only [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal, Set.mem_Ioo,
      Finset.mem_singleton, Prod.mk.injEq]
    omega
  rw [hfilt, Finset.sum_singleton, psum_one_eq_esymm] at h
  rw [h]
  ring

lemma psum_three_eq_esymm (N : ℕ) :
    MvPolynomial.psum (Fin N) ℚ 3 =
      (MvPolynomial.esymm (Fin N) ℚ 1) ^ 3 -
        3 * MvPolynomial.esymm (Fin N) ℚ 1 * MvPolynomial.esymm (Fin N) ℚ 2 +
        3 * MvPolynomial.esymm (Fin N) ℚ 3 := by
  have h := MvPolynomial.psum_eq_mul_esymm_sub_sum (Fin N) ℚ 3 (by norm_num)
  have hfilt :
      (Finset.HasAntidiagonal.antidiagonal (3 : ℕ)).filter (fun a => a.1 ∈ Set.Ioo 0 3) =
        {(1, 2), (2, 1)} := by
    ext ⟨i, j⟩
    simp only [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal, Set.mem_Ioo,
      Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    omega
  rw [hfilt, Finset.sum_pair (by decide), psum_two_eq_esymm, psum_one_eq_esymm] at h
  rw [h]
  ring

lemma psum_four_eq_esymm (N : ℕ) :
    MvPolynomial.psum (Fin N) ℚ 4 =
      (MvPolynomial.esymm (Fin N) ℚ 1) ^ 4 -
        4 * (MvPolynomial.esymm (Fin N) ℚ 1) ^ 2 * MvPolynomial.esymm (Fin N) ℚ 2 +
        4 * MvPolynomial.esymm (Fin N) ℚ 1 * MvPolynomial.esymm (Fin N) ℚ 3 +
        2 * (MvPolynomial.esymm (Fin N) ℚ 2) ^ 2 -
        4 * MvPolynomial.esymm (Fin N) ℚ 4 := by
  have h := MvPolynomial.psum_eq_mul_esymm_sub_sum (Fin N) ℚ 4 (by norm_num)
  have hfilt :
      (Finset.HasAntidiagonal.antidiagonal (4 : ℕ)).filter (fun a => a.1 ∈ Set.Ioo 0 4) =
        {(1, 3), (2, 2), (3, 1)} := by
    ext ⟨i, j⟩
    simp only [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal, Set.mem_Ioo,
      Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    omega
  rw [hfilt, Finset.sum_insert (by decide), Finset.sum_pair (by decide),
    psum_three_eq_esymm, psum_two_eq_esymm, psum_one_eq_esymm] at h
  rw [h]
  ring

lemma psum_five_eq_esymm (N : ℕ) :
    MvPolynomial.psum (Fin N) ℚ 5 =
      (MvPolynomial.esymm (Fin N) ℚ 1) ^ 5 -
        5 * (MvPolynomial.esymm (Fin N) ℚ 1) ^ 3 * MvPolynomial.esymm (Fin N) ℚ 2 +
        5 * (MvPolynomial.esymm (Fin N) ℚ 1) ^ 2 * MvPolynomial.esymm (Fin N) ℚ 3 +
        5 * MvPolynomial.esymm (Fin N) ℚ 1 * (MvPolynomial.esymm (Fin N) ℚ 2) ^ 2 -
        5 * MvPolynomial.esymm (Fin N) ℚ 1 * MvPolynomial.esymm (Fin N) ℚ 4 -
        5 * MvPolynomial.esymm (Fin N) ℚ 2 * MvPolynomial.esymm (Fin N) ℚ 3 +
        5 * MvPolynomial.esymm (Fin N) ℚ 5 := by
  have h := MvPolynomial.psum_eq_mul_esymm_sub_sum (Fin N) ℚ 5 (by norm_num)
  have hfilt :
      (Finset.HasAntidiagonal.antidiagonal (5 : ℕ)).filter (fun a => a.1 ∈ Set.Ioo 0 5) =
        {(1, 4), (2, 3), (3, 2), (4, 1)} := by
    ext ⟨i, j⟩
    simp only [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal, Set.mem_Ioo,
      Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    omega
  rw [hfilt, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_pair (by decide), psum_four_eq_esymm, psum_three_eq_esymm,
    psum_two_eq_esymm, psum_one_eq_esymm] at h
  rw [h]
  ring

/-! ### Unconditional e-positivity of theta(2, 2, 2) = K_{2,3} -/

lemma proper_theta_2_2_2_iff (N : ℕ) (κ : Fin 5 → Fin N) :
    (∀ x y : Fin 5, (OMA.S_arxiv_2405_01166.theta 2 2 2).Adj x y → κ x ≠ κ y) ↔
      κ 1 ≠ κ 0 ∧ κ 1 ≠ κ 2 ∧ κ 3 ≠ κ 0 ∧ κ 3 ≠ κ 2 ∧ κ 4 ≠ κ 0 ∧ κ 4 ≠ κ 2 := by
  have hex2 : ∀ P : ℕ → Prop, (∃ k < 2, P k) ↔ P 0 ∨ P 1 := by
    intro P
    constructor
    · rintro ⟨k, hk, hP⟩
      have hk' : k = 0 ∨ k = 1 := by omega
      rcases hk' with rfl | rfl
      · exact Or.inl hP
      · exact Or.inr hP
    · rintro (h0 | h1)
      · exact ⟨0, by omega, h0⟩
      · exact ⟨1, by omega, h1⟩
  have hadj : ∀ x y : Fin 5, (OMA.S_arxiv_2405_01166.theta 2 2 2).Adj x y ↔
      (x = 0 ∧ (y = 1 ∨ y = 3 ∨ y = 4)) ∨
      (x = 2 ∧ (y = 1 ∨ y = 3 ∨ y = 4)) ∨
      (y = 0 ∧ (x = 1 ∨ x = 3 ∨ x = 4)) ∨
      (y = 2 ∧ (x = 1 ∨ x = 3 ∨ x = 4)) := by
    intro x y
    simp only [OMA.S_arxiv_2405_01166.theta, SimpleGraph.fromRel_adj,
      OMA.S_arxiv_2405_01166.thetaRel, hex2, OMA.S_arxiv_2405_01166.pathVertex]
    fin_cases x <;> fin_cases y <;> simp
  constructor
  · intro h
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact h 1 0 ((hadj 1 0).mpr (by decide))
    · exact h 1 2 ((hadj 1 2).mpr (by decide))
    · exact h 3 0 ((hadj 3 0).mpr (by decide))
    · exact h 3 2 ((hadj 3 2).mpr (by decide))
    · exact h 4 0 ((hadj 4 0).mpr (by decide))
    · exact h 4 2 ((hadj 4 2).mpr (by decide))
  · rintro ⟨h10, h12, h30, h32, h40, h42⟩ x y hxy
    rw [hadj] at hxy
    rcases hxy with ⟨rfl, rfl | rfl | rfl⟩ | ⟨rfl, rfl | rfl | rfl⟩ |
      ⟨rfl, rfl | rfl | rfl⟩ | ⟨rfl, rfl | rfl | rfl⟩
    · exact h10.symm
    · exact h30.symm
    · exact h40.symm
    · exact h12.symm
    · exact h32.symm
    · exact h42.symm
    · exact h10
    · exact h30
    · exact h40
    · exact h12
    · exact h32
    · exact h42

lemma sum_triple_ite_eq_pow_three {R : Type*} [CommRing R] {α : Type*} [Fintype α] [DecidableEq α]
    (i j : α) (f : α → R) :
    (∑ q : α × α × α,
        if q.1 ≠ i ∧ q.1 ≠ j ∧ q.2.1 ≠ i ∧ q.2.1 ≠ j ∧ q.2.2 ≠ i ∧ q.2.2 ≠ j
        then f i * f j * (f q.1 * f q.2.1 * f q.2.2)
        else 0) =
      f i * f j * (∑ c ∈ (Finset.univ.erase i).erase j, f c) ^ 3 := by
  set S : Finset α := (Finset.univ.erase i).erase j
  have hmem : ∀ c : α, c ∈ S ↔ c ≠ i ∧ c ≠ j := by
    intro c
    simp [S, and_comm]
  have hpow :
      f i * f j * (∑ c ∈ S, f c) ^ 3 =
        ∑ c₁ ∈ S, ∑ c₂ ∈ S, ∑ c₃ ∈ S, f i * f j * (f c₁ * f c₂ * f c₃) := by
    rw [pow_three, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c₁ _ => ?_
    rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c₂ _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c₃ _ => ?_
    ring
  rw [hpow]
  have hsum_mem : ∀ (g : α → R), ∑ c ∈ S, g c = ∑ c : α, if c ∈ S then g c else 0 := by
    intro g
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  simp_rw [Fintype.sum_prod_type]
  rw [hsum_mem]
  refine Finset.sum_congr rfl fun c₁ _ => ?_
  by_cases h1 : c₁ ∈ S
  · rw [if_pos h1, hsum_mem]
    refine Finset.sum_congr rfl fun c₂ _ => ?_
    by_cases h2 : c₂ ∈ S
    · rw [if_pos h2, hsum_mem]
      refine Finset.sum_congr rfl fun c₃ _ => ?_
      by_cases h3 : c₃ ∈ S
      · rw [if_pos h3, if_pos ⟨(hmem c₁).mp h1 |>.1, (hmem c₁).mp h1 |>.2,
          (hmem c₂).mp h2 |>.1, (hmem c₂).mp h2 |>.2,
          (hmem c₃).mp h3 |>.1, (hmem c₃).mp h3 |>.2⟩]
      · rw [if_neg h3, if_neg]
        rintro ⟨_, _, _, _, ha, hb⟩
        exact h3 ((hmem c₃).mpr ⟨ha, hb⟩)
    · rw [if_neg h2]
      apply Finset.sum_eq_zero
      intro c₃ _
      rw [if_neg]
      rintro ⟨_, _, ha, hb, _, _⟩
      exact h2 ((hmem c₂).mpr ⟨ha, hb⟩)
  · rw [if_neg h1]
    apply Finset.sum_eq_zero
    intro c₂ _
    apply Finset.sum_eq_zero
    intro c₃ _
    rw [if_neg]
    rintro ⟨ha, hb, _, _, _, _⟩
    exact h1 ((hmem c₁).mpr ⟨ha, hb⟩)

open Classical in
lemma sum_theta_2_2_2_poly {R : Type*} [CommRing R] (N : ℕ) (f : Fin N → R) :
    (∑ κ ∈ (Finset.univ : Finset (Fin (2 + 2 + 2 - 1) → Fin N)).filter
        (fun κ => ∀ x y, (OMA.S_arxiv_2405_01166.theta 2 2 2).Adj x y → κ x ≠ κ y),
        ∏ v, f (κ v)) =
      ∑ i : Fin N, f i ^ 2 * ((∑ c : Fin N, f c) - f i) ^ 3 +
        ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
          f i * f j * ((∑ c : Fin N, f c) - f i - f j) ^ 3 := by
  rw [Finset.sum_filter]
  let e : (Fin 5 → Fin N) ≃ (Fin N × Fin N) × (Fin N × Fin N × Fin N) :=
    { toFun := fun κ => ((κ 0, κ 2), (κ 1, κ 3, κ 4))
      invFun := fun p v => match v with
        | ⟨0, _⟩ => p.1.1
        | ⟨1, _⟩ => p.2.1
        | ⟨2, _⟩ => p.1.2
        | ⟨3, _⟩ => p.2.2.1
        | ⟨4, _⟩ => p.2.2.2
      left_inv := fun κ => by
        funext v
        fin_cases v <;> rfl
      right_inv := fun p => by
        rcases p with ⟨⟨c0, c2⟩, ⟨c1, c3, c4⟩⟩
        rfl }
  have hbij :
      (∑ κ : Fin (2 + 2 + 2 - 1) → Fin N,
          if ∀ x y : Fin (2 + 2 + 2 - 1), (OMA.S_arxiv_2405_01166.theta 2 2 2).Adj x y → κ x ≠ κ y
          then ∏ v : Fin (2 + 2 + 2 - 1), f (κ v)
          else 0) =
        ∑ p : (Fin N × Fin N) × (Fin N × Fin N × Fin N),
          if p.2.1 ≠ p.1.1 ∧ p.2.1 ≠ p.1.2 ∧ p.2.2.1 ≠ p.1.1 ∧ p.2.2.1 ≠ p.1.2 ∧
              p.2.2.2 ≠ p.1.1 ∧ p.2.2.2 ≠ p.1.2
          then f p.1.1 * f p.1.2 * (f p.2.1 * f p.2.2.1 * f p.2.2.2)
          else 0 := by
    refine Fintype.sum_equiv e _ _ fun κ => ?_
    have hiff := proper_theta_2_2_2_iff N κ
    have hprod : ∏ v : Fin 5, f (κ v) = f (κ 0) * f (κ 2) * (f (κ 1) * f (κ 3) * f (κ 4)) := by
      rw [Fin.prod_univ_five]
      ring
    simp only [e, Equiv.coe_fn_mk, hiff, hprod]
  rw [hbij, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp_rw [sum_triple_ite_eq_pow_three]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  congr 1
  · have her : (Finset.univ.erase i).erase i = Finset.univ.erase i := Finset.erase_idem
    rw [her, Finset.sum_erase_eq_sub (Finset.mem_univ i)]
    ring
  · refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.sum_erase_eq_sub hj, Finset.sum_erase_eq_sub (Finset.mem_univ i)]

lemma chromSymm_theta_2_2_2_sum (N : ℕ) :
    OMA.S_arxiv_2405_01166.chromSymm (OMA.S_arxiv_2405_01166.theta 2 2 2) N =
      ∑ i : Fin N, (MvPolynomial.X i : MvPolynomial (Fin N) ℚ) ^ 2 *
          (MvPolynomial.esymm (Fin N) ℚ 1 - MvPolynomial.X i) ^ 3 +
        ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
          (MvPolynomial.X i : MvPolynomial (Fin N) ℚ) * MvPolynomial.X j *
            (MvPolynomial.esymm (Fin N) ℚ 1 - MvPolynomial.X i - MvPolynomial.X j) ^ 3 := by
  have h := sum_theta_2_2_2_poly N (fun c : Fin N => (MvPolynomial.X c : MvPolynomial (Fin N) ℚ))
  simp_rw [← MvPolynomial.esymm_one] at h
  rw [← h]
  unfold OMA.S_arxiv_2405_01166.chromSymm
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext κ
  simp

lemma chromSymm_theta_2_2_2 (N : ℕ) :
    OMA.S_arxiv_2405_01166.chromSymm (OMA.S_arxiv_2405_01166.theta 2 2 2) N =
      MvPolynomial.esymm (Fin N) ℚ 2 * MvPolynomial.esymm (Fin N) ℚ 2 *
          MvPolynomial.esymm (Fin N) ℚ 1 +
        MvPolynomial.esymm (Fin N) ℚ 3 * MvPolynomial.esymm (Fin N) ℚ 2 +
        (9 : ℚ) • (MvPolynomial.esymm (Fin N) ℚ 4 * MvPolynomial.esymm (Fin N) ℚ 1) +
        (35 : ℚ) • MvPolynomial.esymm (Fin N) ℚ 5 := by
  rw [chromSymm_theta_2_2_2_sum]
  set e1 : MvPolynomial (Fin N) ℚ := MvPolynomial.esymm (Fin N) ℚ 1
  set p1 : MvPolynomial (Fin N) ℚ := MvPolynomial.psum (Fin N) ℚ 1
  set p2 : MvPolynomial (Fin N) ℚ := MvPolynomial.psum (Fin N) ℚ 2
  set p3 : MvPolynomial (Fin N) ℚ := MvPolynomial.psum (Fin N) ℚ 3
  set p4 : MvPolynomial (Fin N) ℚ := MvPolynomial.psum (Fin N) ℚ 4
  set p5 : MvPolynomial (Fin N) ℚ := MvPolynomial.psum (Fin N) ℚ 5
  have hsplit :
      (∑ i : Fin N, (MvPolynomial.X i : MvPolynomial (Fin N) ℚ) ^ 2 * (e1 - MvPolynomial.X i) ^ 3) +
        (∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
          (MvPolynomial.X i : MvPolynomial (Fin N) ℚ) * MvPolynomial.X j *
            (e1 - MvPolynomial.X i - MvPolynomial.X j) ^ 3) =
      (∑ i : Fin N, ∑ j : Fin N,
          (MvPolynomial.X i : MvPolynomial (Fin N) ℚ) * MvPolynomial.X j *
            (e1 - MvPolynomial.X i - MvPolynomial.X j) ^ 3) +
        ∑ i : Fin N,
          (MvPolynomial.X i : MvPolynomial (Fin N) ℚ) ^ 2 *
            ((e1 - MvPolynomial.X i) ^ 3 - (e1 - MvPolynomial.X i - MvPolynomial.X i) ^ 3) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    ring
  rw [hsplit]
  have hdouble :
      (∑ i : Fin N, ∑ j : Fin N,
          (MvPolynomial.X i : MvPolynomial (Fin N) ℚ) * MvPolynomial.X j *
            (e1 - MvPolynomial.X i - MvPolynomial.X j) ^ 3) =
        e1 ^ 3 * p1 ^ 2 - 6 * e1 ^ 2 * p2 * p1 + 6 * e1 * p3 * p1 + 6 * e1 * p2 ^ 2 -
          2 * p4 * p1 - 6 * p3 * p2 := by
    have hterm : ∀ i j : Fin N,
        (MvPolynomial.X i : MvPolynomial (Fin N) ℚ) * MvPolynomial.X j *
            (e1 - MvPolynomial.X i - MvPolynomial.X j) ^ 3 =
          e1 ^ 3 * (MvPolynomial.X i ^ 1 * MvPolynomial.X j ^ 1) -
          3 * e1 ^ 2 * (MvPolynomial.X i ^ 2 * MvPolynomial.X j ^ 1) -
          3 * e1 ^ 2 * (MvPolynomial.X i ^ 1 * MvPolynomial.X j ^ 2) +
          3 * e1 * (MvPolynomial.X i ^ 3 * MvPolynomial.X j ^ 1) +
          6 * e1 * (MvPolynomial.X i ^ 2 * MvPolynomial.X j ^ 2) +
          3 * e1 * (MvPolynomial.X i ^ 1 * MvPolynomial.X j ^ 3) -
          (MvPolynomial.X i ^ 4 * MvPolynomial.X j ^ 1) -
          3 * (MvPolynomial.X i ^ 3 * MvPolynomial.X j ^ 2) -
          3 * (MvPolynomial.X i ^ 2 * MvPolynomial.X j ^ 3) -
          (MvPolynomial.X i ^ 1 * MvPolynomial.X j ^ 4) := by
      intro i j
      ring
    simp_rw [hterm]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
    change e1 ^ 3 * (p1 * p1) - 3 * e1 ^ 2 * (p2 * p1) - 3 * e1 ^ 2 * (p1 * p2) +
      3 * e1 * (p3 * p1) + 6 * e1 * (p2 * p2) + 3 * e1 * (p1 * p3) -
      p4 * p1 - 3 * (p3 * p2) - 3 * (p2 * p3) - p1 * p4 = _
    ring
  have hdiag :
      (∑ i : Fin N,
          (MvPolynomial.X i : MvPolynomial (Fin N) ℚ) ^ 2 *
            ((e1 - MvPolynomial.X i) ^ 3 - (e1 - MvPolynomial.X i - MvPolynomial.X i) ^ 3)) =
        3 * e1 ^ 2 * p3 - 9 * e1 * p4 + 7 * p5 := by
    have hterm : ∀ i : Fin N,
        (MvPolynomial.X i : MvPolynomial (Fin N) ℚ) ^ 2 *
            ((e1 - MvPolynomial.X i) ^ 3 - (e1 - MvPolynomial.X i - MvPolynomial.X i) ^ 3) =
          3 * e1 ^ 2 * MvPolynomial.X i ^ 3 - 9 * e1 * MvPolynomial.X i ^ 4 +
            7 * MvPolynomial.X i ^ 5 := by
      intro i
      ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rfl
  rw [hdouble, hdiag]
  simp only [p1, p2, p3, p4, p5, e1, psum_one_eq_esymm, psum_two_eq_esymm,
    psum_three_eq_esymm, psum_four_eq_esymm, psum_five_eq_esymm, Algebra.smul_def, map_ofNat]
  ring

lemma ePositive_theta_2_2_2 :
    OMA.S_arxiv_2405_01166.EPositive (OMA.S_arxiv_2405_01166.theta 2 2 2) := by
  unfold OMA.S_arxiv_2405_01166.EPositive
  rw [chromSymm_theta_2_2_2 5]
  refine epos_add 5 5 ?_ ?_
  · refine epos_add 5 5 ?_ ?_
    · refine epos_add 5 5 ?_ ?_
      · exact epos_mul 5 4 1 (epos_mul 5 2 2 (epos_esymm 5 2) (epos_esymm 5 2)) (epos_esymm 5 1)
      · exact epos_mul 5 3 2 (epos_esymm 5 3) (epos_esymm 5 2)
    · exact epos_smul 5 5 (by norm_num) (epos_mul 5 4 1 (epos_esymm 5 4) (epos_esymm 5 1))
  · exact epos_smul 5 5 (by norm_num) (epos_esymm 5 5)

/-! ### Reduction split -/

/-- The entire infinite family of theta graphs `θ_{a, 2, 1}` (`a ≥ 2`) is e-positive. -/
def H1 : Prop :=
  ∀ a : ℕ, 2 ≤ a → OMA.S_arxiv_2405_01166.EPositive (OMA.S_arxiv_2405_01166.theta a 2 1)

/-- Remaining open cases of the theta graph e-positivity conjecture, excluding the infinite family
`(a, 2, 1)` and the resolved case `(2, 2, 2)`. -/
def H2 : Prop :=
  ∀ a b c : ℕ, b ≤ a → c ≤ b → 2 ≤ b → 1 ≤ c →
    ¬ (b = 2 ∧ c = 1) → ¬ (a = 2 ∧ b = 2 ∧ c = 2) →
    OMA.S_arxiv_2405_01166.EPositive (OMA.S_arxiv_2405_01166.theta a b c)

/-- Main reduction theorem for arxiv-2405.01166. -/
theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2405_01166.main := by
  intro h1 h2 a b c hba hcb hb hc
  by_cases hbc1 : b = 2 ∧ c = 1
  · rcases hbc1 with ⟨rfl, rfl⟩
    exact h1 a hba
  · by_cases h222 : a = 2 ∧ b = 2 ∧ c = 2
    · rcases h222 with ⟨rfl, rfl, rfl⟩
      exact ePositive_theta_2_2_2
    · exact h2 a b c hba hcb hb hc hbc1 h222

end OMA.R_arxiv_2405_01166_R2
