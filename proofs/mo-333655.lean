import OMAStatements.S_mo_333655

-- Crux: For every n : ℕ and G : RationalLinearGroup n, there exists B : GL (Fin n) ℚ
-- such that for every b : GL (Fin n) ℚ, e : Fin n → ℤ and t : ℝˣ, if
-- isCentralCocharacter G b e, then the real matrix
-- (GeneralLinearGroup.map (algebraMap ℚ ℝ) B)⁻¹ * cocharacterValue b e t *
-- GeneralLinearGroup.map (algebraMap ℚ ℝ) B has zero entry (i,j) for every i j : Fin n
-- with i ≠ j.

open OMA.S_mo_333655 Matrix Set Filter
open scoped RestrictedProduct Topology
open Module Module.End

namespace OMA

private def inBasis {n : ℕ} {K : Type} [Field K] (b x : GL (Fin n) K) : GL (Fin n) K :=
  b⁻¹ * x * b

private theorem map_inBasis {n : ℕ} {K L : Type} [Field K] [Field L] (f : K →+* L)
    (b x : GL (Fin n) K) :
    GeneralLinearGroup.map f (inBasis b x) =
      inBasis (GeneralLinearGroup.map f b) (GeneralLinearGroup.map f x) := by
  simp [inBasis]

private def unitTwo (K : Type) [Field K] [CharZero K] : Kˣ :=
  Units.mk0 2 (by norm_num)

private theorem diagonalPowers_val {n : ℕ} {K : Type} [Field K]
    (e : Fin n → ℤ) (t : Kˣ) :
    (diagonalPowers e t).val = diagonal (fun i => (t : K) ^ e i) := by
  ext i j
  by_cases hij : i = j <;> simp [diagonalPowers, Matrix.diagonal_apply, hij]

private theorem map_diagonalPowers {n : ℕ} {K L : Type} [Field K] [Field L] (f : K →+* L)
    (e : Fin n → ℤ) (t : Kˣ) :
    GeneralLinearGroup.map f (diagonalPowers e t) = diagonalPowers e (Units.map f t) := by
  apply Units.ext
  change (diagonalPowers e t).val.map f = _
  rw [diagonalPowers_val, diagonalPowers_val]
  ext i j
  by_cases hij : i = j <;> simp [Matrix.diagonal_apply, hij]

private theorem map_cocharacter {n : ℕ} {K : Type} [Field K] [Algebra ℚ K]
    (b : GL (Fin n) ℚ) (e : Fin n → ℤ) (t : ℚˣ) :
    GeneralLinearGroup.map (algebraMap ℚ K) (cocharacterValue b e t) =
      cocharacterValue b e (Units.map (algebraMap ℚ K) t) := by
  simp [cocharacterValue, map_diagonalPowers, ← GeneralLinearGroup.map_comp_apply]

private noncomputable def ofBasis {n : ℕ} {K : Type} [Field K]
    (B : Basis (Fin n) K (Fin n → K)) : GL (Fin n) K :=
  GeneralLinearGroup.toLin.symm (LinearMap.GeneralLinearGroup.ofLinearEquiv B.equivFun.symm)

private theorem toLin'_inBasis {n : ℕ} {K : Type} [Field K]
    (B : Basis (Fin n) K (Fin n → K)) (A : GL (Fin n) K) :
    (inBasis (ofBasis B) A).val.toLin' = B.equivFun.toLinearMap ∘ₗ
      A.val.toLin' ∘ₗ B.equivFun.symm.toLinearMap := by
  change (GeneralLinearGroup.toLin (inBasis (ofBasis B) A)).val = _
  simp only [inBasis, map_mul, map_inv, ofBasis, MulEquiv.apply_symm_apply]
  rfl

private theorem toLin'_inBasis_eq_toMatrix {n : ℕ} {K : Type} [Field K]
    (B : Basis (Fin n) K (Fin n → K)) (A : GL (Fin n) K) :
    (inBasis (ofBasis B) A).val = A.val.toLin'.toMatrix B B := by
  apply Matrix.toLin'.injective
  rw [toLin'_inBasis]
  ext v j
  simp [Matrix.toLin'_apply, LinearMap.toMatrix_apply, Matrix.mulVec, dotProduct,
    Basis.equivFun_apply, Pi.single_apply, mul_ite]

-- The joint eigenspaces span, so a basis can be chosen from their union.
private theorem joint_basis {ι : Type} {n : ℕ}
    (f : ι → Module.End ℚ (Fin n → ℚ)) (hc : Pairwise fun i j => Commute (f i) (f j))
    (hs : ∀ i, ⨆ μ, (f i).eigenspace μ = ⊤)
    (he : ∀ i μ, (f i).maxGenEigenspace μ = (f i).eigenspace μ) :
    ∃ B : Basis (Fin n) ℚ (Fin n → ℚ), ∀ i j, ∃ μ : ℚ, f i (B j) = μ • B j := by
  classical
  have h := iSup_iInf_maxGenEigenspace_eq_top_of_iSup_maxGenEigenspace_eq_top_of_commute f hc
    (by simpa only [he] using hs)
  rw [show (⨆ χ : ι → ℚ, ⨅ i, (f i).maxGenEigenspace (χ i)) =
      ⨆ χ : ι → ℚ, ⨅ i, (f i).eigenspace (χ i) by simp only [he]] at h
  let S := ⋃ χ : ι → ℚ, (↑(⨅ i, (f i).eigenspace (χ i)) : Set (Fin n → ℚ))
  have hS : Submodule.span ℚ S = ⊤ := by
    dsimp [S]
    simpa only [Submodule.span_iUnion, Submodule.span_eq] using h
  have hd : finrank ℚ (Submodule.span ℚ S) = n := by rw [hS, finrank_top]; simp
  have hex := Submodule.exists_fun_fin_finrank_span_eq ℚ S
  rw [hd] at hex
  obtain ⟨v, hv, hspan, hli⟩ := hex
  let B := Basis.mk hli (by rw [hspan, hS])
  refine ⟨B, fun i j => ?_⟩
  obtain ⟨χ, hχ⟩ := Set.mem_iUnion.mp (hv j)
  refine ⟨χ i, (mem_eigenspace_iff.mp ?_)⟩
  simpa only [B, Basis.mk_apply] using (iInf_le (fun i => (f i).eigenspace (χ i)) i) hχ

private theorem cocharacter_at_two_commute {n : ℕ} (G : RationalLinearGroup n)
    {b c : GL (Fin n) ℚ} {e d : Fin n → ℤ}
    (hb : isCentralCocharacter G b e) (hc : isCentralCocharacter G c d) :
    Commute (cocharacterValue b e (unitTwo ℚ)) (cocharacterValue c d (unitTwo ℚ)) := by
  let f := GeneralLinearGroup.map (n := Fin n) (algebraMap ℚ Qbar)
  have hf : Function.Injective f := by
    intro x y h
    apply GeneralLinearGroup.ext
    intro i j
    exact (algebraMap ℚ Qbar).injective (congrArg (fun z : GL (Fin n) Qbar => z.val i j) h)
  change _ * _ = _ * _
  apply hf
  simp only [map_mul]
  have hu : Units.map (algebraMap ℚ Qbar) (unitTwo ℚ) = unitTwo Qbar := by
    apply Units.ext
    simp [unitTwo]
  have hm (x : GL (Fin n) ℚ) (w : Fin n → ℤ) :
      f (cocharacterValue x w (unitTwo ℚ)) = cocharacterValue x w (unitTwo Qbar) := by
    dsimp [f]
    rw [map_cocharacter, hu]
  rw [hm, hm]
  exact ((hb (unitTwo Qbar)).2 ⟨_, (hc (unitTwo Qbar)).1⟩).eq

private theorem exists_diagonal_at_two {n : ℕ} (G : RationalLinearGroup n) :
    ∃ B : GL (Fin n) ℚ, ∀ (b : GL (Fin n) ℚ) (e : Fin n → ℤ),
      isCentralCocharacter G b e → (inBasis B (cocharacterValue b e (unitTwo ℚ))).val.IsDiag := by
  classical
  let I := {x : GL (Fin n) ℚ × (Fin n → ℤ) // isCentralCocharacter G x.1 x.2}
  let A (i : I) : GL (Fin n) ℚ := cocharacterValue i.val.1 i.val.2 (unitTwo ℚ)
  let f (i : I) : Module.End ℚ (Fin n → ℚ) := (A i).val.toLin'
  have hc : Pairwise fun i j => Commute (f i) (f j) := by
    intro i j _
    exact ((cocharacter_at_two_commute G i.property j.property).map
      (Units.coeHom (Matrix (Fin n) (Fin n) ℚ))).map Matrix.toLinAlgEquiv'
  have hind (i : I) : ∃ B : Basis (Fin n) ℚ (Fin n → ℚ), ∃ d : Fin n → ℚ,
      f i = (diagonal d).toLin B B := by
    let E := (LinearMap.GeneralLinearGroup.generalLinearEquiv ℚ (Fin n → ℚ))
      (GeneralLinearGroup.toLin i.val.1)
    let B := Basis.ofEquivFun E.symm
    have hB : ofBasis B = i.val.1 := by
      apply GeneralLinearGroup.toLin.injective
      apply (LinearMap.GeneralLinearGroup.generalLinearEquiv ℚ (Fin n → ℚ)).injective
      simp only [ofBasis, B, E, MulEquiv.apply_symm_apply, Basis.ofEquivFun_equivFun,
        LinearEquiv.symm_symm]
      rfl
    refine ⟨B, fun j => (2 : ℚ) ^ i.val.2 j, ?_⟩
    have he := toLin'_inBasis_eq_toMatrix B (A i)
    rw [hB] at he
    have hval : (inBasis i.val.1 (A i)).val = diagonal (fun j => (2 : ℚ) ^ i.val.2 j) := by
      simp [A, inBasis, cocharacterValue, diagonalPowers_val, unitTwo, mul_assoc]
    rw [hval] at he
    change (A i).val.toLin' = _
    rw [he, Matrix.toLin_toMatrix]
  have hs (i : I) : ⨆ μ, (f i).eigenspace μ = ⊤ := by
    obtain ⟨B, d, h⟩ := hind i
    rw [h, Matrix.iSup_eigenspace_toLin_diagonal_eq_top]
  have he (i : I) (μ : ℚ) : (f i).maxGenEigenspace μ = (f i).eigenspace μ := by
    obtain ⟨B, d, h⟩ := hind i
    rw [h, Matrix.maxGenEigenspace_toLin_diagonal_eq_eigenspace]
  obtain ⟨B, hB⟩ := joint_basis f hc hs he
  refine ⟨ofBasis B, fun b e h j k hjk => ?_⟩
  let i : I := ⟨(b, e), h⟩
  change (inBasis (ofBasis B) (A i)).val j k = 0
  obtain ⟨μ, hμ⟩ := hB i k
  rw [toLin'_inBasis_eq_toMatrix, LinearMap.toMatrix_apply, show (A i).val.toLin' = f i from rfl,
    hμ]
  simp [Basis.repr_self, Ne.symm hjk]

private theorem column_nonzero {n : ℕ} {K : Type} [Field K]
    (y : GL (Fin n) K) (j : Fin n) : ∃ i, y.val i j ≠ 0 := by
  by_contra! h
  have hh : (y⁻¹).val * y.val = 1 := congrArg Units.val (inv_mul_cancel y)
  have h0 := congrArg (fun A : Matrix (Fin n) (Fin n) K => A j j) hh
  simp [Matrix.mul_apply, h] at h0

-- The support of each column of the change of basis lies in one weight space.
-- Distinct integer weights are distinguished by their powers of two.
private theorem real_diagonal_of_at_two {n : ℕ} (B b : GL (Fin n) ℚ) (e : Fin n → ℤ)
    (h : (inBasis B (cocharacterValue b e (unitTwo ℚ))).val.IsDiag) (t : ℝˣ) :
    (inBasis (GeneralLinearGroup.map (algebraMap ℚ ℝ) B) (cocharacterValue b e t)).val.IsDiag := by
  let B' := GeneralLinearGroup.map (algebraMap ℚ ℝ) B
  let b' := GeneralLinearGroup.map (algebraMap ℚ ℝ) b
  let y := b'⁻¹ * B'
  let A (u : ℝˣ) := (inBasis B' (cocharacterValue b e u)).val
  have hc (u : ℝˣ) : diagonal (fun i => (u : ℝ) ^ e i) * y.val = y.val * A u := by
    rw [← diagonalPowers_val]
    exact congrArg Units.val (show diagonalPowers e u * y =
      y * inBasis B' (cocharacterValue b e u) by simp [y, A, inBasis, cocharacterValue, b', mul_assoc])
  have hu : Units.map (algebraMap ℚ ℝ) (unitTwo ℚ) = unitTwo ℝ := by
    apply Units.ext
    simp [unitTwo]
  have hA : (A (unitTwo ℝ)).IsDiag := by
    have hm := h.map (f := algebraMap ℚ ℝ) (map_zero _)
    change (GeneralLinearGroup.map (algebraMap ℚ ℝ)
      (inBasis B (cocharacterValue b e (unitTwo ℚ)))).val.IsDiag at hm
    rwa [map_inBasis, map_cocharacter, hu] at hm
  have h₂ := hc (unitTwo ℝ)
  rw [← hA.diagonal_diag] at h₂
  have hentry (i j : Fin n) (hij : y.val i j ≠ 0) :
      (2 : ℝ) ^ e i = (A (unitTwo ℝ)).diag j := by
    have hh := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M i j) h₂
    simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, unitTwo, Units.val_mk0] at hh
    exact mul_right_cancel₀ hij (hh.trans (mul_comm _ _))
  choose k hk using column_nonzero y
  have hz (i j : Fin n) (hij : y.val i j ≠ 0) : e i = e (k j) :=
    zpow_right_injective₀ (show (0 : ℝ) < 2 by norm_num) (by norm_num)
      ((hentry i j hij).trans (hentry (k j) j (hk j)).symm)
  have hdiag : diagonal (fun i => (t : ℝ) ^ e i) * y.val =
      y.val * diagonal (fun j => (t : ℝ) ^ e (k j)) := by
    ext i j
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
    by_cases hij : y.val i j = 0
    · simp [hij]
    · rw [hz i j hij, mul_comm]
  have hinv : (y⁻¹).val * y.val = 1 := congrArg Units.val (inv_mul_cancel y)
  have hh := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => (y⁻¹).val * M)
    ((hc t).symm.trans hdiag)
  have hEq : A t = diagonal (fun j => (t : ℝ) ^ e (k j)) := by
    simpa only [← mul_assoc, hinv, one_mul] using hh
  change (A t).IsDiag
  rw [hEq]
  exact Matrix.isDiag_diagonal _

private theorem common_split_basis {n : ℕ} (G : RationalLinearGroup n) :
    ∃ B : GL (Fin n) ℚ, ∀ (b : GL (Fin n) ℚ) (e : Fin n → ℤ) (t : ℝˣ),
      isCentralCocharacter G b e →
      (inBasis (GeneralLinearGroup.map (algebraMap ℚ ℝ) B) (cocharacterValue b e t)).val.IsDiag := by
  obtain ⟨B, hB⟩ := exists_diagonal_at_two G
  exact ⟨B, fun b e t h => real_diagonal_of_at_two B b e (hB b e h) t⟩

-- Track entries of both a matrix and its inverse.
private abbrev Entry (n : ℕ) := Bool × Fin n × Fin n

private def entry {n : ℕ} {K : Type} [CommRing K] (x : GL (Fin n) K) (i : Entry n) : K :=
  (if i.1 then x else x⁻¹).val i.2.1 i.2.2

private theorem map_entry {n : ℕ} {K L : Type} [CommRing K] [CommRing L]
    (f : K →+* L) (x : GL (Fin n) K) (i : Entry n) :
    entry (GeneralLinearGroup.map f x) i = f (entry x i) := by
  rcases i with ⟨j, k, l⟩
  cases j
  · change ((GeneralLinearGroup.map f x)⁻¹).val k l = f ((x⁻¹).val k l)
    rw [← map_inv, GeneralLinearGroup.map_apply]
  · exact GeneralLinearGroup.map_apply f k l x

private theorem continuous_entry {n : ℕ} {K : Type} [CommRing K] [TopologicalSpace K]
    [IsTopologicalRing K] (i : Entry n) : Continuous (fun x : GL (Fin n) K => entry x i) := by
  rcases i with ⟨j, k, l⟩
  cases j
  · exact (Units.continuous_val.comp continuous_inv).matrix_elem k l
  · exact Units.continuous_val.matrix_elem k l

private theorem padic_nat_norm_le {p : ℕ} [Fact p.Prime] (d : ℕ) : ‖(d : ℚ_[p])‖ ≤ 1 := by
  simpa using Padic.norm_int_le_one (p := p) (d : ℤ)

private theorem integral_entry {n : ℕ} {G : RationalLinearGroup n} {p : Prime}
    {x : G.points ℚ_[p.val]} (hx : x ∈ integralPoints G p) (i : Entry n) :
    ‖entry x.val i‖ ≤ 1 := by
  change x.val ∈ (Subgroup.map (GeneralLinearGroup.map (PadicInt.Coe.ringHom (p := p.val))) ⊤) at hx
  obtain ⟨y, -, he⟩ := hx
  rw [← he, map_entry]
  exact (entry y i).property

private theorem padic_integral_product {n p : ℕ} [Fact p.Prime]
    {X Y : Matrix (Fin n) (Fin n) ℚ_[p]}
    (hX : ∀ i j, ‖X i j‖ ≤ 1) (hY : ∀ i j, ‖Y i j‖ ≤ 1) :
    ∀ i j, ‖(X * Y) i j‖ ≤ 1 := by
  intro i j
  change (X * Y) i j ∈ PadicInt.subring p
  rw [Matrix.mul_apply]
  exact (PadicInt.subring p).sum_mem fun k _ =>
    (PadicInt.subring p).mul_mem (hX i k) (hY k j)

private theorem rat_integral_of_all_padic (q : ℚ)
    (h : ∀ p : Prime, ‖(q : ℚ_[p.val])‖ ≤ 1) : ∃ z : ℤ, (z : ℚ) = q := by
  refine ⟨q.num, Rat.coe_int_num_of_den_eq_one ?_⟩
  by_contra hd
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hd
  letI : Fact p.Prime := ⟨hp⟩
  have hu := PadicInt.isUnit_den (p := p) q (h ⟨p, hp⟩)
  rw [PadicInt.isUnit_iff, PadicInt.norm_def, PadicInt.coe_natCast] at hu
  exact (ne_of_lt ((Padic.norm_natCast_lt_one_iff (p := p)).mpr hpd)) hu

private theorem eventually_padic_rat_norm (q : ℚ) :
    ∀ᶠ p : Prime in cofinite, ‖(q : ℚ_[p.val])‖ ≤ 1 := by
  have hf : ({p : Prime | p.val ≤ q.den} : Set Prime).Finite :=
    (Set.finite_Iic q.den).preimage (fun _ _ _ _ h => Subtype.ext h)
  filter_upwards [hf.compl_mem_cofinite] with p hp
  exact Padic.norm_rat_le_one (fun hd => hp (Nat.le_of_dvd q.den_pos hd))

-- A factorial eventually clears the denominator of a rational approximation.
-- Multiplication by a natural number preserves the p-adic unit ball.
private theorem eventually_padic_scale {p : ℕ} [Fact p.Prime] (x : ℚ_[p]) :
    ∀ᶠ k : ℕ in atTop, ‖(k.factorial : ℚ_[p]) * x‖ ≤ 1 := by
  obtain ⟨q, hq⟩ := Padic.rat_dense p x (show (0 : ℝ) < 1 by norm_num)
  filter_upwards [eventually_ge_atTop q.den] with k hk
  obtain ⟨d, hd⟩ := Nat.dvd_factorial q.den_pos hk
  have hmul : (k.factorial : ℚ_[p]) * (q : ℚ_[p]) = (d : ℚ_[p]) * (q.num : ℚ_[p]) := by
    rw [hd, Nat.cast_mul, mul_comm (q.den : ℚ_[p]), mul_assoc]
    congr 1
    rw [mul_comm]
    exact_mod_cast (Rat.mul_den_eq_num q)
  calc
    ‖(k.factorial : ℚ_[p]) * x‖ =
        ‖(k.factorial : ℚ_[p]) * (x - (q : ℚ_[p])) + (k.factorial : ℚ_[p]) * (q : ℚ_[p])‖ := by
          rw [mul_sub, sub_add_cancel]
    _ ≤ _ := Padic.nonarchimedean _ _
    _ ≤ 1 := by
      rw [max_le_iff, hmul, norm_mul, norm_mul]
      exact ⟨mul_le_one₀ (padic_nat_norm_le _) (norm_nonneg _) hq.le,
        mul_le_one₀ (padic_nat_norm_le _) (norm_nonneg _) (Padic.norm_int_le_one _)⟩

private theorem exists_padic_scale {α : Type} [Finite α]
    (x : (p : Prime) → α → ℚ_[p.val])
    (h : ∀ᶠ p : Prime in cofinite, ∀ i, ‖x p i‖ ≤ 1) :
    ∃ d : ℕ, 0 < d ∧ ∀ p i, ‖(d : ℚ_[p.val]) * x p i‖ ≤ 1 := by
  classical
  have hf := mem_cofinite.mp h
  have he : ∀ᶠ k : ℕ in atTop, ∀ p ∈ {p : Prime | ∀ i, ‖x p i‖ ≤ 1}ᶜ, ∀ i,
      ‖(k.factorial : ℚ_[p.val]) * x p i‖ ≤ 1 :=
    hf.eventually_all.mpr fun p _ => Filter.eventually_all.mpr fun i => eventually_padic_scale (x p i)
  obtain ⟨k, hk⟩ := he.exists
  refine ⟨k.factorial, Nat.factorial_pos _, fun p i => ?_⟩
  by_cases hp : ∀ i, ‖x p i‖ ≤ 1
  · rw [norm_mul]
    exact mul_le_one₀ (padic_nat_norm_le _) (norm_nonneg _) (hp i)
  · exact hk p hp i

private theorem inBasis_mul {n : ℕ} {K : Type} [Field K] (b x y : GL (Fin n) K) :
    inBasis b (x * y) = inBasis b x * inBasis b y := by
  simp [inBasis, mul_assoc]

private theorem inBasis_inv {n : ℕ} {K : Type} [Field K] (b x : GL (Fin n) K) :
    inBasis b x⁻¹ = (inBasis b x)⁻¹ := by
  simp [inBasis, mul_assoc]

private theorem continuous_inBasis {n : ℕ} {K : Type} [Field K] [TopologicalSpace K]
    [IsTopologicalRing K] (b : GL (Fin n) K) : Continuous (inBasis b) := by
  unfold inBasis
  fun_prop

private abbrev FiniteAdeles {n : ℕ} (G : RationalLinearGroup n) :=
  Πʳ p : Prime, [G.points ℚ_[p.val], integralPoints G p]

private noncomputable def atPrime {n : ℕ} {G : RationalLinearGroup n} (b : GL (Fin n) ℚ)
    (p : Prime) (x : G.points ℚ_[p.val]) (i : Entry n) : ℚ_[p.val] :=
  entry (inBasis (GeneralLinearGroup.map (algebraMap ℚ ℚ_[p.val]) b) x.val) i

private theorem padic_inBasis {n p : ℕ} [Fact p.Prime] (b x : GL (Fin n) ℚ_[p])
    (hb : ∀ i, ‖entry b i‖ ≤ 1) (hx : ∀ i, ‖entry x i‖ ≤ 1) :
    ∀ i, ‖entry (inBasis b x) i‖ ≤ 1 := by
  have aux (y : GL (Fin n) ℚ_[p]) (hy : ∀ i j, ‖y.val i j‖ ≤ 1) :
      ∀ i j, ‖(inBasis b y).val i j‖ ≤ 1 :=
    padic_integral_product (padic_integral_product (fun i j => hb (false, i, j)) hy)
      (fun i j => hb (true, i, j))
  rintro ⟨k, i, j⟩
  cases k
  · change ‖((inBasis b x)⁻¹).val i j‖ ≤ 1
    rw [← inBasis_inv]
    exact aux x⁻¹ (fun i j => hx (false, i, j)) i j
  · exact aux x (fun i j => hx (true, i, j)) i j

private theorem eventually_atPrime_of_integral {n : ℕ} (G : RationalLinearGroup n)
    (b : GL (Fin n) ℚ) :
    ∀ᶠ p : Prime in cofinite, ∀ x ∈ integralPoints G p, ∀ i, ‖atPrime b p x i‖ ≤ 1 := by
  filter_upwards [Filter.eventually_all.mpr (fun i : Entry n => eventually_padic_rat_norm (entry b i))]
    with p hp x hx
  refine padic_inBasis _ _ ?_ (integral_entry hx)
  intro i
  rw [map_entry]
  exact hp i

-- On each principal subproduct only finitely many coordinate conditions remain.
private theorem rp_open {n : ℕ} {G : RationalLinearGroup n}
    (W : (p : Prime) → Set (G.points ℚ_[p.val]))
    (ho : ∀ p, IsOpen (W p))
    (he : ∀ᶠ p : Prime in cofinite, (integralPoints G p : Set _) ⊆ W p) :
    IsOpen {a : FiniteAdeles G | ∀ p, a p ∈ W p} := by
  change @IsOpen _ (RestrictedProduct.topologicalSpace _ _ cofinite) _
  rw [RestrictedProduct.topologicalSpace_eq_iSup]
  apply isOpen_iSup_iff.mpr
  intro S
  apply isOpen_iSup_iff.mpr
  intro hS
  apply isOpen_coinduced.mpr
  let T : Set Prime := S ∩ {p | (integralPoints G p : Set _) ⊆ W p}
  have hS' : S ∈ (cofinite : Filter Prime) := Filter.le_principal_iff.mp hS
  have hT : Tᶜ.Finite := Filter.mem_cofinite.mp (Filter.inter_mem hS' he)
  let Bad : Set Prime := Tᶜ
  letI : Finite (↥Bad) := hT.to_subtype
  let W' (p : Bad) : Set (Πʳ p : Prime, [G.points ℚ_[p.val], integralPoints G p]_[𝓟 S]) :=
    (fun a => a p.val) ⁻¹' W p.val
  convert isOpen_iInter_of_finite (fun p : Bad =>
    (ho p.val).preimage (RestrictedProduct.continuous_eval p.val) : ∀ p, IsOpen (W' p)) using 1
  ext a
  simp only [mem_preimage, mem_setOf_eq, mem_iInter, W']
  change (∀ p, a p ∈ W p) ↔ ∀ p : Bad, a p.val ∈ W p.val
  refine ⟨fun h p => h p.val, fun h p => ?_⟩
  by_cases hp : p ∈ T
  · exact hp.2 (a.property hp.1)
  · exact h ⟨p, hp⟩

private def boundBox {n : ℕ} {G : RationalLinearGroup n} (B : GL (Fin n) ℚ)
    (r : ℕ) (d : ℕ) : Set (AdelicPoints G) :=
  {a | (∀ i, |entry (inBasis (GeneralLinearGroup.map (algebraMap ℚ ℝ) B) a.1.val) i| < (r : ℝ)) ∧
    ∀ p i, ‖(d : ℚ_[p.val]) * atPrime B p (a.2 p) i‖ ≤ 1}

private theorem boundBox_open {n : ℕ} {G : RationalLinearGroup n} (B : GL (Fin n) ℚ) (r d : ℕ) :
    IsOpen (boundBox (G := G) B r d) := by
  let U : Set (G.points ℝ) :=
    ⋂ i : Entry n, {x | |entry (inBasis (GeneralLinearGroup.map (algebraMap ℚ ℝ) B) x.val) i| < (r : ℝ)}
  let W (p : Prime) : Set (G.points ℚ_[p.val]) :=
    ⋂ i : Entry n, {x | ‖(d : ℚ_[p.val]) * atPrime B p x i‖ ≤ 1}
  have hU : IsOpen U :=
    isOpen_iInter_of_finite fun i => isOpen_lt
      (((continuous_entry i).comp ((continuous_inBasis _).comp continuous_subtype_val)).abs)
      continuous_const
  have hW (p : Prime) : IsOpen (W p) := by
    apply isOpen_iInter_of_finite
    intro i
    have hh : IsOpen {x : ℚ_[p.val] | ‖x‖ ≤ 1} := by
      convert IsUltrametricDist.isOpen_closedBall (0 : ℚ_[p.val]) (one_ne_zero : (1 : ℝ) ≠ 0) using 1
      ext z
      simp [Metric.mem_closedBall, dist_zero_right]
    exact hh.preimage (continuous_const.mul ((continuous_entry i).comp
      ((continuous_inBasis _).comp continuous_subtype_val)))
  have he : ∀ᶠ p : Prime in cofinite, (integralPoints G p : Set _) ⊆ W p := by
    filter_upwards [eventually_atPrime_of_integral G B] with p hp x hx
    simp only [W, mem_iInter, mem_setOf_eq]
    intro i
    rw [norm_mul]
    exact mul_le_one₀ (padic_nat_norm_le _) (norm_nonneg _) (hp x hx i)
  have h := hU.prod (rp_open W hW he)
  convert h using 1
  ext a
  simp [boundBox, U, W]

private theorem exists_boundBox {n : ℕ} {G : RationalLinearGroup n} (B : GL (Fin n) ℚ)
    (a : AdelicPoints G) : ∃ (r d : ℕ), 0 < d ∧ a ∈ boundBox B r d := by
  have hr : ∀ᶠ r : ℕ in atTop, ∀ i : Entry n,
      |entry (inBasis (GeneralLinearGroup.map (algebraMap ℚ ℝ) B) a.1.val) i| < (r : ℝ) :=
    Filter.eventually_all.mpr fun i => by
      obtain ⟨r, hr⟩ := exists_nat_gt |entry (inBasis (GeneralLinearGroup.map (algebraMap ℚ ℝ) B) a.1.val) i|
      filter_upwards [eventually_ge_atTop r] with s hs
      exact hr.trans_le (by exact_mod_cast hs)
  obtain ⟨r, hr⟩ := hr.exists
  obtain ⟨d, hd, hh⟩ := exists_padic_scale (fun p i => atPrime B p (a.2 p) i) (by
    filter_upwards [eventually_atPrime_of_integral G B, a.2.property] with p hp ha
    exact hp (a.2 p) ha)
  exact ⟨r, d, hd, hr, hh⟩

private theorem split_finite_one {n : ℕ} {G : RationalLinearGroup n}
    {x : AdelicPoints G} (hx : x ∈ splitCenterPositive G) : x.2 = 1 := by
  let f : AdelicPoints G →* FiniteAdeles G := MonoidHom.snd _ _
  have h : splitCenterPositive G ≤ f.ker := by
    unfold splitCenterPositive
    apply (Subgroup.closure_le f.ker).mpr
    intro y hy
    exact hy.1
  exact h hx

private theorem split_real_diag {n : ℕ} {G : RationalLinearGroup n} {B : GL (Fin n) ℚ}
    (hB : ∀ (b : GL (Fin n) ℚ) (e : Fin n → ℤ) (t : ℝˣ), isCentralCocharacter G b e →
      (inBasis (GeneralLinearGroup.map (algebraMap ℚ ℝ) B) (cocharacterValue b e t)).val.IsDiag)
    {a : AdelicPoints G} (ha : a ∈ splitCenterPositive G) :
    (inBasis (GeneralLinearGroup.map (algebraMap ℚ ℝ) B) a.1.val).val.IsDiag := by
  let b := GeneralLinearGroup.map (algebraMap ℚ ℝ) B
  let D : Subgroup (AdelicPoints G) :=
    { carrier := {x | (inBasis b x.1.val).val.IsDiag}
      one_mem' := by change (inBasis b 1).val.IsDiag; simp [inBasis]
      mul_mem' := by
        intro x y (hx : (inBasis b x.1.val).val.IsDiag) (hy : (inBasis b y.1.val).val.IsDiag)
        change (inBasis b (x.1.val * y.1.val)).val.IsDiag
        rw [inBasis_mul, GeneralLinearGroup.coe_mul, ← hx.diagonal_diag, ← hy.diagonal_diag,
          Matrix.diagonal_mul_diagonal]
        exact Matrix.isDiag_diagonal _
      inv_mem' := by
        intro x (hx : (inBasis b x.1.val).val.IsDiag)
        change (inBasis b x.1.val⁻¹).val.IsDiag
        rw [inBasis_inv, GeneralLinearGroup.coe_inv, ← hx.diagonal_diag, Matrix.inv_diagonal]
        exact Matrix.isDiag_diagonal _ }
  have h : splitCenterPositive G ≤ D := by
    unfold splitCenterPositive
    apply (Subgroup.closure_le D).mpr
    rintro x ⟨_, c, e, t, hct, _, hval⟩
    change (inBasis b x.1.val).val.IsDiag
    rw [hval]
    exact hB c e t hct
  exact h ha

-- Saturation by the split center is a union of translates at the real place.
private theorem open_split_image {n : ℕ} {G : RationalLinearGroup n}
    {U : Set (AdelicPoints G)} (hU : IsOpen U) :
    IsOpen ((QuotientGroup.mk : AdelicPoints G → AdelicPoints G ⧸ splitCenterPositive G) '' U) := by
  rw [← (QuotientGroup.isQuotientMap_mk (splitCenterPositive G)).isCoinducing.isOpen_preimage,
    QuotientGroup.preimage_image_mk_eq_iUnion_image]
  apply isOpen_iUnion
  intro x
  have hx : x.val.2 = 1 := split_finite_one x.property
  have h : IsOpen ((fun a : AdelicPoints G => (a.1 * x.val.1, a.2)) '' U) := by
    apply (Homeomorph.mulRight x.val.1).prodCongr (Homeomorph.refl (FiniteAdeles G)) |>.isOpenMap
    exact hU
  have hEq : (fun a : AdelicPoints G => a * x.val) =
      (fun a => (a.1 * x.val.1, a.2)) := by
    funext a
    apply Prod.ext
    · rfl
    · change a.2 * x.val.2 = a.2
      rw [hx, mul_one]
  rwa [hEq]

private theorem row_nonzero {n : ℕ} {K : Type} [Field K]
    (y : GL (Fin n) K) (i : Fin n) : ∃ j, y.val i j ≠ 0 := by
  by_contra! h
  have hh : y.val * (y⁻¹).val = 1 := congrArg Units.val (mul_inv_cancel y)
  have h0 := congrArg (fun A : Matrix (Fin n) (Fin n) K => A i i) hh
  simp [Matrix.mul_apply, h] at h0

-- A nonzero entry in each row of the rational inverse has magnitude at least 1 / d.
-- The bound on the real inverse therefore bounds each diagonal factor.
private theorem bound_rational_entries {n : ℕ} (q : GL (Fin n) ℚ) (v z : GL (Fin n) ℝ)
    (r d : ℕ) (hd : 0 < d)
    (h : GeneralLinearGroup.map (algebraMap ℚ ℝ) q = v * z)
    (hz : z.val.IsDiag)
    (hV : ∀ i, |entry v i| < (r : ℝ))
    (hQ : ∀ i, ∃ m : ℤ, (m : ℚ) = (d : ℚ) * entry q i) :
    ∀ i j, |(d : ℝ) * (q.val i j : ℝ)| ≤ (d : ℝ) * (r * (d * r)) := by
  let w := GeneralLinearGroup.map (algebraMap ℚ ℝ) q
  have hm : w = v * z := h
  have hi : z * w⁻¹ = v⁻¹ := by
    rw [hm, _root_.mul_inv_rev, ← mul_assoc, mul_inv_cancel, one_mul]
  have hv (i j : Fin n) : (q.val i j : ℝ) = v.val i j * z.val j j := by
    have hh := congrArg (fun x : GL (Fin n) ℝ => x.val i j) hm
    change (q.val i j : ℝ) = (v.val * z.val) i j at hh
    rw [← hz.diagonal_diag, Matrix.mul_diagonal] at hh
    exact hh
  have hv' (i j : Fin n) : (v⁻¹).val i j = z.val i i * ((q⁻¹).val i j : ℝ) := by
    have hh := congrArg (fun x : GL (Fin n) ℝ => x.val i j) hi.symm
    rw [show w⁻¹ = GeneralLinearGroup.map (algebraMap ℚ ℝ) q⁻¹ from (map_inv _ _).symm] at hh
    change (v⁻¹).val i j =
      (z.val * (GeneralLinearGroup.map (algebraMap ℚ ℝ) q⁻¹).val) i j at hh
    rw [← hz.diagonal_diag, Matrix.diagonal_mul] at hh
    exact hh
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hzbound (j : Fin n) : |z.val j j| ≤ (d : ℝ) * r := by
    obtain ⟨k, hk⟩ := row_nonzero q⁻¹ j
    obtain ⟨m, hm⟩ := hQ (false, j, k)
    change (m : ℚ) = (d : ℚ) * (q⁻¹).val j k at hm
    have hm₀ : m ≠ 0 := by
      intro h0
      rw [h0, Int.cast_zero] at hm
      exact (mul_ne_zero (by exact_mod_cast hd.ne') hk) hm.symm
    have hmR : (m : ℝ) = (d : ℝ) * ((q⁻¹).val j k : ℝ) := by exact_mod_cast hm
    have h1 : 1 ≤ |(d : ℝ) * ((q⁻¹).val j k : ℝ)| := by
      rw [← hmR]
      have hZ : (1 : ℤ) ≤ |m| := by have hh := abs_pos.mpr hm₀; omega
      exact_mod_cast hZ
    calc
      |z.val j j| ≤ |z.val j j| * |(d : ℝ) * ((q⁻¹).val j k : ℝ)| :=
        le_mul_of_one_le_right (abs_nonneg _) h1
      _ = |(d : ℝ) * (v⁻¹).val j k| := by
        rw [hv', ← abs_mul]
        congr 1
        ring
      _ = (d : ℝ) * |(v⁻¹).val j k| := by rw [abs_mul, abs_of_nonneg hdR.le]
      _ ≤ _ := mul_le_mul_of_nonneg_left (hV (false, j, k)).le hdR.le
  intro i j
  rw [hv, abs_mul, abs_mul, abs_of_nonneg hdR.le]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul (hV (true, i, j)).le (hzbound j) (abs_nonneg _) (Nat.cast_nonneg r)) hdR.le

-- The scaled rational matrix has integer entries in a fixed finite interval.
private theorem finite_box_lifts {n : ℕ} {G : RationalLinearGroup n} (B : GL (Fin n) ℚ)
    (hB : ∀ (b : GL (Fin n) ℚ) (e : Fin n → ℤ) (t : ℝˣ), isCentralCocharacter G b e →
      (inBasis (GeneralLinearGroup.map (algebraMap ℚ ℝ) B) (cocharacterValue b e t)).val.IsDiag)
    (r d : ℕ) (hd : 0 < d) :
    {g : G.points ℚ | ∃ a ∈ boundBox (G := G) B r d, ∃ s ∈ splitCenterPositive G,
      isDiagonal g (a * s)}.Finite := by
  let N := d * (r * (d * r))
  let S : Set ℚ := (fun m : ℤ => (m : ℚ)) '' Icc (-(N : ℤ)) (N : ℤ)
  have hS : S.Finite := (finite_Icc _ _).image _
  let f (g : G.points ℚ) : Fin n → Fin n → ℚ := fun i j => (d : ℚ) * (inBasis B g.val).val i j
  have hf : Function.Injective f := by
    intro g h hgh
    apply Subtype.ext
    have he : inBasis B g.val = inBasis B h.val := by
      apply GeneralLinearGroup.ext
      intro i j
      apply mul_left_cancel₀ (show (d : ℚ) ≠ 0 by exact_mod_cast hd.ne')
      exact congrFun (congrFun hgh i) j
    simpa [inBasis, mul_assoc] using congrArg (fun x : GL (Fin n) ℚ => B * x * B⁻¹) he
  refine ((Set.Finite.pi' fun _ : Fin n => Set.Finite.pi' fun _ : Fin n => hS).preimage
    hf.injOn).subset ?_
  rintro g ⟨a, ha, s, hs, h⟩
  let q := inBasis B g.val
  have hQ (i : Entry n) : ∃ m : ℤ, (m : ℚ) = (d : ℚ) * entry q i := by
    apply rat_integral_of_all_padic
    intro p
    have hf := h.2 p
    have hsa : (a.2 p).val = GeneralLinearGroup.map (algebraMap ℚ ℚ_[p.val]) g.val := by
      simpa [show s.2 = 1 from split_finite_one hs] using hf
    have hp := ha.2 p i
    rw [atPrime, hsa, ← map_inBasis, map_entry] at hp
    change ‖(algebraMap ℚ ℚ_[p.val]) ((d : ℚ) * entry q i)‖ ≤ 1
    rw [map_mul, map_natCast]
    exact hp
  have hv : GeneralLinearGroup.map (algebraMap ℚ ℝ) q =
      inBasis (GeneralLinearGroup.map (algebraMap ℚ ℝ) B) a.1.val *
      inBasis (GeneralLinearGroup.map (algebraMap ℚ ℝ) B) s.1.val := by
    dsimp only [q]
    rw [map_inBasis, ← h.1, ← inBasis_mul]
    rfl
  have hb := bound_rational_entries q _ _ r d hd hv (split_real_diag hB hs) ha.1 hQ
  change ∀ i j, f g i j ∈ S
  intro i j
  obtain ⟨m, hm⟩ := hQ (true, i, j)
  change (m : ℚ) = (d : ℚ) * q.val i j at hm
  have hmR : (m : ℝ) = (d : ℝ) * (q.val i j : ℝ) := by exact_mod_cast hm
  have hb' : |(m : ℝ)| ≤ (N : ℝ) := by
    rw [hmR]
    simpa only [N, Nat.cast_mul] using hb i j
  have hb'' : |m| ≤ (N : ℤ) := by exact_mod_cast hb'
  exact ⟨m, abs_le.mp hb'', hm⟩

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_333655.main := by
  classical
  intro n G _ C hC
  obtain ⟨B, hB⟩ := common_split_basis G
  let q : AdelicPoints G → AdelicPoints G ⧸ splitCenterPositive G := QuotientGroup.mk
  let J := ℕ × {d : ℕ // 0 < d}
  let U (j : J) : Set (AdelicPoints G) := boundBox B j.1 j.2.val
  have hcover : q '' C ⊆ ⋃ j, q '' U j := by
    rintro _ ⟨a, _, rfl⟩
    obtain ⟨r, d, hd, ha⟩ := exists_boundBox B a
    exact mem_iUnion.mpr ⟨(r, ⟨d, hd⟩), a, ha, rfl⟩
  obtain ⟨t, ht⟩ := hC.elim_finite_subcover (fun j => q '' U j)
    (fun j => open_split_image (boundBox_open B j.1 j.2.val)) hcover
  let L (j : J) : Set (G.points ℚ) :=
    {g | ∃ a ∈ U j, ∃ s ∈ splitCenterPositive G, isDiagonal g (a * s)}
  have hL : (⋃ j ∈ (t : Set J), L j).Finite :=
    t.finite_toSet.biUnion fun j _ => finite_box_lifts B hB j.1 j.2.val j.2.property
  apply Set.Finite.image
  refine hL.subset ?_
  rintro g ⟨a, ha, hg⟩
  obtain ⟨j, hj, hqa⟩ := mem_iUnion₂.mp (ht ⟨a, ha, rfl⟩)
  obtain ⟨u, hu, hq⟩ := hqa
  have hs : u⁻¹ * a ∈ splitCenterPositive G := QuotientGroup.eq.mp hq
  exact mem_iUnion₂.mpr ⟨j, hj, u, hu, u⁻¹ * a, hs, by simpa using hg⟩
