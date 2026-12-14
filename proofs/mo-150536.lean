import OMAStatements.S_mo_150536
import Mathlib.LinearAlgebra.Finsupp.Supported
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.Data.Int.Interval

/- Crux: For every field k and integer m, there are k-linear equivalences
   H0P1 k m ≃ₗ[k] ({n : ℤ // 0 ≤ n ∧ n ≤ m} →₀ k) and
   H1P1 k m ≃ₗ[k] ({n : ℤ // m < n ∧ n < 0} →₀ k).
   The chart maps send the monomial of degree j to Laurent exponents j and m - j. -/

open OMA.S_mo_150536

namespace OMA
section
variable (k : Type) [Field k]

private noncomputable abbrev laurentCoeffs : LaurentPolynomial k ≃ₗ[k] (ℤ →₀ k) :=
  AddMonoidAlgebra.coeffLinearEquiv k

private noncomputable abbrev polyCoeffs : Polynomial k ≃ₗ[k] (ℕ →₀ k) :=
  (Polynomial.toFinsuppIsoLinear k).trans (AddMonoidAlgebra.coeffLinearEquiv k)

private noncomputable abbrev leftChart : Polynomial k →ₗ[k] (ℤ →₀ k) :=
  (laurentCoeffs k).toLinearMap.comp Polynomial.toLaurentAlg.toLinearMap

private noncomputable abbrev rightChart (m : ℤ) : Polynomial k →ₗ[k] (ℤ →₀ k) :=
  (laurentCoeffs k).toLinearMap.comp (twistChartMap k m)

private theorem chart_reindex (L : Polynomial k →ₗ[k] (ℤ →₀ k)) (f : ℕ → ℤ)
    (h : ∀ n a, L (Polynomial.monomial n a) = Finsupp.single (f n) a) :
    L = (Finsupp.lmapDomain k k f).comp (polyCoeffs k).toLinearMap := by
  apply LinearMap.ext
  intro p
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, hp, hq]
  | monomial n a =>
    change L (Polynomial.monomial n a) = Finsupp.mapDomain f (Finsupp.single n a)
    rw [h, Finsupp.mapDomain_single]

private theorem left_reindex :
    leftChart k = (Finsupp.lmapDomain k k fun n : ℕ => (n : ℤ)).comp
      (polyCoeffs k).toLinearMap := by
  apply chart_reindex
  intro n a
  change (Polynomial.toLaurentAlg (Polynomial.monomial n a)).coeff = _
  rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow,
    Polynomial.toLaurentAlg_apply, Polynomial.toLaurent_C,
    Polynomial.toLaurentAlg_apply, Polynomial.toLaurent_X, LaurentPolynomial.T_pow,
    mul_one, ← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.coeff_single]

private theorem right_reindex (m : ℤ) :
    rightChart k m = (Finsupp.lmapDomain k k fun n : ℕ => m - (n : ℤ)).comp
      (polyCoeffs k).toLinearMap := by
  apply chart_reindex
  intro n a
  change (LaurentPolynomial.T m * invChartMap k (Polynomial.monomial n a)).coeff = _
  rw [invChartMap, Polynomial.aeval_monomial, LaurentPolynomial.T_pow, mul_neg_one]
  change (LaurentPolynomial.T m *
    (LaurentPolynomial.C a * LaurentPolynomial.T (-(n : ℤ)))).coeff = _
  rw [← LaurentPolynomial.single_eq_C_mul_T, LaurentPolynomial.T,
    AddMonoidAlgebra.single_mul_single, one_mul, AddMonoidAlgebra.coeff_single, sub_eq_add_neg]

private theorem reindex_range (f : ℕ → ℤ) (hf : Function.Injective f) :
    ((Finsupp.lmapDomain k k f).comp (polyCoeffs k).toLinearMap).range =
      Finsupp.supported k k (Set.range f) := by
  ext x
  rw [LinearMap.mem_range, Finsupp.mem_supported']
  constructor
  · rintro ⟨p, rfl⟩ i hi
    exact Finsupp.mapDomain_notin_range (polyCoeffs k p) i hi
  · intro hx
    refine ⟨(polyCoeffs k).symm (Finsupp.comapDomain f x hf.injOn), ?_⟩
    change Finsupp.mapDomain f (polyCoeffs k ((polyCoeffs k).symm _)) = x
    rw [LinearEquiv.apply_symm_apply]
    ext i
    by_cases hi : i ∈ Set.range f
    · obtain ⟨j, rfl⟩ := hi
      rw [Finsupp.mapDomain_apply hf, Finsupp.comapDomain_apply]
    · rw [Finsupp.mapDomain_notin_range _ _ hi, hx i hi]

private theorem left_injective : Function.Injective (leftChart k) := by
  rw [left_reindex]
  exact (Finsupp.mapDomain_injective (f := fun n : ℕ => (n : ℤ))
    Nat.cast_injective).comp (polyCoeffs k).injective

private theorem right_injective (m : ℤ) : Function.Injective (rightChart k m) := by
  rw [right_reindex]
  exact (Finsupp.mapDomain_injective (f := fun n : ℕ => m - (n : ℤ))
    (fun a b h => by
      change m - (a : ℤ) = m - (b : ℤ) at h
      omega)).comp (polyCoeffs k).injective

private theorem left_range :
    (leftChart k).range = Finsupp.supported k k (Set.Ici (0 : ℤ)) := by
  rw [left_reindex, reindex_range k _ Nat.cast_injective]
  congr 1
  ext i
  change (∃ n : ℕ, (n : ℤ) = i) ↔ 0 ≤ i
  constructor
  · rintro ⟨n, rfl⟩
    exact Int.natCast_nonneg n
  · intro hi
    exact ⟨i.toNat, Int.toNat_of_nonneg hi⟩

private theorem right_range (m : ℤ) :
    (rightChart k m).range = Finsupp.supported k k (Set.Iic m) := by
  rw [right_reindex, reindex_range k _ (fun a b h => by omega)]
  congr 1
  ext i
  change (∃ n : ℕ, m - (n : ℤ) = i) ↔ i ≤ m
  constructor
  · rintro ⟨n, rfl⟩
    omega
  · intro hi
    exact ⟨(m - i).toNat, by omega⟩

private theorem mem_h0 (m : ℤ) (p : Polynomial k × Polynomial k) :
    p ∈ H0P1 k m ↔ leftChart k p.1 = rightChart k m p.2 := by
  change Polynomial.toLaurentAlg p.1 - twistChartMap k m p.2 = 0 ↔
    laurentCoeffs k (Polynomial.toLaurentAlg p.1) =
      laurentCoeffs k (twistChartMap k m p.2)
  rw [sub_eq_zero, (laurentCoeffs k).injective.eq_iff]

private noncomputable def h0Coeffs (m : ℤ) :
    H0P1 k m ≃ₗ[k] ((Set.Icc (0 : ℤ) m) →₀ k) := by
  let S := Finsupp.supported k k (Set.Icc (0 : ℤ) m)
  have hS : S = (leftChart k).range ⊓ (rightChart k m).range := by
    rw [left_range, right_range, ← Finsupp.supported_inter]
    rfl
  let L : H0P1 k m →ₗ[k] S :=
    (((leftChart k).comp (LinearMap.fst k (Polynomial k) (Polynomial k))).comp
      (H0P1 k m).subtype).codRestrict S fun p => by
        have hp := (mem_h0 k m p.1).mp p.2
        rw [hS]
        exact ⟨⟨p.1.1, rfl⟩, ⟨p.1.2, hp.symm⟩⟩
  refine (LinearEquiv.ofBijective L ⟨?_, ?_⟩).trans
    (Finsupp.supportedEquivFinsupp _)
  · intro p q hpq
    have hleft : leftChart k p.1.1 = leftChart k q.1.1 := congrArg Subtype.val hpq
    have hp := (mem_h0 k m p.1).mp p.2
    have hq := (mem_h0 k m q.1).mp q.2
    apply Subtype.ext
    exact Prod.ext (left_injective k hleft)
      (right_injective k m (hp.symm.trans (hleft.trans hq)))
  · intro p
    have hp : (p : ℤ →₀ k) ∈ S := p.2
    have hp' : p.1 ∈ (leftChart k).range ⊓ (rightChart k m).range := hS ▸ hp
    obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := hp'
    refine ⟨⟨(a, b), (mem_h0 k m (a, b)).mpr (ha.trans hb.symm)⟩, ?_⟩
    exact Subtype.ext ha

private noncomputable def h1Coeffs (m : ℤ) :
    H1P1 k m ≃ₗ[k] ((Set.Ioo m (0 : ℤ)) →₀ k) := by
  let v : Set.Ioo m (0 : ℤ) → ℤ := Subtype.val
  have hv : Function.Injective v := Subtype.val_injective
  let restriction : (ℤ →₀ k) →ₗ[k] ((Set.Ioo m (0 : ℤ)) →₀ k) :=
    Finsupp.lcomapDomain v hv
  let L := restriction.comp (laurentCoeffs k).toLinearMap
  have hsurj : Function.Surjective L := by
    intro x
    refine ⟨(laurentCoeffs k).symm (Finsupp.mapDomain v x), ?_⟩
    change restriction (laurentCoeffs k ((laurentCoeffs k).symm _)) = x
    rw [LinearEquiv.apply_symm_apply]
    exact Finsupp.comapDomain_mapDomain v hv x
  apply (Submodule.quotEquivOfEq _ L.ker ?_).trans (L.quotKerEquivOfSurjective hsurj)
  have hcover : (Set.Ici (0 : ℤ) ∪ Set.Iic m) = (Set.Ioo m (0 : ℤ))ᶜ := by
    ext i
    change (0 ≤ i ∨ i ≤ m) ↔ ¬ (m < i ∧ i < 0)
    omega
  have hrange (x : LaurentPolynomial k) :
      x ∈ (cechDiff k m).range ↔
        laurentCoeffs k x ∈ (leftChart k).range ⊔ (rightChart k m).range := by
    rw [LinearMap.mem_range, Submodule.mem_sup]
    constructor
    · rintro ⟨⟨p, q⟩, rfl⟩
      refine ⟨leftChart k p, ⟨p, rfl⟩, rightChart k m (-q), ⟨-q, rfl⟩, ?_⟩
      change leftChart k p + rightChart k m (-q) =
        laurentCoeffs k (Polynomial.toLaurentAlg p - twistChartMap k m q)
      rw [map_neg, sub_eq_add_neg, map_add, map_neg]
      rfl
    · rintro ⟨_, ⟨p, rfl⟩, _, ⟨q, rfl⟩, h⟩
      refine ⟨(p, -q), (laurentCoeffs k).injective ?_⟩
      change laurentCoeffs k (Polynomial.toLaurentAlg p - twistChartMap k m (-q)) = _
      rw [map_neg, sub_neg_eq_add, map_add]
      exact h
  ext x
  rw [hrange, left_range, right_range, ← Finsupp.supported_union, hcover,
    Finsupp.mem_supported', LinearMap.mem_ker]
  constructor
  · intro h
    ext i
    change laurentCoeffs k x i.1 = 0
    exact h i.1 (by simpa using i.2)
  · intro h i hi
    have hmem : i ∈ Set.Ioo m (0 : ℤ) := by simpa using hi
    have hz := DFunLike.congr_fun h (⟨i, hmem⟩ : Set.Ioo m (0 : ℤ))
    exact hz


private theorem h0_rank (m : ℤ) :
    Module.finrank k (H0P1 k m) = (m + 1).toNat := by
  rw [(h0Coeffs k m).finrank_eq, Module.finrank_finsupp, Module.finrank_self, mul_one,
    Fintype.card_Icc, Int.card_Icc, sub_zero]

private theorem h1_rank (m : ℤ) :
    Module.finrank k (H1P1 k m) = (-m - 1).toNat := by
  rw [(h1Coeffs k m).finrank_eq, Module.finrank_finsupp, Module.finrank_self, mul_one,
    Fintype.card_Ioo, Int.card_Ioo, zero_sub]

private theorem h0_finite (m : ℤ) : Module.Finite k (H0P1 k m) :=
  Module.Finite.equiv (h0Coeffs k m).symm

private theorem h0_subsingleton (m : ℤ) (hm : m < 0) : Subsingleton (H0P1 k m) := by
  letI := h0_finite k m
  apply (Module.finrank_eq_zero_iff_of_free k _).mp
  rw [h0_rank]
  omega

private theorem h1_subsingleton (m : ℤ) (hm : -1 ≤ m) : Subsingleton (H1P1 k m) := by
  letI := Module.Finite.equiv (h1Coeffs k m).symm
  apply (Module.finrank_eq_zero_iff_of_free k _).mp
  rw [h1_rank]
  omega

private theorem mem_h0_charts (m : ℤ) (p : Polynomial k × Polynomial k) :
    p ∈ H0P1 k m ↔ Polynomial.toLaurentAlg p.1 = twistChartMap k m p.2 :=
  sub_eq_zero

private theorem twist_zero (p : Polynomial k) : twistChartMap k 0 p = invChartMap k p := by
  change LaurentPolynomial.T 0 * invChartMap k p = _
  rw [LaurentPolynomial.T_zero, one_mul]

private noncomputable def ribbonEquiv (m : ℤ) :
    RibbonGlobalSections k m ≃ₗ[k] (H0P1 k 0 × H0P1 k m) where
  toFun p :=
    ⟨⟨(p.1.1.fst, p.1.2.fst), (mem_h0_charts k 0 _).mpr (by
      rw [twist_zero]
      exact p.2.1)⟩,
    ⟨(p.1.1.snd, p.1.2.snd), (mem_h0_charts k m _).mpr p.2.2⟩⟩
  invFun p :=
    ⟨(⟨p.1.1.1, p.2.1.1⟩, ⟨p.1.1.2, p.2.1.2⟩),
      (by
        refine ⟨?_, (mem_h0_charts k m _).mp p.2.2⟩
        have h := (mem_h0_charts k 0 _).mp p.1.2
        rw [twist_zero] at h
        exact h)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem ribbon_rank (m : ℤ) :
    Module.finrank k (RibbonGlobalSections k m) = 1 + (m + 1).toNat := by
  letI := h0_finite k 0
  letI := h0_finite k m
  rw [(ribbonEquiv k m).finrank_eq, Module.finrank_prod, h0_rank, h0_rank]
  rfl

private theorem ribbon_reduced (m : ℤ) :
    IsReduced (RibbonGlobalSections k m) ↔ m < 0 := by
  rw [isReduced_iff]
  constructor
  · intro reduced
    by_contra! hm
    letI := h0_finite k m
    have hpos : 0 < Module.finrank k (H0P1 k m) := by
      rw [h0_rank]
      omega
    haveI := Module.finrank_pos_iff.mp hpos
    obtain ⟨x, hx⟩ := exists_ne (0 : H0P1 k m)
    let p := (ribbonEquiv k m).symm (0, x)
    have hnil : IsNilpotent p := by
      refine ⟨2, Subtype.ext ?_⟩
      change p.1 ^ 2 = 0
      rw [pow_two]
      change (TrivSqZeroExt.inr x.1.1 * TrivSqZeroExt.inr x.1.1,
        TrivSqZeroExt.inr x.1.2 * TrivSqZeroExt.inr x.1.2) = (0, 0)
      rw [TrivSqZeroExt.inr_mul_inr, TrivSqZeroExt.inr_mul_inr]
    have h := congrArg (ribbonEquiv k m) (reduced p hnil)
    rw [LinearEquiv.map_zero] at h
    exact hx (congrArg Prod.snd (by simpa only [p, LinearEquiv.apply_symm_apply] using h))
  · intro hm p hp
    obtain ⟨n, hn⟩ := hp
    let fstHom := TrivSqZeroExt.fstHom k (Polynomial k) (Polynomial k)
    have hf₁ : IsNilpotent p.1.1.fst := by
      refine ⟨n, ?_⟩
      have h := congrArg (fun x : RibbonGlobalSections k m => fstHom x.1.1) hn
      change fstHom (p.1.1 ^ n) = fstHom 0 at h
      change fstHom p.1.1 ^ n = 0
      simpa only [map_pow, map_zero] using h
    have hf₂ : IsNilpotent p.1.2.fst := by
      refine ⟨n, ?_⟩
      have h := congrArg (fun x : RibbonGlobalSections k m => fstHom x.1.2) hn
      change fstHom (p.1.2 ^ n) = fstHom 0 at h
      change fstHom p.1.2 ^ n = 0
      simpa only [map_pow, map_zero] using h
    letI := h0_subsingleton k m hm
    have hs : (ribbonEquiv k m p).2 = 0 := Subsingleton.elim _ _
    have hs' : (p.1.1.snd, p.1.2.snd) = (0, 0) := congrArg Subtype.val hs
    have hs₁ : p.1.1.snd = 0 := congrArg Prod.fst hs'
    have hs₂ : p.1.2.snd = 0 := congrArg Prod.snd hs'
    apply Subtype.ext
    change p.1 = (0, 0)
    apply Prod.ext
    · exact TrivSqZeroExt.ext hf₁.eq_zero hs₁
    · exact TrivSqZeroExt.ext hf₂.eq_zero hs₂

private theorem exact_dimensions (d r : ℕ) (hd : 1 ≤ d)
    (V_C V_red : Type) [AddCommGroup V_C] [Module k V_C] [Module.Finite k V_C]
    [AddCommGroup V_red] [Module k V_red] [Module.Finite k V_red]
    (ι : H0P1 k ((d : ℤ) - 2 - (r : ℤ)) →ₗ[k] V_C)
    (ρ : V_C →ₗ[k] V_red)
    (δ : V_red →ₗ[k] H1P1 k ((d : ℤ) - 2 - (r : ℤ)))
    (hi : Function.Injective ι) (hκι : ρ.ker = ι.range) (hκρ : δ.ker = ρ.range) :
    (d - 1 ≤ r → Module.finrank k V_C ≤ Module.finrank k V_red) ∧
    (r ≤ d - 1 →
      Function.Surjective ρ ∧
        Module.finrank k V_C = Module.finrank k V_red + (d - 1 - r)) ∧
    (Module.finrank k V_red = 1 → r ≤ d - 1 →
      (Module.finrank k V_C ≤ 1 ↔ r = d - 1)) := by
  have hker : Module.finrank k ρ.ker = d - 1 - r := by
    rw [hκι, LinearMap.finrank_range_of_inj hi, h0_rank]
    omega
  have hr := ρ.finrank_range_add_finrank_ker
  rw [hker] at hr
  have hlarge : d - 1 ≤ r → Module.finrank k V_C ≤ Module.finrank k V_red := by
    intro h
    have hle := ρ.range.finrank_le
    omega
  have hsmall : r ≤ d - 1 →
      Function.Surjective ρ ∧
        Module.finrank k V_C = Module.finrank k V_red + (d - 1 - r) := by
    intro h
    letI := h1_subsingleton k ((d : ℤ) - 2 - (r : ℤ)) (by omega)
    have hδ : δ.ker = ⊤ := by
      rw [LinearMap.ker_eq_top]
      exact LinearMap.ext fun _ => Subsingleton.elim _ _
    have hρ : ρ.range = ⊤ := hκρ.symm.trans hδ
    refine ⟨LinearMap.range_eq_top.mp hρ, ?_⟩
    rw [hρ, Submodule.topEquiv.finrank_eq] at hr
    exact hr.symm
  refine ⟨hlarge, hsmall, fun hred hs => ?_⟩
  have h := (hsmall hs).2
  omega

private theorem surface_homogeneous (d : ℕ) (hd : 1 ≤ d) :
    MvPolynomial.IsHomogeneous (surfacePoly k d) d := by
  have hn : 1 + 1 * (d - 1) = d := by omega
  simpa only [surfacePoly, hn] using
    ((MvPolynomial.isHomogeneous_X k (2 : Fin 4)).mul
      ((MvPolynomial.isHomogeneous_X k (0 : Fin 4)).pow (d - 1))).sub
    ((MvPolynomial.isHomogeneous_X k (3 : Fin 4)).mul
      ((MvPolynomial.isHomogeneous_X k (1 : Fin 4)).pow (d - 1)))

private theorem surface_vanishes (d : ℕ) (a b : k) :
    MvPolynomial.eval ![a, b, 0, 0] (surfacePoly k d) = 0 := by
  simp only [surfacePoly, map_sub, map_mul, map_pow, MvPolynomial.eval_X]
  change (0 : k) * a ^ (d - 1) - 0 * b ^ (d - 1) = 0
  simp

private theorem surface_derivatives (d : ℕ) (a b : k) (hab : a ≠ 0 ∨ b ≠ 0) :
    MvPolynomial.eval ![a, b, 0, 0] (MvPolynomial.pderiv 2 (surfacePoly k d)) ≠ 0 ∨
    MvPolynomial.eval ![a, b, 0, 0] (MvPolynomial.pderiv 3 (surfacePoly k d)) ≠ 0 := by
  have hzero (i j : Fin 4) (h : j ≠ i) :
      MvPolynomial.pderiv i ((MvPolynomial.X j : MvPolynomial (Fin 4) k) ^ (d - 1)) = 0 := by
    rw [Derivation.leibniz_pow, MvPolynomial.pderiv_X_of_ne h, smul_zero, smul_zero]
  have h₂ : MvPolynomial.pderiv 2 (surfacePoly k d) =
      MvPolynomial.X 0 ^ (d - 1) := by
    simp only [surfacePoly, Derivation.map_sub, MvPolynomial.pderiv_mul,
      MvPolynomial.pderiv_X_self, hzero 2 0 (by decide), hzero 2 1 (by decide),
      MvPolynomial.pderiv_X_of_ne (i := (2 : Fin 4)) (j := 3) (by decide),
      one_mul, zero_mul, mul_zero, add_zero, sub_zero]
  have h₃ : MvPolynomial.pderiv 3 (surfacePoly k d) =
      -(MvPolynomial.X 1 ^ (d - 1)) := by
    simp only [surfacePoly, Derivation.map_sub, MvPolynomial.pderiv_mul,
      MvPolynomial.pderiv_X_self, hzero 3 0 (by decide), hzero 3 1 (by decide),
      MvPolynomial.pderiv_X_of_ne (i := (3 : Fin 4)) (j := 2) (by decide),
      one_mul, zero_mul, mul_zero, add_zero, zero_sub]
  rw [h₂, h₃]
  simp only [map_pow, map_neg, MvPolynomial.eval_X, neg_ne_zero]
  change a ^ (d - 1) ≠ 0 ∨ b ^ (d - 1) ≠ 0
  exact hab.imp (fun h => pow_ne_zero _ h) (fun h => pow_ne_zero _ h)

end
end OMA

open OMA

theorem OMA.solution : type_of% @OMA.S_mo_150536.main := by
  refine ⟨?_, ?_, exact_dimensions, ?_⟩
  · intro k _ m
    refine ⟨?_, ?_, h0_subsingleton k m, h1_subsingleton k m⟩
    · rw [h0_rank]
      split <;> omega
    · rw [h1_rank]
      split <;> omega
  · intro k _ m
    refine ⟨?_, ?_, ribbon_reduced k m⟩
    · rw [ribbon_rank]
      split <;> omega
    · rw [ribbon_rank]
      omega
  · intro k _ d hd
    refine ⟨surface_homogeneous k d hd, surface_vanishes k d,
      surface_derivatives k d, ?_, ?_, ?_⟩
    · rw [ribbon_rank] <;> decide
    · rw [ribbon_rank] <;> decide
    · intro hd₂
      rw [ribbon_rank, ribbon_reduced]
      omega
