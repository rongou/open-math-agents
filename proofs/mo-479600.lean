import OMAStatements.S_mo_479600

/-
Crux. Let D be the type of pairs of a natural number n and a function Fin n → ℂ.
Let R be the polynomial ring over ℂ on variables indexed by Set (Set D) × Bool.
For every R-module M in Type with a finite presentation over R, its torsion
submodule {x : M | ∃ r : R, r ≠ 0 ∧ r • x = 0} has a finite presentation over R.
-/


open CategoryTheory CategoryTheory.Limits
open OMA.S_mo_479600
open scoped ZeroObject nonZeroDivisors TensorProduct ModuleCat.Algebra

namespace MO479600

noncomputable section

abbrev Coordinates := Σ n : ℕ, Fin n → ℂ
abbrev Labels := Set (Set Coordinates)
abbrev Var := Labels × Bool
abbrev R := MvPolynomial Var ℂ
abbrev W := FreeMonoid Labels

def scale (i : Labels) : R →ₐ[ℂ] R :=
  MvPolynomial.aeval fun v => (if i = v.1 then (2 : ℂ) else 1) • MvPolynomial.X v

theorem scale_X (i : Labels) (v : Var) :
    scale i (MvPolynomial.X v) = (if i = v.1 then (2 : ℂ) else 1) • MvPolynomial.X v := by
  simp [scale]

def wordScale : W →* (R →ₐ[ℂ] R) :=
  FreeMonoid.lift scale

def scaleToRingHom : (R →ₐ[ℂ] R) →* (R →+* R) where
  toFun f := f.toRingHom
  map_one' := rfl
  map_mul' _ _ := rfl

instance : MulSemiringAction W R :=
  MulSemiringAction.compHom R (scaleToRingHom.comp wordScale)

theorem smul_def (w : W) (p : R) : w • p = wordScale w p := rfl

instance : SMulCommClass W ℂ R where
  smul_comm w c p := by rw [smul_def, smul_def, map_smul]

abbrev S := SkewMonoidAlgebra R W

def includeR : R →+* S := SkewMonoidAlgebra.singleOneRingHom

def letter (i : Labels) : S := SkewMonoidAlgebra.of R W (FreeMonoid.of i)

theorem letter_mul_includeR (i : Labels) (p : R) :
    letter i * includeR p = includeR (scale i p) * letter i := by
  simp [letter, includeR, SkewMonoidAlgebra.of_apply, SkewMonoidAlgebra.singleOneRingHom,
    SkewMonoidAlgebra.single_mul_single, smul_def, wordScale]

abbrev underlying : ModuleCat.{0} S ⥤ ModuleCat.{0} R :=
  ModuleCat.restrictScalars includeR

abbrev CUnderlying : ModuleCat.{0} S ⥤ ModuleCat.{0} ℂ :=
  ModuleCat.restrictScalars (algebraMap ℂ S)

abbrev Weight := Labels → ℂˣ

def letterOp (M : ModuleCat.{0} S) (i : Labels) : Module.End ℂ (CUnderlying.obj M) where
  toFun x := letter i • x
  map_add' := smul_add _
  map_smul' c x := by
    change letter i • (algebraMap ℂ S c • x) = algebraMap ℂ S c • (letter i • x)
    rw [← mul_smul, ← mul_smul, Algebra.commutes]

def weightSpace (M : ModuleCat.{0} S) (d : Weight) :
    Submodule ℂ (CUnderlying.obj M) :=
  ⨅ i : Labels, (letterOp M i).eigenspace (d i : ℂ)

theorem mem_weightSpace {M : ModuleCat.{0} S} {d : Weight}
    {x : CUnderlying.obj M} :
    x ∈ weightSpace M d ↔ ∀ i, letter i • x = (d i : ℂ) • x := by
  simp only [weightSpace, Submodule.mem_iInf, Module.End.mem_eigenspace_iff]
  rfl

theorem weight_indep (M : ModuleCat.{0} S) : iSupIndep (weightSpace M) := by
  classical
  rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero]
  intro s
  induction s using Finset.strongInductionOn
  rename_i s ih
  intro v hv hz i hi
  by_cases h : ∃ j ∈ s, j ≠ i
  · obtain ⟨j, hj, hji⟩ := h
    obtain ⟨k, hk⟩ := Function.ne_iff.mp hji
    have hk' : (i k : ℂ) - (j k : ℂ) ≠ 0 :=
      sub_ne_zero.mpr (fun he => hk (Units.val_injective he.symm))
    let L : Module.End ℂ (CUnderlying.obj M) := letterOp M k - (j k : ℂ) • LinearMap.id
    let w : Weight → CUnderlying.obj M := fun a => ((a k : ℂ) - (j k : ℂ)) • v a
    have hL (a : Weight) (ha : a ∈ s) : L (v a) = w a := by
      change letter k • v a - (j k : ℂ) • v a = _
      rw [(mem_weightSpace.mp (hv a ha)) k]
      exact (sub_smul _ _ _).symm
    have hw : ∑ a ∈ s, w a = 0 := by
      calc
        ∑ a ∈ s, w a = ∑ a ∈ s, L (v a) := Finset.sum_congr rfl fun a ha => (hL a ha).symm
        _ = L (∑ a ∈ s, v a) := (map_sum L _ _).symm
        _ = 0 := by rw [hz, map_zero]
    have hwj : w j = 0 := by exact (show ((j k : ℂ) - (j k : ℂ)) • v j = 0 by rw [sub_self, zero_smul])
    have hw' : ∑ a ∈ s.erase j, w a = 0 := by
      rw [← Finset.sum_erase_add _ _ hj, hwj, add_zero] at hw
      exact hw
    have hw0 := ih (s.erase j) (Finset.erase_ssubset hj) w
      (fun a ha => (weightSpace M a).smul_mem _ (hv a (Finset.mem_of_mem_erase ha)))
      hw' i (Finset.mem_erase.mpr ⟨hji.symm, hi⟩)
    exact (smul_eq_zero.mp hw0).resolve_left hk'
  · have he : s = {i} := by
      ext j
      simp only [Finset.mem_singleton]
      exact ⟨fun hj => not_ne_iff.mp (fun hji => h ⟨j, hj, hji⟩),
        fun hj => hj.symm ▸ hi⟩
    simpa [he] using hz

theorem maps_weight {M N : ModuleCat.{0} S} (f : M ⟶ N) {d : Weight}
    {x : CUnderlying.obj M} (hx : x ∈ weightSpace M d) :
    (CUnderlying.map f).hom x ∈ weightSpace N d := by
  rw [mem_weightSpace] at hx ⊢
  intro i
  change letter i • f.hom x = (d i : ℂ) • (CUnderlying.map f).hom x
  exact (f.hom.map_smul (letter i) (show M from x)).symm.trans
    ((congrArg (CUnderlying.map f).hom (hx i)).trans ((CUnderlying.map f).hom.map_smul _ _))

theorem decomposes {M : ModuleCat.{0} S} (h : (⨆ d, weightSpace M d) = ⊤)
    (x : CUnderlying.obj M) :
    ∃ (s : Finset Weight) (v : Weight → CUnderlying.obj M),
      (∀ d ∈ s, v d ∈ weightSpace M d) ∧ (∑ d ∈ s, v d) = x := by
  classical
  obtain ⟨v, hv, hvx⟩ := (Submodule.mem_iSup_iff_exists_finsupp (weightSpace M) x).mp
    (h.symm ▸ Submodule.mem_top)
  exact ⟨v.support, v, fun d _ => hv d, hvx⟩

def gradedFP : ObjectProperty (ModuleCat.{0} S) :=
  fun M => Module.FinitePresentation R (underlying.obj M) ∧
    (⨆ d : Weight, weightSpace M d) = ⊤

def twistOp (d : Weight) (i : Labels) : Module.End ℂ R :=
  (d i : ℂ) • (scale i).toLinearMap

def twistWord (d : Weight) : W →* Module.End ℂ R :=
  FreeMonoid.lift (twistOp d)

def regularMultiply : R →ₐ[ℂ] Module.End ℂ R :=
  Algebra.lmul ℂ R

theorem twistWord_comm (d : Weight) (w : W) (p : R) :
    regularMultiply (w • p) * twistWord d w = twistWord d w * regularMultiply p := by
  have hi (i : Labels) (q : R) :
      regularMultiply (FreeMonoid.of i • q) * twistWord d (FreeMonoid.of i) =
        twistWord d (FreeMonoid.of i) * regularMultiply q := by
    ext x
    simp [regularMultiply, twistWord, twistOp, smul_def, wordScale]
  induction w using FreeMonoid.inductionOn generalizing p with
  | one => simp [twistWord]
  | of i => exact hi i p
  | mul x y hx hy =>
    rw [mul_smul, map_mul, ← mul_assoc, hx, mul_assoc, hy, ← mul_assoc]

def shiftRepresentation (d : Weight) : S →ₐ[ℂ] Module.End ℂ R :=
  SkewMonoidAlgebra.liftNCAlgHom regularMultiply (twistWord d)
    (fun {x y} => twistWord_comm d y x)

def shifted (d : Weight) : ModuleCat.{0} S :=
  letI : Module S R := Module.compHom R (shiftRepresentation d).toRingHom
  ModuleCat.of S R

theorem shift_smul (d : Weight) (p : R) (x : R) :
    includeR p • (show shifted d from x) = p * x := by
  change (shiftRepresentation d (includeR p)) x = _
  simp [includeR, SkewMonoidAlgebra.singleOneRingHom, shiftRepresentation,
    SkewMonoidAlgebra.liftNCAlgHom, SkewMonoidAlgebra.liftNCRingHom, regularMultiply]

theorem shift_letter (d : Weight) (i : Labels) (x : shifted d) :
    letter i • x = (d i : ℂ) • scale i x := by
  change (shiftRepresentation d (letter i)) x = _
  simp [letter, SkewMonoidAlgebra.of_apply, shiftRepresentation,
    SkewMonoidAlgebra.liftNCAlgHom, SkewMonoidAlgebra.liftNCRingHom, twistWord, twistOp]
  rfl

end

end MO479600


namespace MO479600

open Function

private theorem baseChangeMatrixKer
    {P Q : Type*} {ι κ : Type} [CommRing P] [CommRing Q] [Algebra P Q]
    [Module.Flat P Q] [IsNoetherianRing P] [Fintype ι] [Fintype κ]
    (M : Matrix κ ι P) :
    (M.map (algebraMap P Q)).mulVecLin.ker.FG := by
  classical
  let f := M.mulVecLin
  let g := (M.map (algebraMap P Q)).mulVecLin
  let h (α : Type) : (α → P) →ₗ[P] (α → Q) := (Algebra.linearMap P Q).compLeft α
  have he : (h κ).comp f = (g.restrictScalars P).comp (h ι) := by
    apply LinearMap.ext
    intro x
    funext k
    change algebraMap P Q (∑ j, M k j * x j) =
      ∑ j, (algebraMap P Q) (M k j) * (algebraMap P Q) (x j)
    simp only [map_sum, map_mul]
  let a : f.ker →ₗ[P] g.ker := {
    toFun := fun x => ⟨h ι x, by
      change g (h ι x) = 0
      have hh := DFunLike.congr_fun he (x : ι → P)
      change h κ (f x) = g (h ι x) at hh
      rw [LinearMap.mem_ker.mp x.property, map_zero] at hh
      exact hh.symm⟩
    map_add' := fun x y => Subtype.ext (map_add (h ι) (x : ι → P) (y : ι → P))
    map_smul' := fun r x => Subtype.ext ((h ι).map_smul r (x : ι → P)) }
  have hb : IsBaseChange Q a :=
    IsBaseChange.of_left_exact Q a (h ι) (h κ) rfl he
      (IsBaseChange.linearMap P Q |>.finitePow ι)
      (IsBaseChange.linearMap P Q |>.finitePow κ)
      (LinearMap.exact_subtype_ker_map f) f.ker.injective_subtype
      (LinearMap.exact_subtype_ker_map g) g.ker.injective_subtype
  letI := Module.finitePresentation_of_finite P f.ker
  letI := FinitePresentation.of_isBaseChange a hb
  exact Module.Finite.iff_fg.mp inferInstance

theorem polynomialFreeKer
    {k σ : Type*} {ι κ : Type} [Field k] [Fintype ι] [Fintype κ]
    (f : (ι → MvPolynomial σ k) →ₗ[MvPolynomial σ k] (κ → MvPolynomial σ k)) :
    f.ker.FG := by
  classical
  let M := LinearMap.toMatrix' f
  let s : Finset σ := (Finset.univ : Finset (κ × ι)).biUnion fun ij => (M ij.1 ij.2).vars
  let P := MvPolynomial (↑s : Set σ) k
  let Q := MvPolynomial ((↑s : Set σ)ᶜ : Set σ) P
  let es := (Equiv.Set.sumCompl (↑s : Set σ)).symm.trans (Equiv.sumComm _ _)
  let e : MvPolynomial σ k ≃ₐ[k] Q :=
    (MvPolynomial.renameEquiv k es).trans (MvPolynomial.sumAlgEquiv k _ _)
  have hs : ∀ i j, ∃ p : P, e (M i j) = algebraMap P Q p := by
    intro i j
    obtain ⟨p, hp⟩ := MvPolynomial.exists_rename_eq_of_vars_subset_range (M i j)
      (fun u : (↑s : Set σ) => (u : σ)) Subtype.val_injective (by
        intro v hv
        exact ⟨⟨v, Finset.mem_biUnion.mpr ⟨(i,j), Finset.mem_univ _, hv⟩⟩, rfl⟩)
    refine ⟨p, ?_⟩
    rw [← hp]
    have hcomp : es ∘ (fun u : (↑s : Set σ) => (u : σ)) = Sum.inr := by
      funext u
      change ((Equiv.Set.sumCompl (↑s : Set σ)).symm (u : σ)).swap = Sum.inr u
      rw [Equiv.Set.sumCompl_symm_apply_of_mem u.property]
      rfl
    change MvPolynomial.sumAlgEquiv k _ _
      (MvPolynomial.rename es (MvPolynomial.rename _ p)) = _
    rw [MvPolynomial.rename_rename, hcomp]
    exact DFunLike.congr_fun (MvPolynomial.sumAlgEquiv_comp_rename_inr (R := k)
      (S₁ := ((↑s : Set σ)ᶜ : Set σ)) (S₂ := (↑s : Set σ))) p
  choose N hN using hs
  let g := (Matrix.of N |>.map (algebraMap P Q)).mulVecLin
  have hg : g.ker.FG := baseChangeMatrixKer (Matrix.of N)
  let er := e.symm.toRingEquiv.toRingHom
  letI : RingHomSurjective er := ⟨e.symm.surjective⟩
  let b : (ι → Q) →ₛₗ[er] (ι → MvPolynomial σ k) := {
    toFun x i := e.symm (x i)
    map_add' := fun x y => funext fun i => e.symm.map_add _ _
    map_smul' := fun r x => funext fun i => e.symm.map_mul _ _ }
  have hcomm (x : ι → Q) (i : κ) : f (b x) i = e.symm (g x i) := by
    have hh := congrFun (LinearMap.toMatrix'_mulVec f (b x)) i
    rw [← hh]
    simp only [Matrix.mulVec, dotProduct, g, Matrix.mulVecLin_apply, Matrix.map_apply,
      Matrix.of_apply, map_sum, map_mul, ← hN, AlgEquiv.symm_apply_apply]
    rfl
  have hker : g.ker.map b = f.ker := by
    ext x
    simp only [Submodule.mem_map, LinearMap.mem_ker]
    constructor
    · rintro ⟨y, hy, rfl⟩
      funext i
      simp [hcomm, hy]
    · intro hx
      refine ⟨fun i => e (x i), ?_, ?_⟩
      · funext i
        apply e.symm.injective
        rw [← hcomm]
        have hbx : b (fun j => e (x j)) = x := by ext j; simp [b]
        rw [hbx, hx]
        simp
      · ext i
        simp [b]
  rw [← hker]
  exact hg.map b

theorem polynomialKerFG
    {k σ M N : Type*} [Field k]
    [AddCommGroup M] [Module (MvPolynomial σ k) M]
    [AddCommGroup N] [Module (MvPolynomial σ k) N]
    [Module.Finite (MvPolynomial σ k) M] [Module.FinitePresentation (MvPolynomial σ k) N]
    (f : M →ₗ[MvPolynomial σ k] N) : f.ker.FG := by
  classical
  let P := MvPolynomial σ k
  obtain ⟨n, p, hp⟩ := Module.Finite.exists_fin' (R := P) (M := M)
  obtain ⟨m, q, hq⟩ := Module.Finite.exists_fin' (R := P) (M := N)
  letI : Module.Finite P q.ker :=
    Module.Finite.iff_fg.mpr (Module.FinitePresentation.fg_ker q hq)
  obtain ⟨l, t, ht⟩ := Module.Finite.exists_fin' (R := P) (M := q.ker)
  obtain ⟨a, ha⟩ := Module.projective_lifting_property q (f.comp p) hq
  let e := LinearEquiv.sumArrowLequivProdArrow (Fin n) (Fin l) P P
  let D := (a.comp (LinearMap.fst P (Fin n → P) (Fin l → P)) -
    (q.ker.subtype.comp t).comp (LinearMap.snd P (Fin n → P) (Fin l → P))).comp e.toLinearMap
  let T := (p.comp (LinearMap.fst P (Fin n → P) (Fin l → P))).comp e.toLinearMap
  have hd (z) : D z = a (e z).1 - (t (e z).2).val := rfl
  have ht' (z) : T z = p (e z).1 := rfl
  have hac (z) : q (a z) = f (p z) := DFunLike.congr_fun ha z
  have he : D.ker.map T = f.ker := by
    ext x
    simp only [Submodule.mem_map, LinearMap.mem_ker]
    constructor
    · rintro ⟨z, hz, rfl⟩
      rw [hd, sub_eq_zero] at hz
      rw [ht', ← hac, hz]
      exact LinearMap.mem_ker.mp (t (e z).2).property
    · intro hx
      obtain ⟨y, rfl⟩ := hp x
      have hy : a y ∈ q.ker := LinearMap.mem_ker.mpr ((hac y).trans hx)
      obtain ⟨w, hw⟩ := ht ⟨a y, hy⟩
      refine ⟨e.symm (y, w), ?_, ?_⟩
      · rw [hd, e.apply_symm_apply, hw, sub_self]
      · rw [ht', e.apply_symm_apply]
  rw [← he]
  exact (polynomialFreeKer D).map T

theorem polynomialKerFP
    {k σ M N : Type*} [Field k]
    [AddCommGroup M] [Module (MvPolynomial σ k) M]
    [AddCommGroup N] [Module (MvPolynomial σ k) N]
    [Module.FinitePresentation (MvPolynomial σ k) M]
    [Module.FinitePresentation (MvPolynomial σ k) N]
    (f : M →ₗ[MvPolynomial σ k] N) : Module.FinitePresentation (MvPolynomial σ k) f.ker := by
  letI : Module.Finite (MvPolynomial σ k) f.ker :=
    Module.Finite.iff_fg.mpr (polynomialKerFG f)
  obtain ⟨n, p, hp⟩ := Module.Finite.exists_fin' (R := MvPolynomial σ k) (M := f.ker)
  refine Module.finitePresentation_of_free_of_surjective p hp ?_
  have he : (f.ker.subtype.comp p).ker = p.ker := by
    ext x
    simp [LinearMap.mem_ker]
  rw [← he]
  exact polynomialKerFG _

end MO479600


namespace MO479600
-- INSERT

open scoped ModuleCat.Algebra

noncomputable section

instance gradedIsoClosed : gradedFP.IsClosedUnderIsomorphisms where
  of_iso {X Y} e hX := by
    letI := hX.1
    refine ⟨Module.FinitePresentation.of_equiv (underlying.mapIso e).toLinearEquiv, ?_⟩
    apply top_unique
    intro y _
    have hs : Function.Surjective (CUnderlying.map e.hom).hom :=
      (ModuleCat.epi_iff_surjective _).mp inferInstance
    obtain ⟨x, rfl⟩ := hs y
    obtain ⟨s, v, hv, hvx⟩ := decomposes hX.2 x
    change (CUnderlying.map e.hom).hom x ∈ (⨆ d, weightSpace Y d)
    rw [← hvx, map_sum]
    apply Submodule.sum_mem
    intro d hd
    exact (le_iSup (weightSpace Y) d) (maps_weight _ (hv d hd))

abbrev Ambient := gradedFP.FullSubcategory

structure SmallCode where
  n : ℕ
  rel : Submodule R (Fin n → R)
  action : Module S ((Fin n → R) ⧸ rel)

def codedModule (a : SmallCode) : ModuleCat.{0} S :=
  letI := a.action
  ModuleCat.of S ((Fin a.n → R) ⧸ a.rel)

abbrev GoodCode := {a : SmallCode // gradedFP (codedModule a)}

theorem ambientSmall : EssentiallySmall.{0} Ambient := by
  classical
  rw [essentiallySmall_iff]
  refine ⟨?_, inferInstance⟩
  let F : GoodCode → Skeleton Ambient := fun a => Quotient.mk _ ⟨codedModule a.1, a.2⟩
  apply small_of_surjective (f := F)
  intro Q
  obtain ⟨M, rfl⟩ := Quotient.exists_rep Q
  letI := M.property.1
  obtain ⟨n, rel, ⟨e⟩⟩ := Module.Finite.exists_fin_quot_equiv R (underlying.obj M.obj)
  let ea : ((Fin n → R) ⧸ rel) ≃+ M.obj := e.toAddEquiv
  let c : SmallCode := ⟨n, rel, ea.module S⟩
  let iso : codedModule c ≅ M.obj :=
    (ea.linearEquiv S).toModuleIso
  let a : GoodCode := ⟨c, gradedFP.prop_of_iso iso.symm M.property⟩
  exact ⟨a, Quotient.sound ⟨gradedFP.ι.preimageIso iso⟩⟩

end

end MO479600


namespace MO479600

open scoped ModuleCat.Algebra

noncomputable section

def degree (a : Var →₀ ℕ) (i : Labels) : ℕ := a (i, false) + a (i, true)

def two : ℂˣ := Units.mk0 2 (by norm_num)

def monWeight (a : Var →₀ ℕ) : Weight := fun i => two ^ degree a i

theorem scale_monomial (i : Labels) (a : Var →₀ ℕ) (c : ℂ) :
    scale i (MvPolynomial.monomial a c) = (monWeight a i : ℂ) • MvPolynomial.monomial a c := by
  classical
  have h :
      (∏ v ∈ a.support, (if i = v.1 then (2 : ℂ) else 1) ^ a v) = 2 ^ degree a i := by
    let t : Finset Var := {(i, false), (i, true)}
    let f : Var → ℂ := fun v => (if i = v.1 then (2 : ℂ) else 1) ^ a v
    calc
      ∏ v ∈ a.support, f v = ∏ v ∈ a.support ∪ t, f v := by
        apply Finset.prod_subset Finset.subset_union_left
        intro v _ hv
        simp [f, Finsupp.notMem_support_iff.mp hv]
      _ = ∏ v ∈ t, f v := by
        symm
        apply Finset.prod_subset Finset.subset_union_right
        rintro ⟨j, b⟩ _ hv
        have hji : i ≠ j := by
          intro hij
          subst j
          cases b <;> simp [t] at hv
        simp [f, hji]
      _ = _ := by simp [t, f, degree, pow_add]
  nth_rw 1 [scale, MvPolynomial.aeval_monomial]
  rw [MvPolynomial.monomial_eq]
  simp only [Finsupp.prod, Algebra.smul_def, mul_pow, Finset.prod_mul_distrib,
    ← map_pow, ← mul_assoc, monWeight, Units.val_pow_eq_pow_val, two, Units.val_mk0]
  rw [← map_prod, h]
  simp only [MvPolynomial.algebraMap_eq]
  rw [mul_comm (MvPolynomial.C c) (MvPolynomial.C (2 ^ degree a i))]

theorem degree_eq_of_monWeight_eq {a b : Var →₀ ℕ}
    (h : monWeight a = monWeight b) (i : Labels) : degree a i = degree b i := by
  have he := congrArg (fun d : Weight => (d i : ℂ)) h
  change ((two ^ degree a i : ℂˣ) : ℂ) = ((two ^ degree b i : ℂˣ) : ℂ) at he
  have hn : (2 : ℕ) ^ degree a i = 2 ^ degree b i := by
    simp only [Units.val_pow_eq_pow_val, two, Units.val_mk0] at he
    exact_mod_cast he
  exact pow_right_injective₀ (by decide : 0 < (2 : ℕ)) (by decide) hn

theorem finiteMonomials (d : Weight) : {a : Var →₀ ℕ | monWeight a = d}.Finite := by
  classical
  by_cases h : ∃ b, monWeight b = d
  · obtain ⟨b, hb⟩ := h
    let flip : Var ≃ Var :=
      Equiv.prodCongr (Equiv.refl Labels) (Equiv.boolNot)
    refine (Set.finite_Icc (0 : Var →₀ ℕ) (b + b.embDomain flip.toEmbedding)).subset ?_
    intro a ha
    have he : monWeight a = monWeight b := ha.trans hb.symm
    refine ⟨bot_le, ?_⟩
    rintro ⟨i, q⟩
    have hd := degree_eq_of_monWeight_eq he i
    have hs (q : Bool) : b.embDomain flip.toEmbedding (i, !q) = b (i, q) :=
      by simpa [flip] using Finsupp.embDomain_apply_self flip.toEmbedding b (i, q)
    cases q
    · have hu := hs true
      simp [degree] at hd
      change b.embDomain flip.toEmbedding (i, false) = _ at hu
      change a (i, false) ≤ b (i, false) + b.embDomain flip.toEmbedding (i, false)
      rw [hu]
      omega
    · have hu := hs false
      simp [degree] at hd
      change b.embDomain flip.toEmbedding (i, true) = _ at hu
      change a (i, true) ≤ b (i, true) + b.embDomain flip.toEmbedding (i, true)
      rw [hu]
      omega
  · have he : {a : Var →₀ ℕ | monWeight a = d} = ∅ := by
      ext a
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      exact fun ha => h ⟨a, ha⟩
    rw [he]
    exact Set.finite_empty

theorem shift_c_smul (d : Weight) (c : ℂ) (x : R) :
    c • (show CUnderlying.obj (shifted d) from x) = (show CUnderlying.obj (shifted d) from c • x) := by
  change (algebraMap ℂ S c) • (show shifted d from x) = _
  change (shiftRepresentation d (algebraMap ℂ S c)) x = _
  rw [AlgHom.commutes]
  have h := congrArg (fun f : Module.End ℂ R => f x)
    (Algebra.algebraMap_eq_smul_one (A := Module.End ℂ R) c)
  exact h

theorem monomial_mem_shifted (d : Weight) (a : Var →₀ ℕ) (c : ℂ) :
    (show CUnderlying.obj (shifted d) from MvPolynomial.monomial a c) ∈
      weightSpace (shifted d) (d * monWeight a) := by
  rw [mem_weightSpace]
  intro i
  apply Eq.trans (shift_letter d i _)
  change (d i : ℂ) • scale i (MvPolynomial.monomial a c) =
    (↑((d * monWeight a) i) : ℂ) •
      (show CUnderlying.obj (shifted d) from MvPolynomial.monomial a c)
  rw [shift_c_smul]
  change (d i : ℂ) • scale i (MvPolynomial.monomial a c) =
    ((d i : ℂ) * (monWeight a i : ℂ)) • MvPolynomial.monomial a c
  rw [scale_monomial, mul_smul]

end

end MO479600


namespace MO479600

open scoped ModuleCat.Algebra

noncomputable section

def weightSpans (M : ModuleCat.{0} S) : Prop :=
  (⨆ d, weightSpace M d) = ⊤

theorem span_of_surj {M N : ModuleCat.{0} S} (f : M ⟶ N)
    (hf : Function.Surjective (CUnderlying.map f).hom) (hM : weightSpans M) :
    weightSpans N := by
  apply top_unique
  intro y _
  obtain ⟨x, rfl⟩ := hf y
  obtain ⟨s, v, hv, hvx⟩ := decomposes hM x
  rw [← hvx, map_sum]
  apply Submodule.sum_mem
  intro d hd
  exact (le_iSup (weightSpace N) d) (maps_weight f (hv d hd))

theorem reflect_weight {P M : ModuleCat.{0} S} (f : P ⟶ M)
    (hf : Function.Injective f.hom) {d : Weight} {x : CUnderlying.obj P}
    (hx : (CUnderlying.map f).hom x ∈ weightSpace M d) :
    x ∈ weightSpace P d := by
  rw [mem_weightSpace] at hx ⊢
  intro i
  apply hf
  change (CUnderlying.map f).hom (letter i • x) = (CUnderlying.map f).hom ((d i : ℂ) • x)
  rw [LinearMap.map_smul]
  exact (f.hom.map_smul (letter i) (show P from x)).trans (hx i)

theorem span_of_exact {P M N : ModuleCat.{0} S} (f : P ⟶ M) (g : M ⟶ N)
    (hexact : Function.Exact (CUnderlying.map f).hom (CUnderlying.map g).hom)
    (hi : Function.Injective f.hom) (hM : weightSpans M) :
    weightSpans P := by
  classical
  apply top_unique
  intro x _
  obtain ⟨s, v, hv, hvx⟩ := decomposes hM ((CUnderlying.map f).hom x)
  have hz : ∑ d ∈ s, (CUnderlying.map g).hom (v d) = 0 := by
    rw [← map_sum, hvx]
    exact hexact.apply_apply_eq_zero x
  have hvz := (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero _).mp (weight_indep N) s
    (fun d => (CUnderlying.map g).hom (v d)) (fun d hd => maps_weight g (hv d hd)) hz
  have hmem : ∀ d ∈ s, v d ∈ Set.range (CUnderlying.map f).hom :=
    fun d hd => (hexact (v d)).mp (hvz d hd)
  let a (d : Weight) : CUnderlying.obj P := if hd : d ∈ s then (hmem d hd).choose else 0
  have ha (d) (hd : d ∈ s) : (CUnderlying.map f).hom (a d) = v d := by
    dsimp only [a]
    rw [dif_pos hd]
    exact (hmem d hd).choose_spec
  have hx : (∑ d ∈ s, a d) = x := by
    apply hi
    change (CUnderlying.map f).hom (∑ d ∈ s, a d) = (CUnderlying.map f).hom x
    rw [map_sum, ← hvx]
    exact Finset.sum_congr rfl ha
  rw [← hx]
  apply Submodule.sum_mem
  intro d hd
  exact (le_iSup (weightSpace P) d) (reflect_weight f hi (ha d hd ▸ hv d hd))

theorem span_of_product {ι : Type} [Fintype ι] (M : ι → ModuleCat.{0} S)
    (hM : ∀ i, weightSpans (M i)) :
    weightSpans (ModuleCat.of S (∀ i, M i)) := by
  classical
  apply top_unique
  intro x _
  let j (i : ι) : M i ⟶ ModuleCat.of S (∀ i, M i) :=
    ModuleCat.ofHom (LinearMap.single S (fun i => M i) i)
  have hx : x = ∑ i, (CUnderlying.map (j i)).hom (show CUnderlying.obj (M i) from x i) := by
    funext k
    change x k = (∑ i, Pi.single i (x i)) k
    rw [Finset.sum_apply]
    rw [Finset.sum_eq_single k]
    · rw [Pi.single_eq_same]
    · intro j _ hj
      rw [Pi.single_eq_of_ne hj.symm]
    · simp
  rw [hx]
  apply Submodule.sum_mem
  intro i _
  obtain ⟨s, v, hv, hvx⟩ := decomposes (hM i) (show CUnderlying.obj (M i) from x i)
  rw [← hvx, map_sum]
  apply Submodule.sum_mem
  intro d hd
  exact (le_iSup (weightSpace _) d) (maps_weight (j i) (hv d hd))

end

end MO479600


namespace MO479600

open scoped ModuleCat.Algebra

noncomputable section

theorem homogeneousGenerators (M : ModuleCat.{0} S) (hM : gradedFP M) :
    ∃ (ι : Type) (_ : Fintype ι) (d : ι → Weight) (v : ι → CUnderlying.obj M),
      (∀ i, v i ∈ weightSpace M (d i)) ∧
        Submodule.span R (Set.range (fun i => (show underlying.obj M from v i))) = ⊤ := by
  classical
  letI := hM.1
  obtain ⟨n, x, hx⟩ := Module.Finite.exists_fin (R := R) (M := underlying.obj M)
  choose s v hv hsum using fun i => decomposes hM.2 (show CUnderlying.obj M from x i)
  let ι := Σ i : Fin n, (s i : Type)
  refine ⟨ι, inferInstance, fun i => i.2, fun i => v i.1 i.2, fun i => hv _ _ i.2.property, ?_⟩
  apply top_unique
  rw [← hx]
  apply Submodule.span_le.mpr
  rintro _ ⟨i, rfl⟩
  have he : x i = ∑ j ∈ s i, (show underlying.obj M from v i j) := (hsum i).symm
  rw [he]
  apply Submodule.sum_mem
  intro j hj
  exact Submodule.subset_span ⟨⟨i, ⟨j, hj⟩⟩, rfl⟩

theorem monomial_smul_weight {M : ModuleCat.{0} S} {d : Weight}
    {v : CUnderlying.obj M} (hv : v ∈ weightSpace M d) (a : Var →₀ ℕ) :
    (show CUnderlying.obj M from includeR (MvPolynomial.monomial a 1) • (show M from v))
      ∈ weightSpace M (d * monWeight a) := by
  rw [mem_weightSpace] at hv ⊢
  intro i
  let p := MvPolynomial.monomial a (1 : ℂ)
  change letter i • (includeR p • (show M from v)) =
    (algebraMap ℂ S ((d i : ℂ) * (monWeight a i : ℂ))) • (includeR p • (show M from v))
  have he : letter i • (show M from v) = algebraMap ℂ S (d i : ℂ) • (show M from v) := hv i
  rw [← mul_smul, letter_mul_includeR, mul_smul, he]
  change includeR (scale i p) • _ = _
  rw [show scale i p = (monWeight a i : ℂ) • p from scale_monomial _ _ _]
  rw [Algebra.smul_def, map_mul, map_mul, ← mul_smul, ← mul_smul]
  change (algebraMap ℂ S (monWeight a i : ℂ) * includeR p * algebraMap ℂ S (d i : ℂ)) •
      (show M from v) = _
  rw [mul_assoc, ← Algebra.commutes (R := ℂ) (A := S) (d i : ℂ) (includeR p), ← mul_assoc]
  rw [← map_mul, mul_comm (monWeight a i : ℂ) (d i : ℂ), map_mul]

theorem weightFinite (M : ModuleCat.{0} S) (hM : gradedFP M) (w : Weight) :
    FiniteDimensional ℂ (weightSpace M w) := by
  classical
  obtain ⟨ι, hi, d, v, hv, hspan⟩ := homogeneousGenerators M hM
  letI := hi
  let m (i : ι) (a : Var →₀ ℕ) : CUnderlying.obj M :=
    includeR (MvPolynomial.monomial a 1) • (show M from v i)
  have hm (i) (a) : m i a ∈ weightSpace M (d i * monWeight a) := monomial_smul_weight (hv i) a
  let J := Σ i : ι, {a : Var →₀ ℕ // monWeight a = (d i)⁻¹ * w}
  letI (i : ι) : Finite {a : Var →₀ ℕ // monWeight a = (d i)⁻¹ * w} :=
    (finiteMonomials ((d i)⁻¹ * w)).to_subtype
  let z (j : J) : weightSpace M w :=
    ⟨m j.1 j.2, by simpa [j.2.property] using hm j.1 j.2⟩
  let L : Submodule ℂ (weightSpace M w) := Submodule.span ℂ (Set.range z)
  let e : DirectSum Weight (fun b => ↥(weightSpace M b)) ≃ₗ[ℂ] CUnderlying.obj M :=
    LinearEquiv.ofBijective (DirectSum.coeLinearMap (weightSpace M))
      (DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top (weight_indep M) hM.2)
  let P := (DirectSum.component ℂ Weight (fun d => weightSpace M d) w).comp e.symm.toLinearMap
  have proj (b : Weight) (x : weightSpace M b) :
      P x.val = DirectSum.component ℂ Weight (fun d => weightSpace M d) w
        (DirectSum.lof ℂ Weight (fun d => weightSpace M d) b x) := by
    have he : e (DirectSum.lof ℂ Weight (fun d => weightSpace M d) b x) = x.val :=
      DirectSum.coeLinearMap_lof (weightSpace M) b x
    change DirectSum.component ℂ Weight (fun d => weightSpace M d) w (e.symm x.val) = _
    rw [← he, e.symm_apply_apply]
  have hp (i : ι) (a : Var →₀ ℕ) : P (m i a) ∈ L := by
    rw [proj _ ⟨m i a, hm i a⟩, DirectSum.component.of]
    split
    · rename_i h
      have ha : monWeight a = (d i)⁻¹ * w := by rw [← h, ← mul_assoc, inv_mul_cancel, one_mul]
      apply Submodule.subset_span
      exact ⟨⟨i, a, ha⟩, Subtype.ext (by subst w; rfl)⟩
    · exact L.zero_mem
  have hs : ∀ x : CUnderlying.obj M, P x ∈ L := by
    intro x
    have hx : (show underlying.obj M from x) ∈
        Submodule.span R (Set.range (fun i => (show underlying.obj M from v i))) :=
      hspan.symm ▸ Submodule.mem_top
    obtain ⟨r, hr⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hx
    change r.sum (fun i p => includeR p • (show M from v i)) = (show M from x) at hr
    have hh : (∑ i ∈ r.support,
        (show CUnderlying.obj M from includeR (r i) • (show M from v i))) = x := hr
    rw [← hh, map_sum]
    apply Submodule.sum_mem
    intro i _
    have hterm (p : R) (a : Var →₀ ℕ) :
        (show CUnderlying.obj M from includeR (MvPolynomial.monomial a (p.coeff a)) •
          (show M from v i)) = p.coeff a • m i a := by
      change _ = algebraMap ℂ S (p.coeff a) • (includeR (MvPolynomial.monomial a 1) • (show M from v i))
      rw [← mul_smul]
      apply congrArg (fun z : S => z • (show M from v i))
      change includeR (MvPolynomial.monomial a (p.coeff a)) =
        includeR (algebraMap ℂ R (p.coeff a)) * includeR (MvPolynomial.monomial a 1)
      rw [← map_mul, ← Algebra.smul_def, MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
    let p := r i
    have he :
        (show CUnderlying.obj M from includeR p • (show M from v i)) =
          ∑ a ∈ p.support, p.coeff a • m i a := by
      nth_rw 1 [p.as_sum]
      rw [map_sum, Finset.sum_smul]
      exact Finset.sum_congr rfl (fun a _ => hterm p a)
    change P (show CUnderlying.obj M from includeR p • (show M from v i)) ∈ L
    rw [he, map_sum]
    apply Submodule.sum_mem
    intro a _
    rw [map_smul]
    exact L.smul_mem _ (hp i a)
  have htop : L = ⊤ := by
    apply top_unique
    intro x _
    have hh := hs x.val
    rwa [proj w x, DirectSum.component.lof_self] at hh
  apply Module.Finite.of_fg_top
  rw [← htop]
  exact Submodule.fg_span (Set.finite_range z : (Set.range z).Finite)

theorem gradedHomFinite (M N : gradedFP.FullSubcategory) : FiniteDimensional ℂ (M ⟶ N) := by
  classical
  obtain ⟨ι, hi, d, v, hv, hs⟩ := homogeneousGenerators M.obj M.property
  letI := hi
  letI (i : ι) := weightFinite N.obj N.property (d i)
  let E : (M ⟶ N) →ₗ[ℂ] (∀ i, weightSpace N.obj (d i)) :=
    { toFun f i := ⟨(CUnderlying.map f.hom).hom (v i), maps_weight f.hom (hv i)⟩
      map_add' := fun f g => funext fun i => Subtype.ext rfl
      map_smul' := fun c f => funext fun i => Subtype.ext rfl }
  apply FiniteDimensional.of_injective E
  intro f g he
  apply gradedFP.ι.map_injective
  apply (underlying).map_injective
  ext x
  have hfg (i : ι) :
      (underlying.map f.hom).hom (v i) = (underlying.map g.hom).hom (v i) :=
    congrArg Subtype.val (congrFun he i)
  have hp : x ∈ Submodule.span R (Set.range (fun i => (show underlying.obj M.obj from v i))) :=
    hs.symm ▸ Submodule.mem_top
  induction hp using Submodule.span_induction with
  | mem _ hx => obtain ⟨i, rfl⟩ := hx; exact hfg i
  | zero =>
    change (underlying.map f.hom).hom 0 = (underlying.map g.hom).hom 0
    rw [map_zero, map_zero]
  | add x y _ _ hx hy => simp only [map_add, hx, hy]
  | smul r x _ hx => simp only [map_smul, hx]

end

end MO479600

namespace MO479600

open scoped ModuleCat.Algebra

private theorem mapsZeroOfShortExact
    {A : Type*} [Category* A] [Abelian A] {B : ObjectProperty A}
    [HasFiniteBiproducts B.FullSubcategory]
    (F : B.FullSubcategory ⥤ ModuleCat.{0} ℂ)
    (hF : PreservesInheritedShortExactSequences F)
    {X Y : B.FullSubcategory} :
    F.map (0 : X ⟶ Y) = 0 := by
  let O : B.FullSubcategory := 0
  have ho : 𝟙 O = 0 := (isZero_zero _).eq_of_src _ _
  have h : B.ι.map (𝟙 O) ≫ B.ι.map (𝟙 O) = 0 := by
    simp [ho]
  have hs : (ShortComplex.mk (B.ι.map (𝟙 O)) (B.ι.map (𝟙 O)) h).ShortExact := by
    refine { exact := ?_, mono_f := ?_, epi_g := ?_ }
    · have hf : B.ι.map (𝟙 O) = 0 := by rw [ho]; rfl
      apply (ShortComplex.exact_iff_mono _ hf).2
      dsimp
      infer_instance
    · dsimp
      infer_instance
    · dsimp
      infer_instance
  obtain ⟨hzero, _⟩ := hF (𝟙 O) (𝟙 O) h hs
  have hoF : IsZero (F.obj O) := (IsZero.iff_id_eq_zero _).mpr (by simpa using hzero)
  calc
    F.map (0 : X ⟶ Y) = F.map ((0 : X ⟶ O) ≫ (0 : O ⟶ Y)) := by rw [zero_comp]
    _ = 0 := by rw [F.map_comp, hoF.eq_of_src (F.map (0 : O ⟶ Y)) 0, comp_zero]

private theorem tooManyRanges
    {A : Type*} [Category* A] [Abelian A] {B : ObjectProperty A}
    [HasFiniteBiproducts B.FullSubcategory]
    (Y : B.FullSubcategory) (X Z : Labels → B.FullSubcategory)
    (f : ∀ i, X i ⟶ Y) (g : ∀ i, Y ⟶ Z i)
    (hfg : ∀ i j, f i ≫ g j = 0 ↔ i = j)
    (F : B.FullSubcategory ⥤ ModuleCat.{0} ℂ) [F.Faithful]
    [FiniteDimensional ℂ (F.obj Y)] (hF : PreservesInheritedShortExactSequences F) : False := by
  classical
  let E := (Module.finBasis ℂ (F.obj Y)).equivFun
  let c : F.obj Y → Coordinates := fun v => ⟨_, E v⟩
  have hc : Function.Injective c := by
    intro x y h
    apply E.injective
    exact (Sigma.mk.inj h).2.eq
  let R : Labels → Set Coordinates := fun i => c '' Set.range (F.map (f i)).hom
  apply Function.cantor_injective R
  intro i j h
  apply (hfg i j).mp
  apply F.map_injective
  rw [F.map_comp, mapsZeroOfShortExact F hF]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  have hx : c ((F.map (f i)).hom x) ∈ R j := h ▸ Set.mem_image_of_mem c ⟨x, rfl⟩
  obtain ⟨w, ⟨y, rfl⟩, hw⟩ := hx
  have he := hc hw
  have hz : F.map (f j) ≫ F.map (g j) = 0 := by
    rw [← F.map_comp, (hfg j j).mpr rfl, mapsZeroOfShortExact F hF]
  change (F.map (g j)).hom ((F.map (f i)).hom x) = 0
  rw [← he]
  exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom hz) y


universe u v z k
private theorem finiteFiltrationsOfRank
    {A : Type u} [Category.{v} A] [Abelian A] (B : ObjectProperty A)
    {K : Type k} [Field K] (G : A ⥤ ModuleCat.{z} K)
    [G.Additive] [G.PreservesMonomorphisms] [PreservesFiniteColimits G]
    (finiteG : ∀ X : A, FiniteDimensional K (G.obj X))
    (detect : ∀ X : A, B X → IsZero (G.obj X) → IsZero X) :
    HasFiniteFiltrations B := by
  intro Y hY I _ s hs hB
  let r : I → Fin (Module.finrank K (G.obj Y) + 1) := fun i =>
    ⟨Module.finrank K (G.obj (s i : A)), Nat.lt_succ_of_le
      ((G.map (s i).arrow).hom.finrank_le_finrank_of_injective
        ((ModuleCat.mono_iff_injective _).mp inferInstance))⟩
  apply Finite.of_injective r
  apply StrictMono.injective
  intro i j hij
  let a := Subobject.ofLE (s i) (s j) (hs.monotone hij.le)
  have ha : Mono a := inferInstance
  have hle := (G.map a).hom.finrank_le_finrank_of_injective
    ((ModuleCat.mono_iff_injective _).mp inferInstance)
  change Module.finrank K (G.obj (s i : A)) < Module.finrank K (G.obj (s j : A))
  refine lt_of_le_of_ne hle (fun he => ?_)
  have hepi : Epi (G.map a) := (ModuleCat.epi_iff_surjective _).mpr
    ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank he).mp
      ((ModuleCat.mono_iff_injective _).mp inferInstance))
  have hz : IsZero (G.obj (cokernel a)) :=
    (IsZero.of_iso (Limits.isZero_cokernel_of_epi (G.map a)) (PreservesCokernel.iso G a))
  have hz' : IsZero (cokernel a) := by
    obtain ⟨Q, hQ, ⟨e⟩⟩ := hB i j hij
    exact (detect Q hQ (hz.of_iso (G.mapIso e.symm))).of_iso e
  have hea : Epi a := by
    constructor
    intro Z p q hpq
    have heq : a ≫ (p - q) = 0 := by rw [Preadditive.comp_sub, hpq, sub_self]
    rw [← sub_eq_zero, ← cokernel.π_desc a (p - q) heq]
    rw [hz'.eq_of_src (cokernel.desc a (p - q) heq) 0, comp_zero]
  have hiso : IsIso a := isIso_of_mono_of_epi a
  have : s i = s j := Subobject.eq_of_comm (asIso a) (Subobject.ofLE_arrow _)
  exact (ne_of_lt (hs hij)) this

end MO479600


namespace MO479600

open scoped ModuleCat.Algebra

noncomputable section

instance gradedZero : gradedFP.ContainsZero where
  exists_zero := by
    let Z := ModuleCat.of S (Fin 0 → S)
    letI : Subsingleton (underlying.obj Z) := inferInstanceAs (Subsingleton (Fin 0 → S))
    letI : Subsingleton (CUnderlying.obj Z) := inferInstanceAs (Subsingleton (Fin 0 → S))
    refine ⟨Z, ModuleCat.isZero_of_subsingleton _, inferInstance, ?_⟩
    apply top_unique
    intro x _
    rw [show x = 0 from Subsingleton.elim _ _]
    exact Submodule.zero_mem _

instance gradedKernels : gradedFP.IsClosedUnderKernels where
  kernels_le := by
    rintro _ ⟨f, c, hc, hX, hY⟩
    apply gradedFP.prop_of_iso (IsLimit.conePointUniqueUpToIso (ModuleCat.kernelIsLimit f) hc)
    letI := hX.1
    letI := hY.1
    refine ⟨?_, ?_⟩
    · exact polynomialKerFP (underlying.map f).hom
    · exact span_of_exact (ModuleCat.ofHom f.hom.ker.subtype) f
        (LinearMap.exact_subtype_ker_map (CUnderlying.map f).hom) Subtype.val_injective hX.2

set_option maxHeartbeats 500000 in
instance gradedCokernels : gradedFP.IsClosedUnderCokernels where
  cokernels_le := by
    rintro _ ⟨f, c, hc, hX, hY⟩
    apply gradedFP.prop_of_iso (IsColimit.coconePointUniqueUpToIso (ModuleCat.cokernelIsColimit f) hc)
    letI := hX.1
    letI := hY.1
    refine ⟨?_, ?_⟩
    · let q := (underlying.map (ModuleCat.ofHom f.hom.range.mkQ)).hom
      have hq : Function.Surjective q := Submodule.mkQ_surjective f.hom.range
      apply Module.finitePresentation_of_surjective q hq
      have hker : q.ker = (underlying.map f).hom.range := by
        ext x
        exact (Submodule.Quotient.mk_eq_zero _).trans Iff.rfl
      rw [hker]
      exact Module.Finite.iff_fg.mp (Module.Finite.range _)
    · exact span_of_surj (ModuleCat.ofHom f.hom.range.mkQ) (Submodule.mkQ_surjective f.hom.range) hY.2

theorem moduleFiniteProducts (P : ObjectProperty (ModuleCat.{0} S))
    (h : ∀ (ι : Type) [Fintype ι] (M : ι → ModuleCat.{0} S), (∀ i, P (M i)) →
      P (ModuleCat.of S (∀ i, M i))) [P.IsClosedUnderIsomorphisms] :
    P.IsClosedUnderFiniteProducts where
  isClosedUnderLimitsOfShape ι := ObjectProperty.IsClosedUnderLimitsOfShape.mk' (by
    classical
    letI := Fintype.ofFinite ι
    rintro _ ⟨p, hp⟩
    let M := p.obj ∘ Discrete.mk
    let e := (IsLimit.postcomposeHomEquiv Discrete.natIsoFunctor (limit.cone p)).symm (limit.isLimit p)
    apply P.prop_of_iso (IsLimit.conePointUniqueUpToIso (ModuleCat.HasLimit.productLimitCone M).isLimit e)
    exact h ι M (fun i => hp ⟨i⟩))

instance gradedProducts : gradedFP.IsClosedUnderFiniteProducts :=
  moduleFiniteProducts gradedFP (by
    intro ι _ M hM
    letI (i : ι) := (hM i).1
    refine ⟨?_, span_of_product M (fun i => (hM i).2)⟩
    exact Module.FinitePresentation.pi (fun i => underlying.obj (M i)))

instance ambientAbelian : Abelian Ambient := inferInstanceAs (Abelian gradedFP.FullSubcategory)

def torsionFreeModules : ObjectProperty (ModuleCat.{0} S) :=
  fun M => Module.IsTorsionFree R (underlying.obj M)

abbrev torsionFree : ObjectProperty Ambient := torsionFreeModules.inverseImage gradedFP.ι

instance torsionFreeIso : torsionFreeModules.IsClosedUnderIsomorphisms where
  of_iso {X Y} e h := by
    letI : Module.IsTorsionFree R (underlying.obj X) := h
    let l := (underlying.mapIso e).toLinearEquiv
    exact l.symm.injective.moduleIsTorsionFree l.symm l.symm.map_smul

instance torsionFreeProductsS : torsionFreeModules.IsClosedUnderFiniteProducts :=
  moduleFiniteProducts torsionFreeModules (by
    intro ι _ M hM
    letI (i : ι) : Module.IsTorsionFree R (underlying.obj (M i)) := hM i
    exact inferInstanceAs (Module.IsTorsionFree R (∀ i, underlying.obj (M i))))

instance torsionFreeProducts : torsionFree.IsClosedUnderFiniteProducts where
  isClosedUnderLimitsOfShape ι _ := by
    letI : PreservesLimitsOfShape (Discrete ι) gradedFP.ι := ⟨fun {_} => inferInstance⟩
    exact ObjectProperty.IsClosedUnderLimitsOfShape.inverseImage (Discrete ι) torsionFreeModules gradedFP.ι

instance torsionFreeBiproducts : HasFiniteBiproducts torsionFree.FullSubcategory :=
  HasFiniteBiproducts.of_hasFiniteProducts

instance ambientInclusionPreservesMonos : gradedFP.ι.PreservesMonomorphisms :=
  gradedFP.preservesMonomorphisms_ι_of_isNormalEpiCategory

instance ambientInclusionPreservesFiniteColimits : PreservesFiniteColimits gradedFP.ι := by
  letI {X Y : Ambient} (f : X ⟶ Y) : PreservesColimit (parallelPair f 0) gradedFP.ι :=
    gradedFP.preservesCokernels_ι f
  exact gradedFP.ι.preservesFiniteColimits_of_preservesCokernels

end

end MO479600

namespace MO479600

open scoped ModuleCat.Algebra

noncomputable section

def homOfIntertwines {M N : ModuleCat.{0} S}
    (f : underlying.obj M →ₗ[R] underlying.obj N)
    (hf : ∀ (i : Labels) (x : M), f (letter i • x) = letter i • (show N from f x)) :
    M ⟶ N := by
  have hf' (w : W) (x : M) :
      f (SkewMonoidAlgebra.of R W w • x) = SkewMonoidAlgebra.of R W w • (show N from f x) := by
    induction w using FreeMonoid.inductionOn generalizing x with
    | one => rw [map_one, one_smul, one_smul]
    | of i => exact hf i x
    | mul a b ha hb => rw [map_mul, mul_smul, ha, hb, mul_smul]
  refine ModuleCat.ofHom { toFun := fun x => f x, map_add' := f.map_add, map_smul' := ?_ }
  intro s x
  change f (s • x) = s • (show N from f x)
  induction s using SkewMonoidAlgebra.induction_on with
  | zero => rw [zero_smul, zero_smul]; exact f.map_zero
  | add a b ha hb =>
    rw [add_smul, add_smul]
    exact (f.map_add _ _).trans (congrArg₂ (· + ·) ha hb)
  | single w p =>
    have he : SkewMonoidAlgebra.single w p = includeR p * SkewMonoidAlgebra.of R W w := by
      simp [SkewMonoidAlgebra.of_apply, includeR, SkewMonoidAlgebra.singleOneRingHom]
    rw [he, mul_smul, mul_smul]
    have hh := f.map_smul p (show underlying.obj M from SkewMonoidAlgebra.of R W w • x)
    change f (includeR p • (SkewMonoidAlgebra.of R W w • x)) =
      includeR p • (show N from f (SkewMonoidAlgebra.of R W w • x)) at hh
    rw [hh, hf']

def shiftScalarIso (d : Weight) : underlying.obj (shifted d) ≃ₗ[R] R where
  toFun x := x
  invFun x := x
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' := shift_smul d

theorem shiftedFP (d : Weight) : gradedFP (shifted d) := by
  refine ⟨Module.FinitePresentation.of_equiv (shiftScalarIso d).symm, ?_⟩
  apply top_unique
  intro x _
  let p : R := x
  have he : x = ∑ a ∈ p.support,
      (show CUnderlying.obj (shifted d) from MvPolynomial.monomial a (p.coeff a)) := p.as_sum
  rw [he]
  apply Submodule.sum_mem
  intro a _
  exact (le_iSup (weightSpace (shifted d)) (d * monWeight a)) (monomial_mem_shifted d a _)

def tag (i : Labels) : Weight := fun j => if j = i then two else 1

theorem tag_scale (i j : Labels) (b : Bool) :
    scale j (MvPolynomial.X (i,b)) = (tag i j : ℂ) • MvPolynomial.X (i,b) := by
  rw [scale_X]
  by_cases h : j = i <;> simp [tag, h, two]

abbrev plane : ModuleCat.{0} S := ModuleCat.of S (Bool → shifted 1)

theorem planeFP : gradedFP plane := by
  refine ⟨?_, span_of_product (fun _ : Bool => shifted 1) (fun _ => (shiftedFP 1).2)⟩
  letI : Module.FinitePresentation R (underlying.obj (shifted 1)) := (shiftedFP 1).1
  exact Module.FinitePresentation.pi (fun _ : Bool => underlying.obj (shifted 1))

abbrev shiftValue {d : Weight} (x : shifted d) : R := x

abbrev ofShiftValue (d : Weight) (x : R) : shifted d := x

theorem shiftValue_smul (d : Weight) (p : R) (x : shifted d) :
    shiftValue (d := d) (includeR p • x) = p * shiftValue x :=
  shift_smul d p (shiftValue x)

theorem shiftValue_letter (d : Weight) (i : Labels) (x : shifted d) :
    shiftValue (d := d) (letter i • x) = (d i : ℂ) • scale i (shiftValue x) :=
  shift_letter d i x

def columnLin (i : Labels) : underlying.obj (shifted (tag i)) →ₗ[R] underlying.obj plane where
  toFun x b :=
    let y : R := (MvPolynomial.X (i,b) : R) * shiftValue (d := tag i) x
    ofShiftValue 1 y
  map_add' x y := by
    funext b
    exact mul_add (MvPolynomial.X (i,b) : R) (shiftValue (d := tag i) x) (shiftValue (d := tag i) y)
  map_smul' r x := by
    funext b
    let p : R := MvPolynomial.X (i,b)
    let z := ofShiftValue (tag i) (shiftValue (d := tag i) x)
    change p * shiftValue (d := tag i) (includeR r • z) =
      shiftValue (includeR r • ofShiftValue 1 (p * shiftValue z))
    rw [shiftValue_smul (tag i), shiftValue_smul 1]
    change p * (r * shiftValue (d := tag i) x) = r * (p * shiftValue (d := tag i) x)
    ring

def column (i : Labels) : shifted (tag i) ⟶ plane :=
  homOfIntertwines (columnLin i) (by
    intro j x
    funext b
    let p : R := MvPolynomial.X (i,b)
    change p * shiftValue (d := tag i) (letter j • x) =
      shiftValue (letter j • ofShiftValue 1 (p * shiftValue x))
    rw [shiftValue_letter (tag i), shiftValue_letter 1]
    change p * ((tag i j : ℂ) • scale j (shiftValue x)) =
      (1 : ℂ) • scale j (MvPolynomial.X (i,b) * shiftValue x)
    rw [map_mul, tag_scale, one_smul, mul_smul_comm, smul_mul_assoc])

def rowLin (i : Labels) : underlying.obj plane →ₗ[R] underlying.obj (shifted (tag i)⁻¹) where
  toFun x := ofShiftValue (tag i)⁻¹
    (MvPolynomial.X (i,true) * shiftValue (x false) - MvPolynomial.X (i,false) * shiftValue (x true))
  map_add' x y := by
    change (MvPolynomial.X (i,true) : R) * (shiftValue (x false) + shiftValue (y false)) -
      MvPolynomial.X (i,false) * (shiftValue (x true) + shiftValue (y true)) =
      (MvPolynomial.X (i,true) * shiftValue (x false) - MvPolynomial.X (i,false) * shiftValue (x true)) +
      (MvPolynomial.X (i,true) * shiftValue (y false) - MvPolynomial.X (i,false) * shiftValue (y true))
    rw [mul_add, mul_add]
    abel
  map_smul' r x := by
    let p : R := MvPolynomial.X (i,true)
    let q : R := MvPolynomial.X (i,false)
    change p * shiftValue (d := 1) (includeR r • x false) -
      q * shiftValue (d := 1) (includeR r • x true) =
      shiftValue (includeR r • ofShiftValue (tag i)⁻¹
        (p * shiftValue (x false) - q * shiftValue (x true)))
    rw [shiftValue_smul 1, shiftValue_smul 1, shiftValue_smul (tag i)⁻¹]
    change p * (r * shiftValue (x false)) - q * (r * shiftValue (x true)) =
      r * (p * shiftValue (x false) - q * shiftValue (x true))
    ring

def row (i : Labels) : plane ⟶ shifted (tag i)⁻¹ :=
  homOfIntertwines (rowLin i) (by
    intro j x
    let p : R := MvPolynomial.X (i,true)
    let q : R := MvPolynomial.X (i,false)
    change p * shiftValue (d := 1) (letter j • x false) -
      q * shiftValue (d := 1) (letter j • x true) =
      shiftValue (letter j • ofShiftValue (tag i)⁻¹
        (p * shiftValue (x false) - q * shiftValue (x true)))
    rw [shiftValue_letter 1, shiftValue_letter 1, shiftValue_letter (tag i)⁻¹]
    change p * ((1 : ℂ) • scale j (shiftValue (x false))) -
      q * ((1 : ℂ) • scale j (shiftValue (x true))) =
      ((tag i j)⁻¹ : ℂˣ).val •
        scale j (MvPolynomial.X (i,true) * shiftValue (x false) -
          MvPolynomial.X (i,false) * shiftValue (x true))
    rw [map_sub, map_mul, map_mul, tag_scale, tag_scale]
    simp only [one_smul, smul_mul_assoc, ← smul_sub, smul_smul, Units.inv_mul]
    rfl)

theorem different_cross_terms (i j : Labels) (h : i ≠ j) :
    (MvPolynomial.X (j,true) : R) * MvPolynomial.X (i,false) ≠
      MvPolynomial.X (j,false) * MvPolynomial.X (i,true) := by
  classical
  rw [← pow_one (MvPolynomial.X (j,true) : R), ← pow_one (MvPolynomial.X (i,false) : R),
    ← pow_one (MvPolynomial.X (j,false) : R), ← pow_one (MvPolynomial.X (i,true) : R)]
  simp only [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul, one_mul]
  intro he
  let a : Var →₀ ℕ := Finsupp.single (j,true) 1 + Finsupp.single (i,false) 1
  let b : Var →₀ ℕ := Finsupp.single (j,false) 1 + Finsupp.single (i,true) 1
  have hab : a ≠ b := by
    intro hab
    have hh := congrArg (fun t : Var →₀ ℕ => t (i,false)) hab
    simp [a, b, Finsupp.single_apply, h, h.symm] at hh
  have hc := congrArg (MvPolynomial.coeff a) he
  change MvPolynomial.coeff a (MvPolynomial.monomial a (1 : ℂ)) =
    MvPolynomial.coeff a (MvPolynomial.monomial b (1 : ℂ)) at hc
  simp [MvPolynomial.coeff_monomial, hab, hab.symm] at hc

theorem row_column (i j : Labels) : column i ≫ row j = 0 ↔ i = j := by
  constructor
  · intro h
    by_contra hn
    have hh := ConcreteCategory.congr_hom h (show shifted (tag i) from (1 : R))
    change MvPolynomial.X (j,true) * (MvPolynomial.X (i,false) * 1) -
      MvPolynomial.X (j,false) * (MvPolynomial.X (i,true) * 1) = (0 : R) at hh
    simp only [mul_one, sub_eq_zero] at hh
    exact different_cross_terms i j hn hh
  · rintro rfl
    ext x
    change MvPolynomial.X (i,true) * (MvPolynomial.X (i,false) * (show R from x)) -
      MvPolynomial.X (i,false) * (MvPolynomial.X (i,true) * (show R from x)) = (0 : R)
    ring

end

end MO479600

namespace MO479600

noncomputable section

open scoped nonZeroDivisors TensorProduct ModuleCat.Algebra

abbrev K := FractionRing R

theorem scaleInjective (i : Labels) : Function.Injective (scale i) := by
  let inv : R →ₐ[ℂ] R := MvPolynomial.aeval fun v =>
    (if i = v.1 then (2 : ℂ)⁻¹ else 1) • MvPolynomial.X v
  have he : inv.comp (scale i) = AlgHom.id ℂ R := by
    ext1 v
    rw [AlgHom.comp_apply, scale_X, map_smul, AlgHom.id_apply]
    simp only [inv, MvPolynomial.aeval_X, smul_smul]
    split <;> simp <;> norm_num
  exact fun x y h => by
    simpa only [← AlgHom.comp_apply, he, AlgHom.id_apply] using congrArg inv h

theorem letterPreservesTorsion (M : ModuleCat.{0} S) (i : Labels) (x : M)
    (hx : x ∈ Submodule.torsion R (underlying.obj M)) :
    letter i • x ∈ Submodule.torsion R (underlying.obj M) := by
  obtain ⟨r, hr⟩ :=
    (Submodule.mem_torsion_iff (R := R) (show underlying.obj M from x)).mp hx
  have hne : (r : R) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp r.property
  have hnr : scale i (r : R) ≠ 0 := fun h =>
    hne (scaleInjective i (h.trans (map_zero _).symm))
  apply (Submodule.mem_torsion_iff (R := R)
    (show underlying.obj M from letter i • x)).mpr
  refine ⟨⟨_, mem_nonZeroDivisors_iff_ne_zero.mpr hnr⟩, ?_⟩
  change includeR (scale i (r : R)) • (letter i • x) = (0 : M)
  change includeR (r : R) • x = (0 : M) at hr
  rw [← mul_smul, ← letter_mul_includeR, mul_smul, hr, smul_zero]

def torsionSub (M : ModuleCat.{0} S) : Submodule S M where
  carrier := { x | (show underlying.obj M from x) ∈ Submodule.torsion R (underlying.obj M) }
  zero_mem' := (Submodule.torsion R (underlying.obj M)).zero_mem
  add_mem' := (Submodule.torsion R (underlying.obj M)).add_mem
  smul_mem' s x hx := by
    have hw (w : W) : ∀ y : M, y ∈ Submodule.torsion R (underlying.obj M) →
        SkewMonoidAlgebra.of R W w • y ∈ Submodule.torsion R (underlying.obj M) := by
      induction w using FreeMonoid.inductionOn with
      | one => simpa
      | of i => exact letterPreservesTorsion M i
      | mul a b ha hb =>
        intro y hy
        rw [map_mul, mul_smul]
        exact ha _ (hb _ hy)
    change s • x ∈ Submodule.torsion R (underlying.obj M)
    induction s using SkewMonoidAlgebra.induction_on with
    | zero =>
      rw [zero_smul]
      exact (Submodule.torsion R (underlying.obj M)).zero_mem
    | add a b ha hb =>
      rw [add_smul]
      exact (Submodule.torsion R (underlying.obj M)).add_mem ha hb
    | single w p =>
      have he : SkewMonoidAlgebra.single w p = includeR p * SkewMonoidAlgebra.of R W w := by
        simp [SkewMonoidAlgebra.of_apply, includeR, SkewMonoidAlgebra.singleOneRingHom]
      rw [he, mul_smul]
      exact (Submodule.torsion R (underlying.obj M)).smul_mem p (hw w x hx)


theorem localizationKerTorsion {M N : Type*} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (f : M →ₗ[R] N) [IsLocalizedModule R⁰ f] :
    f.ker = Submodule.torsion R M := by
  ext x
  rw [LinearMap.mem_ker, Submodule.mem_torsion_iff]
  constructor
  · intro h
    obtain ⟨r, hr⟩ := IsLocalizedModule.exists_of_eq (S := R⁰) (f := f)
      (h.trans f.map_zero.symm)
    exact ⟨r, hr.trans (smul_zero _)⟩
  · rintro ⟨r, hr⟩
    apply IsLocalizedModule.smul_injective f r
    change (r : R) • f x = (r : R) • (0 : N)
    change (r : R) • x = 0 at hr
    rw [← map_smul, hr, map_zero, smul_zero]

theorem localizedFP (M : ModuleCat.{0} R) [Module.FinitePresentation R M] :
    Module.FinitePresentation K (M.localizedModule R⁰) := by
  exact Module.FinitePresentation.of_equiv
    (Shrink.linearEquiv.{0} K (LocalizedModule R⁰ M)).symm

theorem torsionFP (M : Type) [AddCommGroup M] [Module R M] [Module.FinitePresentation R M] :
    Module.FinitePresentation R (Submodule.torsion R M) := by
  let X := ModuleCat.of R M
  let N := X.localizedModule R⁰
  let f := X.localizedModuleMkLinearMap R⁰
  letI : IsLocalizedModule R⁰ f := ModuleCat.localizedModule_isLocalizedModule X R⁰
  letI : Module.FinitePresentation K N := localizedFP X
  let n := Module.finrank K N
  let e : N ≃ₗ[K] (Fin n → K) := (Module.finBasis K N).equivFun
  let g : (Fin n → R) →ₗ[R] (Fin n → K) := (Algebra.linearMap R K).compLeft (Fin n)
  letI : IsLocalizedModule R⁰ g :=
    (isLocalizedModule_iff_isBaseChange R⁰ K g).mpr
      (IsBaseChange.linearMap R K |>.finitePow (Fin n))
  obtain ⟨h, r, hr⟩ := Module.FinitePresentation.exists_lift_of_isLocalizedModule R⁰ g
    ((e.restrictScalars R).toLinearMap.comp f)
  have hg : Function.Injective g := by
    intro x y he
    funext i
    exact IsFractionRing.injective R K (congrFun he i)
  have heq : h.ker = f.ker := by
    ext x
    simp only [LinearMap.mem_ker]
    have hx := DFunLike.congr_fun hr x
    change g (h x) = r • (e (f x)) at hx
    constructor
    · intro hh
      rw [hh, map_zero] at hx
      apply e.injective
      rw [e.map_zero]
      apply IsLocalizedModule.smul_injective g r
      change r • e (f x) = r • (0 : Fin n → K)
      rwa [smul_zero, eq_comm]
    · intro hf
      rw [hf, map_zero, smul_zero] at hx
      exact hg (hx.trans g.map_zero.symm)
  rw [← localizationKerTorsion f, ← heq]
  exact polynomialKerFP h

end

end MO479600

namespace MO479600

open scoped ModuleCat.Algebra

noncomputable section

universe a b c

noncomputable instance ambientSmallInstance : EssentiallySmall.{0} Ambient := ambientSmall

abbrev Lifted := ULiftHom.{b} (ULift.{a} (SmallModel.{0} Ambient))

def liftedEquiv : Lifted.{a,b} ≌ Ambient :=
  (ULiftHomULiftCategory.equiv.{b,a,0,0} (SmallModel.{0} Ambient)).symm.trans
    (equivSmallModel.{0} Ambient).symm

theorem liftedSmall : EssentiallySmall.{c} Lifted.{a,b} :=
  EssentiallySmall.mk' ((liftedEquiv.trans (equivSmallModel.{0} Ambient)).trans
    (AsSmall.equiv : SmallModel.{0} Ambient ≌ AsSmall.{c} (SmallModel.{0} Ambient)))

instance liftedPreadditive : Preadditive Lifted.{a,b} :=
  Preadditive.ofFullyFaithful liftedEquiv.fullyFaithfulFunctor

instance liftedAdditive : (liftedEquiv.{a,b}).functor.Additive :=
  liftedEquiv.fullyFaithfulFunctor.additive_ofFullyFaithful

instance liftedInverseAdditive : (liftedEquiv.{a,b}).inverse.Additive :=
  liftedEquiv.additive_inverse_of_FullyFaithful

instance liftedProducts : HasFiniteProducts Lifted.{a,b} where
  out := fun _ => Adjunction.hasLimitsOfShape_of_equivalence liftedEquiv.functor

instance liftedAbelian [Abelian Ambient] : Abelian Lifted.{a,b} :=
  abelianOfEquivalence liftedEquiv.functor

def liftedHomModule (X Y : Lifted.{a,b}) : Module ℂ (X ⟶ Y) :=
  liftedEquiv.fullyFaithfulFunctor.homEquiv.module ℂ

theorem lifted_map_smul {X Y : Lifted.{a,b}} (r : ℂ) (f : X ⟶ Y) :
    letI := liftedHomModule X Y
    liftedEquiv.functor.map (r • f) = r • liftedEquiv.functor.map f :=
  liftedEquiv.fullyFaithfulFunctor.homEquiv.apply_symm_apply _

instance liftedLinear : Linear ℂ Lifted.{a,b} where
  homModule := liftedHomModule
  smul_comp X Y Z r f g := liftedEquiv.functor.map_injective (by
    rw [Functor.map_comp, lifted_map_smul, lifted_map_smul, Functor.map_comp, Linear.smul_comp])
  comp_smul X Y Z f r g := liftedEquiv.functor.map_injective (by
    rw [Functor.map_comp, lifted_map_smul, lifted_map_smul, Functor.map_comp, Linear.comp_smul])

theorem liftedHomFinite
    (h : ∀ X Y : Ambient, FiniteDimensional ℂ (X ⟶ Y))
    (X Y : Lifted.{a,b}) : FiniteDimensional ℂ (X ⟶ Y) := by
  letI := h (liftedEquiv.functor.obj X) (liftedEquiv.functor.obj Y)
  let L : (X ⟶ Y) →ₗ[ℂ] (liftedEquiv.functor.obj X ⟶ liftedEquiv.functor.obj Y) :=
    { toFun := liftedEquiv.functor.map
      map_add' := fun _ _ => liftedEquiv.functor.map_add
      map_smul' := lifted_map_smul }
  exact FiniteDimensional.of_injective L liftedEquiv.functor.map_injective

end

end MO479600

namespace MO479600

noncomputable section

def rankFunctor : Ambient ⥤ ModuleCat.{0} K :=
  gradedFP.ι ⋙ underlying ⋙ ModuleCat.localizedModuleFunctor R⁰

instance : rankFunctor.Additive := inferInstanceAs
  (gradedFP.ι ⋙ underlying ⋙ ModuleCat.localizedModuleFunctor R⁰).Additive

instance : rankFunctor.PreservesMonomorphisms := inferInstanceAs
  (gradedFP.ι ⋙ underlying ⋙ ModuleCat.localizedModuleFunctor R⁰).PreservesMonomorphisms

instance : PreservesFiniteColimits rankFunctor := inferInstanceAs
  (PreservesFiniteColimits (gradedFP.ι ⋙ underlying ⋙ ModuleCat.localizedModuleFunctor R⁰))

theorem rankFinite (X : Ambient) : FiniteDimensional K (rankFunctor.obj X) := by
  letI := X.property.1
  let M := underlying.obj X.obj
  letI := localizedFP M
  exact inferInstanceAs (Module.Finite K (M.localizedModule R⁰))

theorem rankDetect (X : Ambient) (hX : torsionFree X) (hz : IsZero (rankFunctor.obj X)) :
    IsZero X := by
  letI : Module.IsTorsionFree R (underlying.obj X.obj) := hX
  let f := (underlying.obj X.obj).localizedModuleMkLinearMap R⁰
  letI : IsLocalizedModule R⁰ f := ModuleCat.localizedModule_isLocalizedModule _ _
  have hker : f.ker = ⊥ := (localizationKerTorsion f).trans
    ((Submodule.isTorsionFree_iff_torsion_eq_bot (R := R) (M := underlying.obj X.obj)).mp hX)
  have hf := LinearMap.ker_eq_bot.mp hker
  letI : Subsingleton X.obj := ⟨fun x y => hf
    ((ConcreteCategory.congr_hom (hz.eq_of_src (𝟙 _) 0) (f x)).trans
      (ConcreteCategory.congr_hom (hz.eq_of_src (𝟙 _) 0) (f y)).symm)⟩
  have hXzero : IsZero X.obj := ModuleCat.isZero_of_subsingleton X.obj
  exact IsZero.of_full_of_faithful_of_isZero gradedFP.ι X hXzero

def torsionObjects : ObjectProperty Ambient :=
  fun X => Module.IsTorsion R (underlying.obj X.obj)

theorem torsionOrthogonal {U V : Ambient} (hU : torsionObjects U) (hV : torsionFree V)
    (f : U ⟶ V) : f = 0 := by
  letI : Module.IsTorsionFree R (underlying.obj V.obj) := hV
  apply gradedFP.ι.map_injective
  apply underlying.map_injective
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  obtain ⟨r, hr⟩ := hU (x := x)
  let l := (underlying.map f.hom).hom
  change l x = 0
  have hr' : (r : R) • l x = 0 := by
    rw [← l.map_smul, show (r : R) • x = 0 from hr, l.map_zero]
  exact ((Module.isTorsionFree_iff_smul_eq_zero.mp hV) _ _ hr').resolve_left
    (mem_nonZeroDivisors_iff_ne_zero.mp r.property)

theorem ambientTorsionFiltration : HasTorsionFiltration torsionFree := by
  refine ⟨torsionObjects, fun hU hV f => torsionOrthogonal hU hV f, ?_⟩
  intro X
  letI := X.property.1
  let P := torsionSub X.obj
  let T := ModuleCat.of S P
  let Q := ModuleCat.of S (X.obj ⧸ P)
  let f : T ⟶ X.obj := ModuleCat.ofHom P.subtype
  let g : X.obj ⟶ Q := ModuleCat.ofHom P.mkQ
  have hf : Function.Injective f.hom := Subtype.val_injective
  have hg : Function.Surjective g.hom := P.mkQ_surjective
  have he : Function.Exact f.hom g.hom := LinearMap.exact_subtype_mkQ P
  have hT : gradedFP T := by
    refine ⟨?_, span_of_exact f g he hf X.property.2⟩
    exact torsionFP (underlying.obj X.obj)
  have hQ : gradedFP Q := by
    refine ⟨?_, span_of_surj g hg X.property.2⟩
    let l := (underlying.map g).hom
    apply Module.finitePresentation_of_surjective l hg
    have hker : l.ker = Submodule.torsion R (underlying.obj X.obj) := by
      ext x
      exact (Submodule.Quotient.mk_eq_zero P).trans Iff.rfl
    rw [hker]
    letI := torsionFP (underlying.obj X.obj)
    exact Module.Finite.iff_fg.mp inferInstance
  let TX : Ambient := ⟨T, hT⟩
  let QX : Ambient := ⟨Q, hQ⟩
  let f' : TX ⟶ X := ObjectProperty.homMk f
  let g' : X ⟶ QX := ObjectProperty.homMk g
  have hfg : f' ≫ g' = 0 := by
    apply gradedFP.ι.map_injective
    exact ModuleCat.hom_ext he.linearMap_comp_eq_zero
  let seq := ShortComplex.mk f' g' hfg
  refine ⟨seq, rfl, ?_, ?_, ?_⟩
  · exact Submodule.torsion_isTorsion (R := R) (M := underlying.obj X.obj)
  · exact inferInstanceAs
      (Module.IsTorsionFree R (underlying.obj X.obj ⧸ Submodule.torsion R (underlying.obj X.obj)))
  · apply ShortExact.reflects_shortExact_of_faithful gradedFP.ι
    exact ModuleCat.shortComplex_shortExact _ he hf hg

theorem shiftedTorsionFree (d : Weight) : torsionFreeModules (shifted d) := by
  let e := shiftScalarIso d
  exact e.injective.moduleIsTorsionFree e e.map_smul

theorem planeTorsionFree : torsionFreeModules plane := by
  letI : Module.IsTorsionFree R (underlying.obj (shifted 1)) := shiftedTorsionFree 1
  exact inferInstanceAs (Module.IsTorsionFree R (Bool → underlying.obj (shifted 1)))

theorem ambientDiagram :
    ∃ (Y : torsionFree.FullSubcategory)
      (X Z : Labels → torsionFree.FullSubcategory)
      (f : ∀ i, X i ⟶ Y) (g : ∀ i, Y ⟶ Z i),
      ∀ i j, f i ≫ g j = 0 ↔ i = j := by
  let Y : torsionFree.FullSubcategory := ⟨⟨plane, planeFP⟩, planeTorsionFree⟩
  let X (i : Labels) : torsionFree.FullSubcategory :=
    ⟨⟨shifted (tag i), shiftedFP _⟩, shiftedTorsionFree _⟩
  let Z (i : Labels) : torsionFree.FullSubcategory :=
    ⟨⟨shifted (tag i)⁻¹, shiftedFP _⟩, shiftedTorsionFree _⟩
  let f (i) : X i ⟶ Y := ObjectProperty.homMk (ObjectProperty.homMk (column i))
  let g (i) : Y ⟶ Z i := ObjectProperty.homMk (ObjectProperty.homMk (row i))
  refine ⟨Y, X, Z, f, g, fun i j => ?_⟩
  let I := torsionFree.ι ⋙ gradedFP.ι
  trans column i ≫ row j = 0
  · have hcomp : I.map (f i ≫ g j) = column i ≫ row j := I.map_comp _ _
    have hzero : I.map (0 : X i ⟶ Z j) = 0 := I.map_zero _ _
    rw [← hcomp, ← hzero]
    exact ⟨congrArg I.map, fun he => I.map_injective he⟩
  · exact row_column i j

end

end MO479600

namespace MO479600

noncomputable section

universe a b

theorem torsionFiltrationAcrossEquivalence
    {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    (e : C ≌ D) [e.functor.Additive] [e.inverse.Additive]
    (B : ObjectProperty D) [B.IsClosedUnderIsomorphisms] (h : HasTorsionFiltration B) :
    HasTorsionFiltration (B.inverseImage e.functor) := by
  obtain ⟨T, hOrth, hSeq⟩ := h
  refine ⟨T.isoClosure.inverseImage e.functor, ?_, ?_⟩
  · intro U V hU hV f
    obtain ⟨W, hW, ⟨i⟩⟩ := hU
    apply e.functor.map_injective
    rw [e.functor.map_zero, ← cancel_epi i.inv, comp_zero]
    exact hOrth hW hV (i.inv ≫ e.functor.map f)
  · intro X
    obtain ⟨S, hS, hT, hB, hExact⟩ := hSeq (e.functor.obj X)
    let P := S.map e.inverse
    let i : P.X₂ ≅ X := e.inverse.mapIso (eqToIso hS) ≪≫ (e.unitIso.app X).symm
    let Q := ShortComplex.mk (P.f ≫ i.hom) (i.inv ≫ P.g) (by simp)
    have ePQ : P ≅ Q := ShortComplex.isoMk (Iso.refl _) i (Iso.refl _)
      (by simp [Q]) (by simp [Q])
    refine ⟨Q, rfl, ⟨S.X₁, hT, ⟨e.counitIso.app S.X₁⟩⟩, ?_, ?_⟩
    · exact B.prop_of_iso (e.counitIso.app S.X₃).symm hB
    · exact ShortComplex.shortExact_of_iso ePQ (hExact.map_of_exact e.inverse)

abbrev liftedTorsionFree : ObjectProperty Lifted.{a,b} :=
  torsionFree.inverseImage liftedEquiv.functor

instance liftedTorsionFreeProducts : liftedTorsionFree.{a,b}.IsClosedUnderFiniteProducts where
  isClosedUnderLimitsOfShape ι _ :=
    ObjectProperty.IsClosedUnderLimitsOfShape.inverseImage (Discrete ι) torsionFree liftedEquiv.functor

instance liftedTorsionFreeBiproducts : HasFiniteBiproducts liftedTorsionFree.{a,b}.FullSubcategory :=
  HasFiniteBiproducts.of_hasFiniteProducts

theorem liftedTorsionFiltration : HasTorsionFiltration liftedTorsionFree.{a,b} :=
  torsionFiltrationAcrossEquivalence liftedEquiv torsionFree ambientTorsionFiltration

theorem liftedDiagram :
    ∃ (Y : liftedTorsionFree.{a,b}.FullSubcategory)
      (X Z : Labels → liftedTorsionFree.{a,b}.FullSubcategory)
      (f : ∀ i, X i ⟶ Y) (g : ∀ i, Y ⟶ Z i),
      ∀ i j, f i ≫ g j = 0 ↔ i = j := by
  obtain ⟨Y, X, Z, f, g, h⟩ := ambientDiagram
  let L : torsionFree.FullSubcategory ⥤ liftedTorsionFree.{a,b}.FullSubcategory :=
    liftedTorsionFree.{a,b}.lift (torsionFree.ι ⋙ (liftedEquiv.{a,b}).inverse)
      (fun A => torsionFree.prop_of_iso ((liftedEquiv.{a,b}).counitIso.app A.obj).symm A.property)
  have hzero {U V : torsionFree.FullSubcategory} : L.map (0 : U ⟶ V) = 0 := by
    apply liftedTorsionFree.{a,b}.ι.map_injective
    exact (liftedEquiv.{a,b}).inverse.map_zero _ _
  refine ⟨L.obj Y, L.obj ∘ X, L.obj ∘ Z, fun i => L.map (f i), fun i => L.map (g i), ?_⟩
  intro i j
  rw [← L.map_comp, ← hzero, ← h]
  constructor
  · intro he
    apply torsionFree.ι.map_injective
    apply (liftedEquiv.{a,b}).inverse.map_injective
    exact congrArg (fun p => liftedTorsionFree.{a,b}.ι.map p) he
  · exact congrArg L.map

end

end MO479600

namespace MO479600

open scoped ModuleCat.Algebra

universe a b c

theorem liftedFiniteFiltrations : HasFiniteFiltrations liftedTorsionFree.{a,b} := by
  apply finiteFiltrationsOfRank liftedTorsionFree (liftedEquiv.functor ⋙ rankFunctor)
  · exact fun X => rankFinite (liftedEquiv.functor.obj X)
  · intro X hX hz
    exact IsZero.of_full_of_faithful_of_isZero liftedEquiv.functor X
      (rankDetect (liftedEquiv.functor.obj X) hX hz)

abbrev Claim : Prop :=
  ∀ (A : Type a) [Category.{b} A] [EssentiallySmall.{c} A] [Abelian A]
    [Linear ℂ A] [∀ X Y : A, FiniteDimensional ℂ (X ⟶ Y)]
    (B : ObjectProperty A) [HasFiniteBiproducts B.FullSubcategory],
    HasFiniteFiltrations B → HasTorsionFiltration B →
    ∃ F : B.FullSubcategory ⥤ ModuleCat.{0} ℂ,
      F.Faithful ∧ (∀ X : B.FullSubcategory, FiniteDimensional ℂ (F.obj X)) ∧
        PreservesInheritedShortExactSequences F

private theorem disproofAt : ¬ Claim.{a,b,c} := by
  classical
  intro H
  letI : EssentiallySmall.{c} Lifted.{a,b} := liftedSmall
  letI (X Y : Lifted.{a,b}) : FiniteDimensional ℂ (X ⟶ Y) :=
    liftedHomFinite gradedHomFinite X Y
  obtain ⟨F, hfaith, hfinite, hexact⟩ :=
    H Lifted.{a,b} liftedTorsionFree liftedFiniteFiltrations liftedTorsionFiltration
  obtain ⟨Y, X, Z, f, g, hfg⟩ := liftedDiagram.{a,b}
  letI := hfaith
  letI := hfinite Y
  exact tooManyRanges Y X Z f g hfg F hexact

end MO479600

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_479600.main) :=
  MO479600.disproofAt
