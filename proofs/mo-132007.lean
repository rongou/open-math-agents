import OMAStatements.S_mo_132007

-- Crux. For every p : ℕ, for every pair of types M and N in arbitrary
-- universes, for every AddCommGroup structure on each of M and N, and for
-- every Coefficients p-module structure on each, if M and N are both
-- finitely presented over Coefficients p, then for every linear map
-- f : M →ₗ[Coefficients p] N, its kernel is finitely presented over
-- Coefficients p.

open MvPolynomial

universe u v w

noncomputable section

-- Over a polynomial ring, the kernel equations for a constant matrix hold coefficientwise.
private theorem matrix_fg_nested {R σ ι κ : Type*} [CommRing R] [IsNoetherianRing R]
    [Fintype ι] [Fintype κ] [DecidableEq κ] (A : Matrix ι κ R) :
    (LinearMap.ker (Matrix.toLin' (A.map (C : R →+* MvPolynomial σ R)))).FG := by
  classical
  let K := LinearMap.ker (Matrix.toLin' A)
  let L := LinearMap.ker (Matrix.toLin' (A.map (C : R →+* MvPolynomial σ R)))
  obtain ⟨s, hs⟩ := IsNoetherian.noetherian K
  let lift (x : κ → R) (i : κ) : MvPolynomial σ R := C (x i)
  let S := Submodule.span (MvPolynomial σ R) (lift '' (s : Set (κ → R)))
  suffices L = S by
    change L.FG
    rw [this]
    exact ⟨s.image lift, by simp [S]⟩
  have hlift : ∀ x : κ → R, x ∈ K → lift x ∈ S := by
    intro x hx
    rw [← hs] at hx
    refine Submodule.span_induction (fun x hx => Submodule.subset_span ⟨x, hx, rfl⟩)
      ?_ ?_ ?_ hx
    · rw [show lift 0 = 0 from funext fun i => map_zero C]
      exact S.zero_mem
    · intro x y _ _ hx hy
      simpa [lift, Pi.add_def] using S.add_mem hx hy
    · intro r x _ hx
      simpa [lift, Pi.smul_def, smul_eq_mul, C_mul] using S.smul_mem (C r) hx
  apply le_antisymm
  · intro x hx
    have hk (d : σ →₀ ℕ) : (fun i => coeff d (x i)) ∈ K := by
      change Matrix.toLin' A _ = 0
      funext i
      have hi := congrArg (fun y : ι → MvPolynomial σ R => coeff d (y i))
        (LinearMap.mem_ker.mp hx)
      simpa [Matrix.mulVec, dotProduct, coeff_sum, coeff_C_mul] using hi
    let t : Finset (σ →₀ ℕ) := Finset.univ.biUnion fun i : κ => (x i).support
    have hsum : x = ∑ d ∈ t, monomial d (1 : R) • lift (fun i => coeff d (x i)) := by
      funext i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, lift, mul_comm (monomial _ _),
        C_mul_monomial, mul_one]
      conv_lhs => rw [(x i).as_sum]
      apply Finset.sum_subset
      · exact fun d hd => Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hd⟩
      · intro d _ hd
        simp [notMem_support_iff.mp hd]
    rw [hsum]
    exact Submodule.sum_mem _ fun d _ => S.smul_mem _ (hlift _ (hk d))
  · apply Submodule.span_le.mpr
    rintro _ ⟨x, hx, rfl⟩
    have hK : x ∈ K := hs ▸ Submodule.subset_span hx
    apply LinearMap.mem_ker.mpr
    funext i
    have hi := congrFun (LinearMap.mem_ker.mp hK) i
    change (∑ j, C (A i j) * C (x j)) = 0
    simpa only [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Pi.zero_apply, map_sum,
      map_mul, map_zero] using congrArg (C : R →+* MvPolynomial σ R) hi

private theorem matrix_fg_of_ringEquiv {R S ι κ : Type*} [CommRing R] [CommRing S]
    [Fintype ι] [Fintype κ] [DecidableEq κ] (e : R ≃+* S) (A : Matrix ι κ R)
    (h : (LinearMap.ker (Matrix.toLin' (A.map e))).FG) :
    (LinearMap.ker (Matrix.toLin' A)).FG := by
  letI : RingHomSurjective e.toRingHom := ⟨e.surjective⟩
  let f : (κ → R) →ₛₗ[e.toRingHom] (κ → S) :=
    { toFun := fun x i => e (x i)
      map_add' := by intro x y; funext i; exact e.map_add _ _
      map_smul' := by intro r x; funext i; exact e.map_mul _ _ }
  have hf : Function.Injective f := fun x y hxy =>
    funext fun i => e.injective (congrFun hxy i)
  have hmap : (LinearMap.ker (Matrix.toLin' A)).map f =
      LinearMap.ker (Matrix.toLin' (A.map e)) := by
    ext y
    have hy (x : κ → R) (i : ι) :
        Matrix.toLin' (A.map e) (f x) i = e (Matrix.toLin' A x i) := by
      change (∑ j, e (A i j) * e (x j)) = e (∑ j, A i j * x j)
      simp only [map_sum, map_mul]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact LinearMap.mem_ker.mpr (funext fun i => by
        rw [hy, LinearMap.mem_ker.mp hx]; exact e.map_zero)
    · intro hY
      let x : κ → R := fun i => e.symm (y i)
      have hx : f x = y := funext fun i => e.apply_symm_apply _
      refine ⟨x, LinearMap.mem_ker.mpr (funext fun i => e.injective ?_), hx⟩
      rw [← hy, hx, LinearMap.mem_ker.mp hY]
      exact e.map_zero.symm
  exact Submodule.fg_of_fg_map_injective f hf (hmap.symm ▸ h)

-- A finite matrix uses finitely many variables. Its ring of coefficients is Noetherian.
private theorem polynomial_matrix_ker_fg {R σ ι κ : Type*} [CommRing R]
    [IsNoetherianRing R] [Fintype ι] [Fintype κ] [DecidableEq κ]
    (A : Matrix ι κ (MvPolynomial σ R)) :
    (LinearMap.ker (Matrix.toLin' A)).FG := by
  classical
  let s : Finset σ := Finset.univ.biUnion fun ij : ι × κ => (A ij.1 ij.2).vars
  have hex (i : ι) (j : κ) : ∃ q : MvPolynomial (↑s) R,
      rename ((↑) : (↑s) → σ) q = A i j := by
    apply exists_rename_eq_of_vars_subset_range _ _ Subtype.val_injective
    intro a ha
    exact ⟨⟨a, Finset.mem_biUnion.mpr ⟨(i,j), Finset.mem_univ _, ha⟩⟩, rfl⟩
  choose q hq using hex
  let e₀ := (Equiv.Set.sumCompl (s : Set σ)).symm.trans (Equiv.sumComm _ _)
  let e := (renameEquiv R e₀).trans (sumAlgEquiv R _ _)
  have he : e.toAlgHom.comp (rename ((↑) : (↑s) → σ)) =
      (IsScalarTower.toAlgHom R (MvPolynomial (↑s) R) _) := by
    apply MvPolynomial.algHom_ext
    intro j
    change sumAlgEquiv R _ _ (rename e₀ (rename ((↑) : (↑s) → σ) (X j))) = _
    rw [rename_X, rename_X]
    have hj : e₀ (j : σ) = Sum.inr j := by
      change ((Equiv.Set.sumCompl (s : Set σ)).symm (j : σ)).swap = _
      rw [Equiv.Set.sumCompl_symm_apply (s := (s : Set σ)) j]
      rfl
    rw [hj, sumAlgEquiv_X_inr]
    rfl
  have hA : A.map e.toRingEquiv = (Matrix.of q).map (C : MvPolynomial (↑s) R →+* _) := by
    apply Matrix.ext
    intro i j
    change e (A i j) = C (q i j)
    rw [← hq]
    exact DFunLike.congr_fun he (q i j)
  apply matrix_fg_of_ringEquiv e.toRingEquiv A
  rw [hA]
  exact matrix_fg_nested _


open OMA.S_mo_132007

private theorem free_ker_fg {p : ℕ} {ι κ : Type*} [Fintype ι] [Fintype κ]
    (f : (κ → Coefficients p) →ₗ[Coefficients p] (ι → Coefficients p)) :
    (LinearMap.ker f).FG := by
  classical
  rw [← Matrix.toLin'_toMatrix' f]
  exact polynomial_matrix_ker_fg _

-- Lift the map to free modules using a presentation of the codomain.
private theorem fp_ker_fg {p : ℕ} {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    [Module (Coefficients p) M] [Module (Coefficients p) N]
    [Module.FinitePresentation (Coefficients p) M]
    [Module.FinitePresentation (Coefficients p) N]
    (f : M →ₗ[Coefficients p] N) : (LinearMap.ker f).FG := by
  let R := Coefficients p
  obtain ⟨n, m, q, g, hq, he⟩ := Module.FinitePresentation.exists_fin' R N
  obtain ⟨k, a, ha⟩ := Module.Finite.exists_fin' R M
  obtain ⟨l, hl⟩ := Module.projective_lifting_property q (f.comp a) hq
  let h := l.coprod (-g)
  let e := (LinearEquiv.sumArrowLequivProdArrow (Fin k) (Fin m) R R).toLinearMap
  have heq : (LinearMap.ker (h.comp e)).map (a.comp ((LinearMap.fst R _ _).comp e)) =
      LinearMap.ker f := by
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hx' : l (e x).1 = g (e x).2 := by
        simpa [h, LinearMap.coprod_apply, add_neg_eq_zero] using LinearMap.mem_ker.mp hx
      apply LinearMap.mem_ker.mpr
      change f (a (e x).1) = 0
      rw [← show q (l (e x).1) = f (a (e x).1) from LinearMap.congr_fun hl (e x).1,
        hx']
      exact he.apply_apply_eq_zero _
    · intro hz
      obtain ⟨y, rfl⟩ := ha z
      have hly : q (l y) = 0 :=
        (LinearMap.congr_fun hl y).trans (LinearMap.mem_ker.mp hz)
      obtain ⟨w, hw⟩ := (he (l y)).mp hly
      obtain ⟨x, hx⟩ := (LinearEquiv.sumArrowLequivProdArrow (Fin k) (Fin m) R R).surjective (y, w)
      change e x = (y, w) at hx
      exact ⟨x, LinearMap.mem_ker.mpr (by
        change h (e x) = 0
        simp [hx, h, hw]), by change a (e x).1 = a y; rw [hx]⟩
  rw [← heq]
  exact (free_ker_fg (h.comp e)).map _

private theorem fp_ker {p : ℕ} {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    [Module (Coefficients p) M] [Module (Coefficients p) N]
    [Module.FinitePresentation (Coefficients p) M]
    [Module.FinitePresentation (Coefficients p) N]
    (f : M →ₗ[Coefficients p] N) : Module.FinitePresentation (Coefficients p) (LinearMap.ker f) := by
  letI := Module.Finite.of_fg (fp_ker_fg f)
  obtain ⟨n, q, hq⟩ := Module.Finite.exists_fin' (Coefficients p) (LinearMap.ker f)
  have h := fp_ker_fg ((LinearMap.ker f).subtype.comp q)
  have hq' : (LinearMap.ker q).FG := by
    simpa only [LinearMap.ker_comp, Submodule.ker_subtype, Submodule.comap_bot] using h
  exact Module.finitePresentation_of_free_of_surjective (R := Coefficients p)
    (M := Fin n → Coefficients p) (N := ↥(LinearMap.ker f)) q hq hq'

end


open CategoryTheory CategoryTheory.Limits OMA.S_mo_132007

open scoped DirectSum



noncomputable section

variable {p : ℕ} [Fact p.Prime]

private abbrev lin {M N : FPComodule.{u} p} (f : M ⟶ N) :
    M.carrier →ₗ[Coefficients p] N.carrier := f.val

private theorem hom_ext {M N : FPComodule.{u} p} {f g : M ⟶ N}
    (h : ∀ x, lin f x = lin g x) : f = g :=
  Subtype.ext (LinearMap.ext h)

private def homSubgroup (M N : FPComodule.{u} p) :
    AddSubgroup (M.carrier →ₗ[Coefficients p] N.carrier) where
  carrier := {f | (∀ i m, m ∈ M.gradedPiece i → f m ∈ N.gradedPiece i) ∧
    (∀ m a, N.coaction (f m) a = f (M.coaction m a))}
  zero_mem' := ⟨fun i _ _ => (N.gradedPiece i).zero_mem, by simp⟩
  add_mem' := by
    rintro f g ⟨hf, hf'⟩ ⟨hg, hg'⟩
    exact ⟨fun i m hm => (N.gradedPiece i).add_mem (hf i m hm) (hg i m hm),
      by intro m a; simp [hf', hg']⟩
  neg_mem' := by
    rintro f ⟨hf, hf'⟩
    exact ⟨fun i m hm => (N.gradedPiece i).neg_mem (hf i m hm),
      by intro m a; simp [hf']⟩

local instance : Preadditive (FPComodule.{u} p) where
  homGroup M N := inferInstanceAs (AddCommGroup (homSubgroup M N))
  add_comp := by intro M N P f g h; apply hom_ext; intro x; exact map_add (lin h) _ _
  comp_add := by intro M N P f g h; apply hom_ext; intro x; rfl

private def forgetModule : FPComodule.{u} p ⥤ ModuleCat.{u} (Coefficients p) where
  obj M := ModuleCat.of _ M.carrier
  map f := ModuleCat.ofHom (lin f)
  map_id _ := rfl
  map_comp _ _ := rfl

local instance : (forgetModule.{u} (p := p)).Additive where
  map_add := by intros; rfl

private def decomp (M : FPComodule.{u} p) : M.carrier ≃+ (⨁ i, ↥(M.gradedPiece i)) :=
  letI := M.internal.chooseDecomposition
  DirectSum.decomposeAddEquiv _

private theorem decomp_of {M : FPComodule.{u} p} {i : ℤ} (x : M.gradedPiece i) :
    decomp M (x : M.carrier) = DirectSum.of (fun i => ↥(M.gradedPiece i)) i x :=
  letI := M.internal.chooseDecomposition
  DirectSum.decompose_coe _ x

private def pieceMap {M N : FPComodule.{u} p} (f : M ⟶ N) (i : ℤ) :
    M.gradedPiece i →+ N.gradedPiece i :=
  ((lin f).toAddMonoidHom.comp (M.gradedPiece i).subtype).codRestrict _
    (fun m => f.property.1 i m m.property)

private theorem decomp_comm {M N : FPComodule.{u} p} (f : M ⟶ N) (x : M.carrier) :
    decomp N (lin f x) = DirectSum.map (pieceMap f) (decomp M x) := by
  letI := M.internal.chooseDecomposition
  induction x using DirectSum.Decomposition.inductionOn (ℳ := M.gradedPiece) with
  | zero => simp
  | homogeneous x =>
    rw [decomp_of x, DirectSum.map_of]
    exact decomp_of (pieceMap f _ x)
  | add x y hx hy => simp only [map_add, hx, hy]

private theorem graded_inverse {M N : FPComodule.{u} p} (f : M ⟶ N)
    (hf : Function.Injective (lin f)) {i : ℤ} {x : M.carrier}
    (hx : lin f x ∈ N.gradedPiece i) : x ∈ M.gradedPiece i := by
  have h := congrArg (fun d : ⨁ j, ↥(N.gradedPiece j) => d i) (decomp_comm f x)
  rw [decomp_of (⟨lin f x, hx⟩ : N.gradedPiece i), DirectSum.of_eq_same,
    DirectSum.map_apply] at h
  have h' := hf (congrArg Subtype.val h)
  exact h' ▸ (decomp M x i).property

private def inverseHom {M N : FPComodule.{u} p} (f : M ⟶ N)
    (hf : Function.Bijective (lin f)) : N ⟶ M := by
  let e := LinearEquiv.ofBijective (lin f) hf
  refine ⟨e.symm.toLinearMap, ?_, ?_⟩
  · intro i x hx
    apply graded_inverse f hf.1
    change e (e.symm x) ∈ _
    simpa using hx
  · intro x a
    apply hf.1
    rw [← f.property.2]
    change N.coaction (e (e.symm x)) a = e (e.symm (N.coaction x a))
    rw [e.apply_symm_apply, e.apply_symm_apply]

local instance : (forgetModule.{u} (p := p)).ReflectsIsomorphisms where
  reflects {M N} f := by
    intro h
    have hf : Function.Bijective (lin f) :=
      (ConcreteCategory.isIso_iff_bijective ((forgetModule (p := p)).map f)).mp h
    let e := LinearEquiv.ofBijective (lin f) hf
    exact ⟨⟨inverseHom f hf, hom_ext e.symm_apply_apply, hom_ext e.apply_symm_apply⟩⟩

private def expansionMap {M N : Type*} [AddCommGroup M] [AddCommGroup N] (f : M →+ N) :
    (Monomial →₀ M) →+ (Monomial →₀ N) :=
  Finsupp.mapRange.addMonoidHom f

private theorem sum_expansionMap {R M N : Type*} [CommRing R] [AddCommGroup M]
    [AddCommGroup N] [Module R M] [Module R N] (f : M →ₗ[R] N) (x : Monomial →₀ M)
    (r : Monomial → R) :
    (expansionMap f.toAddMonoidHom x).sum (fun a n => r a • n) =
      f (x.sum fun a m => r a • m) := by
  change (Finsupp.mapRange f f.map_zero x).sum (fun a n => r a • n) = _
  calc
    _ = x.sum (fun a m => r a • f m) :=
      Finsupp.sum_mapRange_index (h := fun a n => r a • n) (fun a => smul_zero (r a))
    _ = _ := by simp [map_finsuppSum]

private theorem expansionMap_mul {R M N : Type*} [CommRing R] [AddCommGroup M]
    [AddCommGroup N] [Module R M] [Module R N] (f : M →ₗ[R] N) (r : MvPolynomial ℕ R)
    (x : Monomial →₀ M) :
    expansionMap f.toAddMonoidHom (multiplyExpansion r x) =
      multiplyExpansion r (expansionMap f.toAddMonoidHom x) := by
  classical
  unfold multiplyExpansion
  simp only [map_finsuppSum]
  congr 1
  funext a b
  change x.sum (fun c m => Finsupp.mapRange f f.map_zero (Finsupp.single (a + c) (b • m))) =
    (Finsupp.mapRange f f.map_zero x).sum (fun c n => Finsupp.single (a + c) (b • n))
  rw [Finsupp.sum_mapRange_index (h := fun c n => Finsupp.single (a + c) (b • n))
    (fun c => by simp)]
  simp only [Finsupp.mapRange_single, map_smul]

private def descendAdd {R M N : Type*} [Ring R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] (K : Submodule R M) (f : M →+ N) (hf : ∀ x ∈ K, f x = 0) :
    (M ⧸ K) →+ N where
  toFun := fun x => Quotient.liftOn' x f fun a b h =>
    sub_eq_zero.mp (by rw [← map_sub]; exact hf _ (K.quotientRel_def.mp h))
  map_zero' := f.map_zero
  map_add' := fun x y => by
    obtain ⟨x, rfl⟩ := K.mkQ_surjective x
    obtain ⟨y, rfl⟩ := K.mkQ_surjective y
    rw [← map_add]
    exact f.map_add x y

private theorem sum_comm {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (A : ℤ → AddSubgroup G) (B : ℤ → AddSubgroup H) (f : G →+ H)
    (g : ∀ i, A i →+ B i) (hg : ∀ i (x : A i), (g i x : H) = f x)
    (v : ⨁ i, ↥(A i)) :
    DirectSum.coeAddMonoidHom B (DirectSum.map g v) = f (DirectSum.coeAddMonoidHom A v) := by
  suffices (DirectSum.coeAddMonoidHom B).comp (DirectSum.map g) =
      f.comp (DirectSum.coeAddMonoidHom A) from DFunLike.congr_fun this v
  apply DirectSum.addHom_ext
  intro i x
  simp [DirectSum.map_of, hg]

private theorem internal_of_lift {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (A : ℤ → AddSubgroup G) (B : ℤ → AddSubgroup H)
    (f : G →+ H) (hf : Function.Injective f)
    (g : ∀ i, A i →+ B i) (hg : ∀ i (x : A i), (g i x : H) = f x)
    (hB : DirectSum.IsInternal B) (d : G → ⨁ i, ↥(A i))
    (hd : ∀ x, DirectSum.coeAddMonoidHom B (DirectSum.map g (d x)) = f x) :
    DirectSum.IsInternal A := by
  have hcomm := sum_comm A B f g hg
  constructor
  · intro x y h
    apply (DirectSum.map_injective g).mpr
    · intro i a b hab
      exact Subtype.ext (hf (by simpa only [hg] using congrArg Subtype.val hab))
    · exact hB.1 ((hcomm x).trans ((congrArg f h).trans (hcomm y).symm))
  · intro x
    exact ⟨d x, hf ((hcomm _).symm.trans (hd x))⟩


private abbrev kerPiece {M N : FPComodule.{u} p} (f : M ⟶ N) (i : ℤ) :
    AddSubgroup (LinearMap.ker (lin f)) :=
  (M.gradedPiece i).comap (LinearMap.ker (lin f)).subtype.toAddMonoidHom

private theorem ker_internal {M N : FPComodule.{u} p} (f : M ⟶ N) :
    DirectSum.IsInternal (kerPiece f) := by
  classical
  let K := LinearMap.ker (lin f)
  let g (i : ℤ) : kerPiece f i →+ M.gradedPiece i :=
    (K.subtype.toAddMonoidHom.comp (kerPiece f i).subtype).codRestrict _ (fun x => x.property)
  have hh (x : K) (i : ℤ) : (decomp M x i : M.carrier) ∈ K := by
    have h := decomp_comm f (x : M.carrier)
    rw [LinearMap.mem_ker.mp x.property, map_zero] at h
    have hi := congrArg (fun d : ⨁ j, ↥(N.gradedPiece j) => (d i : N.carrier)) h
    dsimp only at hi
    rw [DFinsupp.zero_apply, DirectSum.map_apply] at hi
    change (0 : N.carrier) = lin f (decomp M x i) at hi
    exact LinearMap.mem_ker.mpr hi.symm
  let d (x : K) : ⨁ i, ↥(kerPiece f i) :=
    DFinsupp.mk (decomp M x).support
      (fun i => ⟨⟨decomp M x i, hh x i⟩, (decomp M x i).property⟩)
  apply internal_of_lift (kerPiece f) M.gradedPiece K.subtype.toAddMonoidHom
    K.injective_subtype g (fun _ _ => rfl) M.internal d
  intro x
  have hm : DirectSum.map g (d x) = decomp M x := by
    apply DFinsupp.ext
    intro i
    rw [DirectSum.map_apply]
    by_cases hi : i ∈ (decomp M x).support
    · rw [show d x i = _ from DFinsupp.mk_of_mem hi]
      rfl
    · rw [show d x i = 0 from DFinsupp.mk_of_notMem hi, map_zero, DFinsupp.notMem_support_iff.mp hi]
  rw [hm]
  exact (decomp M).symm_apply_apply x

private theorem ker_coeff {M N : FPComodule.{u} p} (f : M ⟶ N)
    (x : LinearMap.ker (lin f)) (a : Monomial) :
    M.coaction x a ∈ LinearMap.ker (lin f) := by
  rw [LinearMap.mem_ker, ← f.property.2, LinearMap.mem_ker.mp x.property, map_zero]
  rfl

private def kerExpansion {M N : FPComodule.{u} p} (f : M ⟶ N)
    (x : LinearMap.ker (lin f)) : Monomial →₀ LinearMap.ker (lin f) :=
  Finsupp.onFinset (M.coaction x).support (fun a => ⟨M.coaction x a, ker_coeff f x a⟩)
    (fun a ha => Finsupp.mem_support_iff.mpr (fun hz => ha (Subtype.ext hz)))

private def kerCoaction {M N : FPComodule.{u} p} (f : M ⟶ N) :
    LinearMap.ker (lin f) →+ (Monomial →₀ LinearMap.ker (lin f)) where
  toFun := kerExpansion f
  map_zero' := by
    apply Finsupp.ext
    intro a
    apply Subtype.ext
    change M.coaction 0 a = 0
    simp
  map_add' x y := by
    apply Finsupp.ext
    intro a
    apply Subtype.ext
    change M.coaction ((x : M.carrier) + (y : M.carrier)) a = _
    simp [kerExpansion, Finsupp.add_apply]

private theorem kerCoaction_map {M N : FPComodule.{u} p} (f : M ⟶ N)
    (x : ↥(LinearMap.ker (lin f))) :
    expansionMap (M := ↥(LinearMap.ker (lin f))) (N := M.carrier)
      (LinearMap.ker (lin f)).subtype.toAddMonoidHom (kerCoaction f x) = M.coaction x := by
  apply Finsupp.ext
  intro a
  rfl

private def kerObject {M N : FPComodule.{u} p} (f : M ⟶ N)
    (hfp : Module.FinitePresentation (Coefficients p) (LinearMap.ker (lin f))) :
    FPComodule.{u} p where
  carrier := LinearMap.ker (lin f)
  gradedPiece := kerPiece f
  internal := ker_internal f
  graded_smul := fun i j r x hr hx => M.graded_smul i j r x hr hx
  finitePresentation := hfp
  coaction := kerCoaction f
  scalar := by
    intro r x
    let K := LinearMap.ker (lin f)
    let q : ↥K →ₗ[Coefficients p] M.carrier := K.subtype
    apply Finsupp.ext
    intro a
    apply Subtype.ext
    change expansionMap (M := ↥K) (N := M.carrier) q.toAddMonoidHom
        (kerCoaction f (r • x)) a =
      expansionMap (M := ↥K) (N := M.carrier) q.toAddMonoidHom
        (multiplyExpansion (M := ↥K) (rightUnit p r) (kerCoaction f x)) a
    rw [kerCoaction_map f (r • x), expansionMap_mul (M := ↥K) q (rightUnit p r) (kerCoaction f x),
      kerCoaction_map f x]
    exact congrArg (fun z : Monomial →₀ M.carrier => z a) (M.scalar r x)
  graded_coaction := fun j x b hx => M.graded_coaction j x b hx
  counit := fun x => Subtype.ext (M.counit x)
  coassoc := by
    intro x a b
    let K := LinearMap.ker (lin f)
    let q : ↥K →ₗ[Coefficients p] M.carrier := K.subtype
    let r (c : Monomial) := (coproduct p (MvPolynomial.monomial c 1)).coeff
      (a.embDomain ⟨Sum.inl, Sum.inl_injective⟩ + b.embDomain ⟨Sum.inr, Sum.inr_injective⟩)
    apply Subtype.ext
    change M.coaction (M.coaction x b) a = q ((kerCoaction f x).sum fun c y => r c • y)
    rw [← sum_expansionMap (M := ↥K) q (kerCoaction f x) r, kerCoaction_map f x]
    exact M.coassoc x a b

private def kerIncl {M N : FPComodule.{u} p} (f : M ⟶ N)
    (hfp : Module.FinitePresentation (Coefficients p) (LinearMap.ker (lin f))) :
    kerObject f hfp ⟶ M :=
  ⟨(LinearMap.ker (lin f)).subtype, ⟨fun _ _ h => h, fun _ _ => rfl⟩⟩

private def kerFork {M N : FPComodule.{u} p} (f : M ⟶ N)
    (hfp : Module.FinitePresentation (Coefficients p) (LinearMap.ker (lin f))) :
    KernelFork f :=
  KernelFork.ofι (kerIncl f hfp) (hom_ext fun x => LinearMap.mem_ker.mp x.property)

private def ker_isLimit {M N : FPComodule.{u} p} (f : M ⟶ N)
    (hfp : Module.FinitePresentation (Coefficients p) (LinearMap.ker (lin f))) :
    IsLimit (kerFork f hfp) := by
  let lift (s : KernelFork f) : s.pt ⟶ (kerFork f hfp).pt := by
    refine ⟨(lin s.ι).codRestrict (LinearMap.ker (lin f)) ?_, ?_, ?_⟩
    · intro x
      exact LinearMap.mem_ker.mpr (congrArg (fun g => lin g x) (KernelFork.condition s))
    · exact fun i x hx => s.ι.property.1 i x hx
    · exact fun x a => Subtype.ext (s.ι.property.2 x a)
  refine Fork.IsLimit.mk _ lift (fun _ => hom_ext fun _ => rfl) ?_
  intro s g hg
  exact hom_ext fun x => Subtype.ext (congrArg (fun f => lin f x) hg)

private theorem ker_preserves {M N : FPComodule.{u} p} (f : M ⟶ N)
    (hfp : Module.FinitePresentation (Coefficients p) (LinearMap.ker (lin f))) :
    PreservesLimit (parallelPair f 0) (forgetModule.{u} (p := p)) :=
  preservesLimit_of_preserves_limit_cone (ker_isLimit f hfp)
    ((KernelFork.isLimitMapConeEquiv (kerFork f hfp) forgetModule).symm
      (ModuleCat.kernelIsLimit (forgetModule.map f)))


private abbrev quoMap {M N : FPComodule.{u} p} (f : M ⟶ N) :=
  (LinearMap.range (lin f)).mkQ

private def quoPiece {M N : FPComodule.{u} p} (f : M ⟶ N) (i : ℤ) :
    AddSubgroup (N.carrier ⧸ LinearMap.range (lin f)) :=
  (N.gradedPiece i).map (quoMap f).toAddMonoidHom

private theorem quo_internal {M N : FPComodule.{u} p} (f : M ⟶ N) :
    DirectSum.IsInternal (quoPiece f) := by
  let q := quoMap f
  let g (i : ℤ) : N.gradedPiece i →+ quoPiece f i :=
    (q.toAddMonoidHom.comp (N.gradedPiece i).subtype).codRestrict _
      (fun x => ⟨x, x.property, rfl⟩)
  have hg (i : ℤ) : Function.Surjective (g i) := by
    rintro ⟨_, y, hy, rfl⟩
    exact ⟨⟨y, hy⟩, rfl⟩
  let G := DirectSum.map g
  have hG := (DirectSum.map_surjective g).mpr hg
  have hcomm := sum_comm N.gradedPiece (quoPiece f) q.toAddMonoidHom g (fun _ _ => rfl)
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro v hv
    obtain ⟨w, rfl⟩ := hG v
    change DirectSum.coeAddMonoidHom (quoPiece f) (G w) = 0 at hv
    rw [show G = DirectSum.map g from rfl, hcomm w] at hv
    change q (DirectSum.coeAddMonoidHom N.gradedPiece w) = 0 at hv
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hv
    obtain ⟨x, hx⟩ := hv
    have hw : w = decomp N (lin f x) := N.internal.1 (hx.symm.trans ((decomp N).symm_apply_apply _).symm)
    rw [hw, decomp_comm f]
    apply DFinsupp.ext
    intro i
    rw [DirectSum.map_apply, DirectSum.map_apply, DFinsupp.zero_apply]
    apply Subtype.ext
    exact Submodule.Quotient.mk_eq_zero _ |>.mpr ⟨decomp M x i, rfl⟩
  · intro z
    obtain ⟨y, rfl⟩ := (LinearMap.range (lin f)).mkQ_surjective z
    refine ⟨G (decomp N y), ?_⟩
    change DirectSum.coeAddMonoidHom (quoPiece f) (DirectSum.map g (decomp N y)) = _
    rw [hcomm]
    exact congrArg q ((decomp N).symm_apply_apply y)

private def quoCoaction {M N : FPComodule.{u} p} (f : M ⟶ N) :
    (N.carrier ⧸ LinearMap.range (lin f)) →+ (Monomial →₀ (N.carrier ⧸ LinearMap.range (lin f))) :=
  descendAdd (LinearMap.range (lin f))
    ((expansionMap (quoMap f).toAddMonoidHom).comp N.coaction) (by
      rintro _ ⟨x, rfl⟩
      ext a
      change quoMap f (N.coaction (lin f x) a) = 0
      rw [f.property.2]
      exact Submodule.Quotient.mk_eq_zero _ |>.mpr ⟨_, rfl⟩)

private theorem quoCoaction_apply {M N : FPComodule.{u} p} (f : M ⟶ N) (x : N.carrier) :
    quoCoaction f (quoMap f x) = expansionMap (quoMap f).toAddMonoidHom (N.coaction x) := rfl

private def quoObject {M N : FPComodule.{u} p} (f : M ⟶ N) : FPComodule.{u} p where
  carrier := N.carrier ⧸ LinearMap.range (lin f)
  gradedPiece := quoPiece f
  internal := quo_internal f
  graded_smul := by
    rintro i j r _ hr ⟨x, hx, rfl⟩
    exact ⟨r • x, N.graded_smul i j r x hr hx, map_smul (quoMap f) r x⟩
  finitePresentation := by
    letI := M.finitePresentation
    letI := N.finitePresentation
    exact Module.finitePresentation_of_surjective (quoMap f) (LinearMap.range (lin f)).mkQ_surjective
      (by rw [Submodule.ker_mkQ]; exact Submodule.fg_range (lin f))
  coaction := quoCoaction f
  scalar := by
    intro r z
    obtain ⟨x, rfl⟩ := (LinearMap.range (lin f)).mkQ_surjective z
    rw [← map_smul, quoCoaction_apply, quoCoaction_apply, N.scalar, expansionMap_mul]
  graded_coaction := by
    rintro j _ b ⟨x, hx, rfl⟩
    exact ⟨N.coaction x b, N.graded_coaction j x b hx, rfl⟩
  counit := by
    intro z
    obtain ⟨x, rfl⟩ := (LinearMap.range (lin f)).mkQ_surjective z
    exact congrArg (quoMap f) (N.counit x)
  coassoc := by
    intro z a b
    obtain ⟨x, rfl⟩ := (LinearMap.range (lin f)).mkQ_surjective z
    let r (c : Monomial) := (coproduct p (MvPolynomial.monomial c 1)).coeff
      (a.embDomain ⟨Sum.inl, Sum.inl_injective⟩ + b.embDomain ⟨Sum.inr, Sum.inr_injective⟩)
    change quoMap f (N.coaction (N.coaction x b) a) =
      (quoCoaction f (quoMap f x)).sum (fun c y => r c • y)
    rw [quoCoaction_apply, sum_expansionMap (quoMap f) (N.coaction x) r]
    exact congrArg (quoMap f) (N.coassoc x a b)

private def quoProj {M N : FPComodule.{u} p} (f : M ⟶ N) : N ⟶ quoObject f :=
  ⟨quoMap f, ⟨fun _ x hx => ⟨x, hx, rfl⟩, fun _ _ => rfl⟩⟩

private def quoFork {M N : FPComodule.{u} p} (f : M ⟶ N) : CokernelCofork f :=
  CokernelCofork.ofπ (quoProj f)
    (hom_ext fun x => Submodule.Quotient.mk_eq_zero _ |>.mpr ⟨x, rfl⟩)

private def quo_isColimit {M N : FPComodule.{u} p} (f : M ⟶ N) :
    IsColimit (quoFork f) := by
  let desc (s : CokernelCofork f) : (quoFork f).pt ⟶ s.pt := by
    have h : LinearMap.range (lin f) ≤ LinearMap.ker (lin s.π) := by
      rintro _ ⟨x, rfl⟩
      exact LinearMap.mem_ker.mpr (congrArg (fun g => lin g x) (CokernelCofork.condition s))
    refine ⟨(LinearMap.range (lin f)).liftQ (lin s.π) h, ?_, ?_⟩
    · rintro i _ ⟨x, hx, rfl⟩
      exact s.π.property.1 i x hx
    · intro z a
      obtain ⟨x, rfl⟩ := (LinearMap.range (lin f)).mkQ_surjective z
      exact s.π.property.2 x a
  refine Cofork.IsColimit.mk _ desc (fun _ => hom_ext fun _ => rfl) ?_
  intro s g hg
  apply hom_ext
  intro z
  obtain ⟨x, rfl⟩ := (LinearMap.range (lin f)).mkQ_surjective z
  exact congrArg (fun f => lin f x) hg

private theorem quo_preserves {M N : FPComodule.{u} p} (f : M ⟶ N) :
    PreservesColimit (parallelPair f 0) (forgetModule.{u} (p := p)) :=
  preservesColimit_of_preserves_colimit_cocone (quo_isColimit f)
    ((CokernelCofork.isColimitMapCoconeEquiv (quoFork f) forgetModule).symm
      (ModuleCat.cokernelIsColimit (forgetModule.map f)))


private abbrev prodPiece (M N : FPComodule.{u} p) (i : ℤ) :=
  (M.gradedPiece i).prod (N.gradedPiece i)

private theorem prod_internal (M N : FPComodule.{u} p) :
    DirectSum.IsInternal (prodPiece M N) := by
  let g₁ (i : ℤ) : prodPiece M N i →+ M.gradedPiece i :=
    ((AddMonoidHom.fst _ _).comp (prodPiece M N i).subtype).codRestrict _
      (fun x => x.property.1)
  let g₂ (i : ℤ) : prodPiece M N i →+ N.gradedPiece i :=
    ((AddMonoidHom.snd _ _).comp (prodPiece M N i).subtype).codRestrict _
      (fun x => x.property.2)
  have h₁ := sum_comm (prodPiece M N) M.gradedPiece (AddMonoidHom.fst _ _) g₁
    (fun _ _ => rfl)
  have h₂ := sum_comm (prodPiece M N) N.gradedPiece (AddMonoidHom.snd _ _) g₂
    (fun _ _ => rfl)
  constructor
  · intro x y hxy
    have h₁' : DirectSum.map g₁ x = DirectSum.map g₁ y :=
      M.internal.1 ((h₁ x).trans ((congrArg Prod.fst hxy).trans (h₁ y).symm))
    have h₂' : DirectSum.map g₂ x = DirectSum.map g₂ y :=
      N.internal.1 ((h₂ x).trans ((congrArg Prod.snd hxy).trans (h₂ y).symm))
    apply DFinsupp.ext
    intro i
    apply Subtype.ext
    apply Prod.ext
    · exact congrArg (fun z : ⨁ j, ↥(M.gradedPiece j) => (z i : M.carrier)) h₁'
    · exact congrArg (fun z : ⨁ j, ↥(N.gradedPiece j) => (z i : N.carrier)) h₂'
  · rintro ⟨x,y⟩
    let f₁ (i : ℤ) : M.gradedPiece i →+ prodPiece M N i :=
      ((AddMonoidHom.inl _ _).comp (M.gradedPiece i).subtype).codRestrict _
        (fun z => ⟨z.property, (N.gradedPiece i).zero_mem⟩)
    let f₂ (i : ℤ) : N.gradedPiece i →+ prodPiece M N i :=
      ((AddMonoidHom.inr _ _).comp (N.gradedPiece i).subtype).codRestrict _
        (fun z => ⟨(M.gradedPiece i).zero_mem, z.property⟩)
    refine ⟨DirectSum.map f₁ (decomp M x) + DirectSum.map f₂ (decomp N y), ?_⟩
    rw [map_add, sum_comm M.gradedPiece _ (AddMonoidHom.inl _ _) f₁ (fun _ _ => rfl),
      sum_comm N.gradedPiece _ (AddMonoidHom.inr _ _) f₂ (fun _ _ => rfl)]
    change AddMonoidHom.inl _ _ ((decomp M).symm (decomp M x)) +
      AddMonoidHom.inr _ _ ((decomp N).symm (decomp N y)) = _
    simp

private def prodCoaction (M N : FPComodule.{u} p) :
    M.carrier × N.carrier →+ (Monomial →₀ (M.carrier × N.carrier)) :=
  ((expansionMap (AddMonoidHom.inl _ _)).comp M.coaction).coprod
    ((expansionMap (AddMonoidHom.inr _ _)).comp N.coaction)

private theorem prodCoaction_apply (M N : FPComodule.{u} p)
    (x : M.carrier × N.carrier) (a : Monomial) :
    prodCoaction M N x a = (M.coaction x.1 a, N.coaction x.2 a) := by
  change ((M.coaction x.1 a, 0) + (0, N.coaction x.2 a)) = _
  simp

private def prodObject (M N : FPComodule.{u} p) : FPComodule.{u} p where
  carrier := M.carrier × N.carrier
  gradedPiece := prodPiece M N
  internal := prod_internal M N
  graded_smul := fun i j r x hr hx =>
    ⟨M.graded_smul i j r x.1 hr hx.1, N.graded_smul i j r x.2 hr hx.2⟩
  finitePresentation := by
    letI := M.finitePresentation
    letI := N.finitePresentation
    infer_instance
  coaction := prodCoaction M N
  scalar := by
    intro r x
    let q₁ := LinearMap.fst (Coefficients p) M.carrier N.carrier
    let q₂ := LinearMap.snd (Coefficients p) M.carrier N.carrier
    have h₁ (x : M.carrier × N.carrier) :
        expansionMap q₁.toAddMonoidHom (prodCoaction M N x) = M.coaction x.1 :=
      Finsupp.ext fun a => congrArg Prod.fst (prodCoaction_apply M N x a)
    have h₂ (x : M.carrier × N.carrier) :
        expansionMap q₂.toAddMonoidHom (prodCoaction M N x) = N.coaction x.2 :=
      Finsupp.ext fun a => congrArg Prod.snd (prodCoaction_apply M N x a)
    apply Finsupp.ext
    intro a
    apply Prod.ext
    · change expansionMap q₁.toAddMonoidHom (prodCoaction M N (r • x)) a =
        expansionMap q₁.toAddMonoidHom (multiplyExpansion (rightUnit p r) (prodCoaction M N x)) a
      rw [h₁, expansionMap_mul, h₁]
      exact congrArg (fun z : Monomial →₀ M.carrier => z a) (M.scalar r x.1)
    · change expansionMap q₂.toAddMonoidHom (prodCoaction M N (r • x)) a =
        expansionMap q₂.toAddMonoidHom (multiplyExpansion (rightUnit p r) (prodCoaction M N x)) a
      rw [h₂, expansionMap_mul, h₂]
      exact congrArg (fun z : Monomial →₀ N.carrier => z a) (N.scalar r x.2)
  graded_coaction := by
    intro i x a hx
    change prodCoaction M N x a ∈ prodPiece M N _
    rw [prodCoaction_apply]
    exact ⟨M.graded_coaction i x.1 a hx.1, N.graded_coaction i x.2 a hx.2⟩
  counit := by
    intro x
    rw [prodCoaction_apply, M.counit, N.counit]
  coassoc := by
    intro x a b
    let r (c : Monomial) := (coproduct p (MvPolynomial.monomial c 1)).coeff
      (a.embDomain ⟨Sum.inl, Sum.inl_injective⟩ + b.embDomain ⟨Sum.inr, Sum.inr_injective⟩)
    change prodCoaction M N (prodCoaction M N x b) a =
      (prodCoaction M N x).sum (fun c y => r c • y)
    rw [prodCoaction_apply, prodCoaction_apply]
    apply Prod.ext
    · let q := LinearMap.fst (Coefficients p) M.carrier N.carrier
      have h : expansionMap q.toAddMonoidHom (prodCoaction M N x) = M.coaction x.1 :=
        Finsupp.ext fun a => congrArg Prod.fst (prodCoaction_apply M N x a)
      change M.coaction (M.coaction x.1 b) a = q ((prodCoaction M N x).sum (fun c y => r c • y))
      rw [← sum_expansionMap q (prodCoaction M N x) r, h]
      exact M.coassoc x.1 a b
    · let q := LinearMap.snd (Coefficients p) M.carrier N.carrier
      have h : expansionMap q.toAddMonoidHom (prodCoaction M N x) = N.coaction x.2 :=
        Finsupp.ext fun a => congrArg Prod.snd (prodCoaction_apply M N x a)
      change N.coaction (N.coaction x.2 b) a = q ((prodCoaction M N x).sum (fun c y => r c • y))
      rw [← sum_expansionMap q (prodCoaction M N x) r, h]
      exact N.coassoc x.2 a b

private def prodFst (M N : FPComodule.{u} p) : prodObject M N ⟶ M :=
  ⟨LinearMap.fst _ _ _, ⟨fun _ _ h => h.1,
    fun x a => (congrArg Prod.fst (prodCoaction_apply M N x a)).symm⟩⟩

private def prodSnd (M N : FPComodule.{u} p) : prodObject M N ⟶ N :=
  ⟨LinearMap.snd _ _ _, ⟨fun _ _ h => h.2,
    fun x a => (congrArg Prod.snd (prodCoaction_apply M N x a)).symm⟩⟩

private def prod_isLimit (M N : FPComodule.{u} p) :
    IsLimit (BinaryFan.mk (prodFst M N) (prodSnd M N)) := by
  let lift (s : BinaryFan M N) : s.pt ⟶ prodObject M N := by
    refine ⟨(lin s.fst).prod (lin s.snd), ⟨fun i x hx =>
      ⟨s.fst.property.1 i x hx, s.snd.property.1 i x hx⟩, ?_⟩⟩
    intro x a
    change prodCoaction M N (lin s.fst x, lin s.snd x) a = _
    rw [prodCoaction_apply]
    exact Prod.ext (s.fst.property.2 x a) (s.snd.property.2 x a)
  refine BinaryFan.isLimitMk lift (fun _ => hom_ext fun _ => rfl)
    (fun _ => hom_ext fun _ => rfl) ?_
  intro s g h₁ h₂
  exact hom_ext fun x =>
    Prod.ext (congrArg (fun h => lin h x) h₁) (congrArg (fun h => lin h x) h₂)

private def zeroObject : FPComodule.{u} p where
  carrier := PUnit.{u + 1}
  gradedPiece := fun _ => ⊤
  internal := by
    constructor
    · intro x y _
      apply DFinsupp.ext
      intro _
      exact Subsingleton.elim _ _
    · intro x
      let z := DFinsupp.mk (β := fun _ : ℤ => ↥(⊤ : AddSubgroup PUnit.{u + 1}))
        ∅ (fun _ => ⟨PUnit.unit, trivial⟩)
      exact ⟨z, Subsingleton.elim _ _⟩
  graded_smul := by intros; trivial
  finitePresentation := inferInstance
  coaction := 0
  scalar := by intros; exact Finsupp.ext fun _ => Subsingleton.elim _ _
  graded_coaction := by intros; trivial
  counit := by intros; exact Subsingleton.elim _ _
  coassoc := by intros; exact Subsingleton.elim _ _

private theorem zero_isZero : IsZero (zeroObject.{u} (p := p)) where
  unique_to X := ⟨⟨⟨0⟩, fun f => hom_ext fun x => by
    haveI : Subsingleton (zeroObject.{u} (p := p)).carrier := inferInstanceAs (Subsingleton PUnit)
    have hx : x = 0 := Subsingleton.elim _ _
    rw [hx, map_zero, map_zero]⟩⟩
  unique_from X := ⟨⟨⟨0⟩, fun f => hom_ext fun x => by
    haveI : Subsingleton (zeroObject.{u} (p := p)).carrier := inferInstanceAs (Subsingleton PUnit)
    exact Subsingleton.elim _ _⟩⟩

private theorem finite_products : HasFiniteProducts (FPComodule.{u} p) := by
  letI : HasZeroObject (FPComodule.{u} p) := ⟨⟨zeroObject, zero_isZero⟩⟩
  letI {M N : FPComodule.{u} p} : HasLimit (pair M N) :=
    HasLimit.mk ⟨_, prod_isLimit M N⟩
  letI := hasBinaryProducts_of_hasLimit_pair (C := FPComodule.{u} p)
  exact hasFiniteProducts_of_has_binary_and_terminal


-- The forgetful functor carries the comparison to an isomorphism of modules.
private def abelianFP : Abelian (FPComodule.{u} p) := by
  letI : HasKernels (FPComodule.{u} p) := ⟨fun {M N} f => by
    letI := M.finitePresentation
    letI := N.finitePresentation
    exact HasLimit.mk ⟨_, ker_isLimit f (fp_ker (lin f))⟩⟩
  letI : HasCokernels (FPComodule.{u} p) := ⟨fun f => HasColimit.mk ⟨_, quo_isColimit f⟩⟩
  letI : HasFiniteProducts (FPComodule.{u} p) := finite_products
  let F := forgetModule.{u} (p := p)
  letI {M N : FPComodule.{u} p} (f : M ⟶ N) :
      PreservesLimit (parallelPair f 0) F := by
    letI := M.finitePresentation
    letI := N.finitePresentation
    exact ker_preserves f (fp_ker (lin f))
  letI {M N : FPComodule.{u} p} (f : M ⟶ N) :
      PreservesColimit (parallelPair f 0) F := quo_preserves f
  letI {M N : FPComodule.{u} p} (f : M ⟶ N) :
      IsIso (Abelian.coimageImageComparison f) := by
    haveI := IsIso.of_isIso_fac_right (Abelian.PreservesCoimage.hom_coimageImageComparison F f).symm
    exact isIso_of_reflects_iso _ F
  exact Abelian.ofCoimageImageComparisonIsIso

theorem OMA.solution : type_of% @OMA.S_mo_132007.main := by
  intro p hp
  exact ⟨abelianFP⟩

end
