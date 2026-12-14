import OMAStatements.S_mo_373979

/- Crux:
For every k : Type u with Field k and CharZero k, every H : Type u
with CommRing H, HenselianLocalRing H and Algebra k H, every
q : H →ₐ[k] k, every L : Type u with Field L, Algebra k L and
FiniteDimensional k L, every monic f : (H ⊗[k] L)[X], and every b : L,
if f.eval₂ (tensorResidue q L) b = 0 and
f.derivative.eval₂ (tensorResidue q L) b ≠ 0, there exists a : H ⊗[k] L
such that f.IsRoot a and tensorResidue q L a = b.
Here tensorResidue q L sends h ⊗ₜ a to algebraMap k L (q h) * a.
The finite stages are the tensor products with finite intermediate fields of L.
-/

open AlgebraicGeometry IsLocalRing Polynomial
open OMA.S_mo_373979
open scoped TensorProduct

universe u

namespace OMA.Mo373979

private noncomputable abbrev residueAlg (k A : Type u) [Field k] [CommRing A] [IsLocalRing A]
    [Algebra k A] : A →ₐ[k] ResidueField A :=
  IsScalarTower.toAlgHom k A (ResidueField A)

private def tensorResidue {k H : Type u} [Field k] [CommRing H] [Algebra k H]
    (q : H →ₐ[k] k) (L : Type u) [Field L] [Algebra k L] : H ⊗[k] L →ₐ[k] L :=
  Algebra.TensorProduct.lift ((Algebra.ofId k L).comp q) (AlgHom.id k L)
    (fun _ _ => Commute.all _ _)

private theorem tensorResidue_tmul {k H L : Type u} [Field k] [CommRing H] [Algebra k H]
    [Field L] [Algebra k L] (q : H →ₐ[k] k) (h : H) (a : L) :
    tensorResidue q L (h ⊗ₜ[k] a) = algebraMap k L (q h) * a := by
  simp [tensorResidue]

private theorem tensor_local {k H L : Type u} [Field k] [CommRing H] [IsLocalRing H]
    [Algebra k H] [Field L] [Algebra k L] [Algebra.IsAlgebraic k L]
    (q : H →ₐ[k] k) [IsLocalHom q.toRingHom] :
    IsLocalRing (H ⊗[k] L) := by
  let ρ := tensorResidue q L
  have hsurj : Function.Surjective ρ.toRingHom := by
    intro a
    exact ⟨1 ⊗ₜ[k] a, by simp [ρ, tensorResidue_tmul]⟩
  have hmax : (RingHom.ker ρ.toRingHom).IsMaximal := RingHom.ker_isMaximal_of_surjective ρ.toRingHom hsurj
  refine IsLocalRing.of_unique_max_ideal ⟨_, hmax, ?_⟩
  intro M hM
  letI : M.IsMaximal := hM
  let Q := Ideal.Quotient.mkₐ k M
  let l : H →ₐ[k] H ⊗[k] L := Algebra.TensorProduct.includeLeft
  let r : L →ₐ[k] H ⊗[k] L := Algebra.TensorProduct.includeRight
  have halg : Algebra.IsIntegral H (H ⊗[k] L) := inferInstance
  have hc : M.comap l.toRingHom = maximalIdeal H :=
    eq_maximalIdeal (Ideal.isMaximal_comap_of_isIntegral_of_isMaximal M)
  have hql : Q.comp l = ((Q.comp r).comp (Algebra.ofId k L)).comp q := by
    ext h
    have hm : h - algebraMap k H (q h) ∈ maximalIdeal H := by
      rw [← ker_eq_maximalIdeal q.toRingHom (fun a => ⟨algebraMap k H a, by simp⟩)]
      change q (h - algebraMap k H (q h)) = 0
      simp
    rw [← hc] at hm
    have hm' : l (h - algebraMap k H (q h)) ∈ M := hm
    have he : Q (l (h - algebraMap k H (q h))) = 0 :=
      (Ideal.Quotient.eq_zero_iff_mem).2 hm' 
    rw [map_sub, map_sub, sub_eq_zero, AlgHom.commutes, AlgHom.commutes] at he
    simpa only [AlgHom.comp_apply, AlgHom.commutes, Algebra.ofId_apply] using he
  have hQ : Q = (Q.comp r).comp ρ := by
    apply Algebra.TensorProduct.ext
    · change Q.comp l = ((Q.comp r).comp ρ).comp l
      rw [AlgHom.comp_assoc]
      simpa only [ρ, l, tensorResidue, Algebra.TensorProduct.lift_comp_includeLeft, AlgHom.comp_assoc] using hql
    · change Q.comp r = ((Q.comp r).comp ρ).comp r
      rw [AlgHom.comp_assoc]
      simp only [ρ, r, tensorResidue, Algebra.TensorProduct.lift_comp_includeRight', AlgHom.comp_id]
  apply (hmax.eq_of_le hM.ne_top ?_).symm
  intro a ha
  change ρ a = 0 at ha
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  change Q a = 0
  rw [hQ]
  simp [ha]

private theorem tensor_support {k H L : Type u} [Field k] [CommRing H] [Algebra k H]
    [Field L] [Algebra k L] (t : H ⊗[k] L) :
    ∃ s : Finset L, ∀ K : IntermediateField k L, (↑s : Set L) ⊆ K →
      ∃ t' : H ⊗[k] K, Algebra.TensorProduct.map (AlgHom.id k H) K.val t' = t := by
  classical
  induction t using TensorProduct.induction_on with
  | zero => exact ⟨∅, fun _ _ => ⟨0, map_zero _⟩⟩
  | tmul h a =>
    exact ⟨{a}, fun K hK => ⟨h ⊗ₜ[k] ⟨a, hK (by simp)⟩, rfl⟩⟩
  | add x y hx hy =>
    obtain ⟨s, hs⟩ := hx
    obtain ⟨t, ht⟩ := hy
    refine ⟨s ∪ t, fun K hK => ?_⟩
    obtain ⟨x', hx'⟩ := hs K (fun z hz => hK (Finset.mem_union_left _ hz))
    obtain ⟨y', hy'⟩ := ht K (fun z hz => hK (Finset.mem_union_right _ hz))
    exact ⟨x' + y', by rw [map_add, hx', hy']⟩

private theorem lift_etale_point {H A K : Type u} [CommRing H] [HenselianLocalRing H]
    [CommRing A] [Algebra H A] [Algebra.Etale H A] [Field K] [Algebra H K]
    (hq : Function.Surjective (algebraMap H K)) (j : A →ₐ[H] K) :
    ∃ g : A →ₐ[H] H, (Algebra.ofId H K).comp g = j := by
  let P := RingHom.ker j.toRingHom
  letI : P.IsPrime := RingHom.ker_isPrime j.toRingHom
  letI : Algebra.FormallyEtale A (Localization.AtPrime P) :=
    Algebra.FormallyEtale.of_isLocalization P.primeCompl
  letI : Algebra.IsEtaleAt H P := Algebra.FormallyEtale.comp H A _
  obtain ⟨d, hd, hstd⟩ := Algebra.IsEtaleAt.exists_isStandardEtale (R := H) P
  let V := Localization.Away d
  let jV : V →ₐ[H] K :=
    IsLocalization.Away.liftAlgHom d (f := j) (isUnit_iff_ne_zero.mpr hd)
  obtain ⟨D⟩ := hstd.nonempty_standardEtalePresentation
  let e := D.equivRing
  let jD : D.P.Ring →ₐ[H] K := jV.comp e.symm.toAlgHom
  let b := jD D.P.X
  have hb := D.P.hasMap_X.map jD
  have h :=
    ((HenselianLocalRing.TFAE H).out 0 2).mp (inferInstance : HenselianLocalRing H)
  obtain ⟨a, ha, he⟩ := h (algebraMap H K) hq D.P.f D.P.monic_f b hb.1
    hb.isUnit_derivative_f.ne_zero
  letI := IsLocalHom.of_surjective (algebraMap H K) hq
  have hag : IsUnit (aeval a D.P.g) := by
    apply isUnit_of_map_unit (algebraMap H K)
    change IsUnit ((Algebra.ofId H K) (aeval a D.P.g))
    rw [← aeval_algHom_apply, show Algebra.ofId H K a = b from he]
    exact hb.2
  let gD := D.P.lift a ⟨ha, hag⟩
  have hgD : (Algebra.ofId H K).comp gD = jD := by
    apply D.P.hom_ext
    change algebraMap H K (D.P.lift a ⟨ha, hag⟩ D.P.X) = b
    exact (congrArg (algebraMap H K) (D.P.lift_X a ⟨ha, hag⟩)).trans he
  refine ⟨gD.comp (e.toAlgHom.comp (IsScalarTower.toAlgHom H A V)), ?_⟩
  ext x
  change (Algebra.ofId H K) (gD (e (algebraMap A V x))) = j x
  change ((Algebra.ofId H K).comp gD) _ = _
  rw [hgD]
  simp [jD, jV]

section Coordinates

variable {k H L : Type u} {ι : Type} [Field k] [CommRing H] [Algebra k H]
  [Field L] [Algebra k L] [Fintype ι] (c : Module.Basis ι k L)
  {T U : Type u} [CommRing T] [CommRing U] [Algebra H T] [Algebra H U]
  [Algebra k T] [Algebra k U] [IsScalarTower k H T] [IsScalarTower k H U]

private abbrev tensorMap (L : Type u) [Field L] [Algebra k L] (φ : T →ₐ[H] U) :
    T ⊗[k] L →ₐ[k] U ⊗[k] L :=
  Algebra.TensorProduct.map (φ.restrictScalars k) (AlgHom.id k L)

private noncomputable def assembly (z : ι → T) : T ⊗[k] L :=
  ∑ i, z i ⊗ₜ[k] c i

private theorem assembly_map (φ : T →ₐ[H] U) (z : ι → T) :
    tensorMap (k := k) L φ (assembly c z) = assembly c (φ ∘ z) := by
  simp [assembly, map_sum]

private theorem assembly_repr (z : T ⊗[k] L) :
    assembly c ((Algebra.TensorProduct.basis T c).repr z) = z := by
  simpa only [assembly, Algebra.TensorProduct.basis_repr_symm_apply'] using
    (Algebra.TensorProduct.basis T c).sum_repr z

private theorem repr_assembly (z : ι → T) (i : ι) :
    (Algebra.TensorProduct.basis T c).repr (assembly c z) i = z i := by
  classical
  simp [assembly, Finsupp.single_apply]

private theorem repr_tensorMap (φ : T →ₐ[H] U) (z : T ⊗[k] L) (i : ι) :
    (Algebra.TensorProduct.basis U c).repr (tensorMap (k := k) L φ z) i =
      φ ((Algebra.TensorProduct.basis T c).repr z i) := by
  conv_lhs => rw [← assembly_repr c z, assembly_map, repr_assembly]
  rfl

private abbrev specialized (f : (H ⊗[k] L)[X]) (x : T ⊗[k] L) :=
  f.eval₂ (tensorMap (k := k) L (Algebra.ofId H T)).toRingHom x

private theorem specialized_map (φ : T →ₐ[H] U) (f : (H ⊗[k] L)[X]) (x : T ⊗[k] L) :
    tensorMap (k := k) L φ (specialized f x) = specialized f (tensorMap (k := k) L φ x) := by
  have he : (tensorMap (k := k) L φ).comp (tensorMap (k := k) L (Algebra.ofId H T)) =
      tensorMap (k := k) L (Algebra.ofId H U) := by
    apply Algebra.TensorProduct.ext'
    intro h l
    simp
  change (tensorMap (k := k) L φ).toRingHom
    (f.eval₂ (tensorMap (k := k) L (Algebra.ofId H T)).toRingHom x) = _
  rw [hom_eval₂, show (tensorMap (k := k) L φ).toRingHom.comp
    (tensorMap (k := k) L (Algebra.ofId H T)).toRingHom =
      (tensorMap (k := k) L (Algebra.ofId H U)).toRingHom from congrArg AlgHom.toRingHom he]
  rfl

-- Use the basis of L to write one scalar equation per coordinate of
-- f(x) and of f'(x) * y - 1.
private noncomputable def rootEquations (f : (H ⊗[k] L)[X]) :
    ι ⊕ ι → MvPolynomial (ι ⊕ ι) H :=
  let M := MvPolynomial (ι ⊕ ι) H
  letI : Algebra k M := ((algebraMap H M).comp (algebraMap k H)).toAlgebra
  letI : IsScalarTower k H M := IsScalarTower.of_algebraMap_eq' rfl
  let x := assembly c fun i => (MvPolynomial.X (Sum.inl i) : M)
  let y := assembly c fun i => (MvPolynomial.X (Sum.inr i) : M)
  let C := (Algebra.TensorProduct.basis M c).repr
  Sum.elim (C (specialized f x)) (C (specialized f.derivative x * y - 1))

private theorem rootEquations_eval (f : (H ⊗[k] L)[X]) (z : ι ⊕ ι → T) :
    (∀ i, MvPolynomial.aeval z (rootEquations c f i) = 0) ↔
      specialized f (assembly c (z ∘ Sum.inl)) = 0 ∧
      specialized f.derivative (assembly c (z ∘ Sum.inl)) *
        assembly c (z ∘ Sum.inr) = 1 := by
  let M := MvPolynomial (ι ⊕ ι) H
  letI : Algebra k M := ((algebraMap H M).comp (algebraMap k H)).toAlgebra
  letI : IsScalarTower k H M := IsScalarTower.of_algebraMap_eq' rfl
  let φ : M →ₐ[H] T := MvPolynomial.aeval z
  have h₁ (i : ι) : φ (rootEquations c f (Sum.inl i)) =
      (Algebra.TensorProduct.basis T c).repr
        (specialized f (assembly c (z ∘ Sum.inl))) i := by
    unfold rootEquations
    change φ ((Algebra.TensorProduct.basis M c).repr (specialized f _) i) = _
    rw [← repr_tensorMap, specialized_map, assembly_map]
    rw [show (φ ∘ fun j => MvPolynomial.X (Sum.inl j)) = z ∘ Sum.inl from
      funext fun j => MvPolynomial.aeval_X _ _]
  have h₂ (i : ι) : φ (rootEquations c f (Sum.inr i)) =
      (Algebra.TensorProduct.basis T c).repr
        (specialized f.derivative (assembly c (z ∘ Sum.inl)) *
          assembly c (z ∘ Sum.inr) - 1) i := by
    unfold rootEquations
    change φ ((Algebra.TensorProduct.basis M c).repr (specialized f.derivative _ * _ - 1) i) = _
    rw [← repr_tensorMap, map_sub, map_mul, map_one, specialized_map, assembly_map, assembly_map]
    rw [show (φ ∘ fun j => MvPolynomial.X (Sum.inl j)) = z ∘ Sum.inl from
      funext fun j => MvPolynomial.aeval_X _ _,
      show (φ ∘ fun j => MvPolynomial.X (Sum.inr j)) = z ∘ Sum.inr from
        funext fun j => MvPolynomial.aeval_X _ _]
  constructor
  · intro hz
    constructor
    · apply (Algebra.TensorProduct.basis T c).repr.injective
      ext i
      rw [← h₁ i, show φ (rootEquations c f (Sum.inl i)) = 0 from hz (Sum.inl i)]
      simp
    · apply sub_eq_zero.mp
      apply (Algebra.TensorProduct.basis T c).repr.injective
      ext i
      rw [← h₂ i, show φ (rootEquations c f (Sum.inr i)) = 0 from hz (Sum.inr i)]
      simp
  · rintro ⟨hx, hy⟩ (i | i)
    · simp [show MvPolynomial.aeval z (rootEquations c f (Sum.inl i)) = _ from h₁ i, hx]
    · simp [show MvPolynomial.aeval z (rootEquations c f (Sum.inr i)) = _ from h₂ i, hy]

private abbrev rootRing (f : (H ⊗[k] L)[X]) :=
  MvPolynomial (ι ⊕ ι) H ⧸ Ideal.span (Set.range (rootEquations c f))

private abbrev rootData (f : (H ⊗[k] L)[X]) (T : Type u) [CommRing T] [Algebra H T]
    [Algebra k T] [IsScalarTower k H T] :=
  { xy : (T ⊗[k] L) × (T ⊗[k] L) //
    specialized f xy.1 = 0 ∧ specialized f.derivative xy.1 * xy.2 = 1 }

set_option maxHeartbeats 1000000 in
private noncomputable def rootEquiv (f : (H ⊗[k] L)[X]) :
    (rootRing c f →ₐ[H] T) ≃ rootData f T := by
  let mk : MvPolynomial (ι ⊕ ι) H →ₐ[H] rootRing c f :=
    Ideal.Quotient.mkₐ H (Ideal.span (Set.range (rootEquations c f)))
  let coords (φ : rootRing c f →ₐ[H] T) (i : ι ⊕ ι) := φ (mk (MvPolynomial.X i))
  have hcoords (φ : rootRing c f →ₐ[H] T) :
      MvPolynomial.aeval (coords φ) = φ.comp mk := by
    apply MvPolynomial.algHom_ext
    intro i
    exact MvPolynomial.aeval_X _ _
  let z (xy : rootData f T) : ι ⊕ ι → T := Sum.elim
    ((Algebra.TensorProduct.basis T c).repr xy.val.1)
    ((Algebra.TensorProduct.basis T c).repr xy.val.2)
  have hz (xy : rootData f T) : Ideal.span (Set.range (rootEquations c f)) ≤
      RingHom.ker (MvPolynomial.aeval (z xy)).toRingHom := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    apply (rootEquations_eval c f (z xy)).mpr _ i
    have hinl : z xy ∘ Sum.inl = (Algebra.TensorProduct.basis T c).repr xy.val.1 := rfl
    have hinr : z xy ∘ Sum.inr = (Algebra.TensorProduct.basis T c).repr xy.val.2 := rfl
    rw [hinl, hinr, assembly_repr, assembly_repr]
    exact xy.property
  let lift (xy : rootData f T) : rootRing c f →ₐ[H] T :=
    Ideal.Quotient.liftₐ _ (MvPolynomial.aeval (z xy)) (fun _ hx => hz xy hx)
  have hlift (xy : rootData f T) (i : ι ⊕ ι) :
      lift xy (mk (MvPolynomial.X i)) = z xy i := by
    change ((lift xy).comp mk) (MvPolynomial.X i) = z xy i
    have he : (lift xy).comp mk = MvPolynomial.aeval (z xy) :=
      Ideal.Quotient.liftₐ_comp _ _ _
    rw [he, MvPolynomial.aeval_X]
  let toData (φ : rootRing c f →ₐ[H] T) : rootData f T :=
    ⟨(assembly c (coords φ ∘ Sum.inl), assembly c (coords φ ∘ Sum.inr)), by
      apply (rootEquations_eval c f _).mp
      intro i
      rw [hcoords]
      change φ (mk _) = 0
      rw [show mk (rootEquations c f i) = 0 from
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_range_self i)), map_zero]⟩
  refine { toFun := toData, invFun := lift, left_inv := ?_, right_inv := ?_ }
  · intro φ
    apply Ideal.Quotient.algHom_ext
    apply MvPolynomial.algHom_ext
    intro i
    change lift (toData φ) (mk (MvPolynomial.X i)) = coords φ i
    rw [hlift]
    cases i with
    | inl i => exact repr_assembly c (coords φ ∘ Sum.inl) i
    | inr i => exact repr_assembly c (coords φ ∘ Sum.inr) i
  · intro xy
    apply Subtype.ext
    apply Prod.ext
    · change assembly c (coords (lift xy) ∘ Sum.inl) = xy.val.1
      rw [show coords (lift xy) ∘ Sum.inl =
        (Algebra.TensorProduct.basis T c).repr xy.val.1 from funext fun i => hlift xy (Sum.inl i),
        assembly_repr]
    · change assembly c (coords (lift xy) ∘ Sum.inr) = xy.val.2
      rw [show coords (lift xy) ∘ Sum.inr =
        (Algebra.TensorProduct.basis T c).repr xy.val.2 from funext fun i => hlift xy (Sum.inr i),
        assembly_repr]

private theorem rootEquiv_natural (f : (H ⊗[k] L)[X]) (φ : T →ₐ[H] U)
    (g : rootRing c f →ₐ[H] T) :
    (rootEquiv c f (φ.comp g)).val =
      (tensorMap (k := k) L φ (rootEquiv c f g).val.1, tensorMap (k := k) L φ (rootEquiv c f g).val.2) := by
  simp [rootEquiv, assembly_map, Function.comp_def]

end Coordinates

-- Tensoring the quotient by I gives the quotient by the extended
-- square-zero ideal. The standard étale pair lifts x across that ideal.
private theorem rootData_lift {k H L T : Type u} [Field k] [CommRing H] [Algebra k H]
    [Field L] [Algebra k L] [CommRing T] [Algebra k T] [Algebra H T] [IsScalarTower k H T]
    (f : (H ⊗[k] L)[X]) (hf : f.Monic) (I : Ideal T) (hI : I ^ 2 = ⊥)
    (xy : rootData f (T ⧸ I)) :
    ∃! v : rootData f T,
      (tensorMap (k := k) L (Ideal.Quotient.mkₐ H I) v.val.1,
        tensorMap (k := k) L (Ideal.Quotient.mkₐ H I) v.val.2) = xy.val := by
  let J := I.map (algebraMap T (T ⊗[k] L))
  let E := Algebra.TensorProduct.quotientTensorEquiv (R := k) k L T I
  let ψ := tensorMap (k := k) L (Ideal.Quotient.mkₐ H I)
  have hJ : J ^ 2 = ⊥ := by
    change I.map _ ^ 2 = ⊥
    rw [← Ideal.map_pow, hI, Ideal.map_bot]
  have hm : E.toAlgHom.comp ψ = Ideal.Quotient.mkₐ k J := by
    apply Algebra.TensorProduct.ext'
    intro t l
    rfl
  have hmk (z : T ⊗[k] L) : Ideal.Quotient.mk J z = E (ψ z) :=
    (DFunLike.congr_fun hm z).symm
  let α := tensorMap (k := k) L (Algebra.ofId H T)
  letI : Algebra (H ⊗[k] L) (T ⊗[k] L) := α.toRingHom.toAlgebra
  let P : StandardEtalePair (H ⊗[k] L) :=
    ⟨f, hf, f.derivative, ⟨1, 0, 1, by simp⟩⟩
  obtain ⟨a₀, ha₀⟩ := Ideal.Quotient.mk_surjective (E xy.val.1)
  have haψ : ψ a₀ = xy.val.1 := E.injective ((hmk a₀).symm.trans ha₀)
  have hqev (g : (H ⊗[k] L)[X]) (z : T ⊗[k] L) :
      aeval (Ideal.Quotient.mk J z) g = E (specialized g (ψ z)) := by
    rw [← Ideal.Quotient.mkₐ_eq_mk (H ⊗[k] L), aeval_algHom_apply]
    change Ideal.Quotient.mk J (specialized g z) = _
    rw [hmk, specialized_map]
  have ha : P.HasMap (Ideal.Quotient.mk J a₀) := by
    constructor
    · change aeval (Ideal.Quotient.mk J a₀) f = 0
      rw [hqev, haψ, xy.property.1, map_zero]
    · change IsUnit (aeval (Ideal.Quotient.mk J a₀) f.derivative)
      rw [hqev, haψ]
      exact (isUnit_iff_exists_inv.mpr ⟨_, xy.property.2⟩).map E.toRingHom
  obtain ⟨ε, ⟨hεJ, hε⟩, huniq⟩ :=
    P.existsUnique_hasMap_of_hasMap_quotient_of_sq_eq_bot J hJ a₀ ha
  let a := a₀ + ε
  have ha₁ : specialized f a = 0 := hε.1
  have hu : IsUnit (specialized f.derivative a) := hε.2
  obtain ⟨y, hy⟩ := isUnit_iff_exists_inv.mp hu
  have ha₂ : ψ a = xy.val.1 := by
    apply E.injective
    rw [← hmk, show a = a₀ + ε from rfl, map_add,
      Ideal.Quotient.eq_zero_iff_mem.mpr hεJ, add_zero, ha₀]
  refine ⟨⟨(a, y), ha₁, hy⟩, Prod.ext ha₂ ?_, ?_⟩
  · apply (isUnit_iff_exists_inv.mpr ⟨_, xy.property.2⟩).mul_right_injective
    have hh := congrArg ψ hy
    rw [map_mul, map_one, specialized_map, ha₂] at hh
    exact hh.trans xy.property.2.symm
  · intro v hv
    have h₁ : ψ v.val.1 = xy.val.1 := congrArg Prod.fst hv
    have hz : v.val.1 - a₀ ∈ J := by
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      rw [hmk, map_sub, h₁, haψ, sub_self, map_zero]
    have hh : P.HasMap (a₀ + (v.val.1 - a₀)) := by
      rw [show a₀ + (v.val.1 - a₀) = v.val.1 by abel]
      exact ⟨v.property.1, isUnit_iff_exists_inv.mpr ⟨_, v.property.2⟩⟩
    have he := huniq (v.val.1 - a₀) ⟨hz, hh⟩
    have hv₁ : v.val.1 = a := by
      change v.val.1 = a₀ + ε
      rw [← he]
      abel
    apply Subtype.ext
    refine Prod.ext hv₁ (hu.mul_right_injective ?_)
    have eq := v.property.2
    rw [hv₁] at eq
    exact eq.trans hy.symm

private theorem rootRing_etale {k H L : Type u} {ι : Type} [Field k] [CommRing H] [Algebra k H]
    [Field L] [Algebra k L] [Fintype ι] (c : Module.Basis ι k L)
    (f : (H ⊗[k] L)[X]) (hf : f.Monic) : Algebra.Etale H (rootRing c f) := by
  constructor
  · apply Algebra.FormallyEtale.iff_comp_bijective.mpr
    intro T _ _ I hI
    letI : Algebra k T := ((algebraMap H T).comp (algebraMap k H)).toAlgebra
    letI : IsScalarTower k H T := IsScalarTower.of_algebraMap_eq' rfl
    rw [Function.bijective_iff_existsUnique]
    intro g
    let j := Ideal.Quotient.mkₐ H I
    let w := rootEquiv c f g
    obtain ⟨v, hv, hu⟩ := rootData_lift f hf I hI w
    let l := (rootEquiv c f).symm v
    have hl : rootEquiv c f l = v := (rootEquiv c f).apply_symm_apply v
    refine ⟨l, ?_, ?_⟩
    · apply (rootEquiv c f).injective
      apply Subtype.ext
      rw [show (Ideal.Quotient.mkₐ H I).comp l = j.comp l from rfl,
        rootEquiv_natural, hl]
      exact hv
    · intro l' hl'
      apply (rootEquiv c f).injective
      rw [hl]
      apply hu
      rw [← rootEquiv_natural c f j l', show j.comp l' = g from hl']
  · apply Algebra.FinitePresentation.quotient
    exact Submodule.fg_span (Set.finite_range _)

private theorem tensor_simple_root_finite
    (k H L : Type u) [Field k] [CharZero k] [CommRing H] [HenselianLocalRing H]
    [Algebra k H] [Field L] [Algebra k L] [FiniteDimensional k L]
    (q : H →ₐ[k] k) (f : (H ⊗[k] L)[X]) (hf : f.Monic) (b : L)
    (hb : f.eval₂ (tensorResidue q L).toRingHom b = 0)
    (hd : f.derivative.eval₂ (tensorResidue q L).toRingHom b ≠ 0) :
    ∃ a : H ⊗[k] L, f.IsRoot a ∧ tensorResidue q L a = b := by
  let c := Module.finBasis k L
  letI : Algebra H k := q.toRingHom.toAlgebra
  letI : IsScalarTower k H k := IsScalarTower.of_algebraMap_eq' (by
    ext x
    change x = q (algebraMap k H x)
    exact (q.commutes x).symm)
  let j := Algebra.ofId H k
  let E := Algebra.TensorProduct.lid k L
  have he : E.toAlgHom.comp (tensorMap (k := k) L j) = tensorResidue q L := by
    apply Algebra.TensorProduct.ext'
    intro h l
    change E (q h ⊗ₜ[k] l) = tensorResidue q L (h ⊗ₜ[k] l)
    simp [E, Algebra.TensorProduct.lid_tmul, Algebra.smul_def, tensorResidue_tmul]
  have hev (p : (H ⊗[k] L)[X]) (z : k ⊗[k] L) :
      E (specialized p z) = p.eval₂ (tensorResidue q L).toRingHom (E z) := by
    change E.toRingHom (p.eval₂ (tensorMap (k := k) L j).toRingHom z) = _
    rw [hom_eval₂, show E.toRingHom.comp (tensorMap (k := k) L j).toRingHom =
      (tensorResidue q L).toRingHom from congrArg AlgHom.toRingHom he]
    rfl
  let z := E.symm b
  have hz : E z = b := E.apply_symm_apply b
  have hun : IsUnit (specialized f.derivative z) := by
    apply (isUnit_map_iff E.toRingEquiv _).mp
    change IsUnit (E (specialized f.derivative z))
    rw [hev, hz]
    exact isUnit_iff_ne_zero.mpr hd
  obtain ⟨y, hy⟩ := isUnit_iff_exists_inv.mp hun
  let w : rootData f k := ⟨(z, y), E.injective (by rw [hev, hz, hb, map_zero]), hy⟩
  let g := (rootEquiv c f).symm w
  letI : Algebra.Etale H (rootRing c f) := rootRing_etale c f hf
  obtain ⟨l, hl⟩ := lift_etale_point (fun a => ⟨algebraMap k H a, q.commutes a⟩) g
  let a := (rootEquiv c f l).val.1
  refine ⟨a, ?_, ?_⟩
  · have ha := (rootEquiv c f l).property.1
    have hi : tensorMap (k := k) L (Algebra.ofId H H) = AlgHom.id k (H ⊗[k] L) := by
      apply Algebra.TensorProduct.ext'
      intro h l
      rfl
    change f.eval₂ (tensorMap (k := k) L (Algebra.ofId H H)).toRingHom a = 0 at ha
    rw [hi] at ha
    exact ha
  · have hg := rootEquiv_natural c f j l
    rw [show j.comp l = g from hl, show rootEquiv c f g = w from
      (rootEquiv c f).apply_symm_apply w] at hg
    have ha : tensorMap (k := k) L j a = z := (congrArg Prod.fst hg).symm
    exact (DFunLike.congr_fun he a).symm.trans ((congrArg E ha).trans hz)

private theorem tensor_simple_root
    (k H L : Type u) [Field k] [CharZero k] [CommRing H] [HenselianLocalRing H]
    [Algebra k H] [Field L] [Algebra k L] [Algebra.IsAlgebraic k L]
    (q : H →ₐ[k] k) (f : (H ⊗[k] L)[X]) (hf : f.Monic) (b : L)
    (hb : f.eval₂ (tensorResidue q L).toRingHom b = 0)
    (hd : f.derivative.eval₂ (tensorResidue q L).toRingHom b ≠ 0) :
    ∃ a : H ⊗[k] L, f.IsRoot a ∧ tensorResidue q L a = b := by
  classical
  choose s hs using fun n => tensor_support (f.coeff n)
  let t := insert b (f.support.biUnion s)
  let K := IntermediateField.adjoin k (↑t : Set L)
  let j := Algebra.TensorProduct.map (AlgHom.id k H) K.val
  let b' : K := ⟨b, IntermediateField.subset_adjoin k _ (by simp [t])⟩
  letI : FiniteDimensional k K := IntermediateField.finiteDimensional_adjoin
    (fun x _ => Algebra.IsIntegral.isIntegral x)
  have hj : Function.Injective j := by
    change Function.Injective (TensorProduct.map (AlgHom.id k H).toLinearMap K.val.toLinearMap)
    exact TensorProduct.map_injective_of_flat_flat _ _ Function.injective_id K.val.injective
  have hcoeff (n : ℕ) : f.coeff n ∈ j.toRingHom.rangeS := by
    by_cases hn : n ∈ f.support
    · exact hs n K (fun a ha => IntermediateField.subset_adjoin k _
        (Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨n, hn, ha⟩)))
    · exact ⟨0, by simp [notMem_support_iff.mp hn]⟩
  have hp' : f ∈ (mapRingHom j.toRingHom).rangeS :=
    (Polynomial.mem_map_rangeS j.toRingHom).mpr hcoeff
  obtain ⟨p, hp⟩ := hp'
  change p.map j.toRingHom = f at hp
  have hρ : (tensorResidue q L).comp j = K.val.comp (tensorResidue q K) := by
    apply Algebra.TensorProduct.ext'
    intro h a
    simp [j, tensorResidue_tmul]
  have heval (p : (H ⊗[k] K)[X]) :
      (p.map j.toRingHom).eval₂ (tensorResidue q L).toRingHom b =
        K.val (p.eval₂ (tensorResidue q K).toRingHom b') := by
    rw [eval₂_map, show (tensorResidue q L).toRingHom.comp j.toRingHom =
        K.val.toRingHom.comp (tensorResidue q K).toRingHom from congrArg AlgHom.toRingHom hρ]
    change p.eval₂ (K.val.toRingHom.comp (tensorResidue q K).toRingHom)
      (K.val.toRingHom b') = K.val.toRingHom (p.eval₂ (tensorResidue q K).toRingHom b')
    exact (Polynomial.hom_eval₂ p (tensorResidue q K).toRingHom K.val.toRingHom b').symm
  obtain ⟨a, ha, hres⟩ := tensor_simple_root_finite k H K q p
    (monic_of_injective hj (hp.symm ▸ hf)) b'
    (K.val.injective (by
      change K.val (p.eval₂ (tensorResidue q K).toRingHom b') = K.val 0
      rw [← heval, hp, hb, map_zero]))
    (fun h => hd (by rw [← hp, derivative_map, heval, h, map_zero]))
  refine ⟨j a, ?_, ?_⟩
  · rw [← hp, IsRoot.def, eval_map]
    change p.eval₂ j.toRingHom (j.toRingHom a) = 0
    rw [eval₂_at_apply, show p.eval a = 0 from ha, map_zero]
  · exact (DFunLike.congr_fun hρ a).trans (congrArg K.val hres)

private theorem equal_lifts {k L T : Type u} [Field k] [Field L] [Algebra k L]
    [Algebra.IsSeparable k L] [CommRing T] [IsLocalRing T] [Algebra k T]
    (a : L) (x y : T) (hx : aeval x (minpoly k a) = 0) (hy : aeval y (minpoly k a) = 0)
    (hxy : residue T x = residue T y) : x = y := by
  let p := (minpoly k a).map (algebraMap k T)
  have hsep : (minpoly k a).Separable := Algebra.IsSeparable.isSeparable k a
  have hx' : p.eval x = 0 := by simpa [p, eval_map, aeval_def] using hx
  have hy' : p.eval y = 0 := by simpa [p, eval_map, aeval_def] using hy
  refine IsLocalRing.eq_of_eval_eq_zero_of_not_isUnit_sub hx' hy' ?_ ?_
  · rw [← residue_ne_zero_iff_isUnit, map_sub, hxy, sub_self]
    exact not_not_intro rfl
  · have hsep' : p.Separable := hsep.map
    apply (residue_ne_zero_iff_isUnit _).mp
    rw [← eval₂_at_apply]
    exact hsep'.eval₂_derivative_ne_zero (residue T) (by rw [eval₂_at_apply, hx', map_zero])

private theorem lift_power_basis {k L T : Type u} [Field k] [Field L] [Algebra k L]
    [Algebra.IsSeparable k L] [CommRing T] [HenselianLocalRing T] [Algebra k T]
    (j : L →ₐ[k] ResidueField T) (pb : PowerBasis k L) :
    ∃ f : L →ₐ[k] T, (residueAlg k T).comp f = j := by
  let p := minpoly k pb.gen
  have hs : p.Separable := Algebra.IsSeparable.isSeparable k pb.gen
  have hroot : aeval (j pb.gen) p = 0 := by
    rw [aeval_algHom_apply, minpoly.aeval, map_zero]
  have hder := hs.aeval_derivative_ne_zero hroot
  have h :=
    ((HenselianLocalRing.TFAE T).out 0 1).mp (inferInstance : HenselianLocalRing T)
  have hres : (residue T).comp (algebraMap k T) = algebraMap k (ResidueField T) := rfl
  obtain ⟨x, hx, he⟩ := h (p.map (algebraMap k T)) ((minpoly.monic pb.isIntegral_gen).map _)
    (j pb.gen)
    (by simpa [aeval_def, eval₂_map, hres] using hroot)
    (by simpa [derivative_map, aeval_def, eval₂_map, hres] using hder)
  have hx' : aeval x p = 0 := by simpa [aeval_def, eval_map] using hx
  refine ⟨pb.lift x hx', pb.algHom_ext ?_⟩
  change residue T (pb.lift x hx' pb.gen) = j pb.gen
  rwa [PowerBasis.lift_gen]

private theorem lift_separable {k L T : Type u} [Field k] [Field L] [Algebra k L]
    [Algebra.IsSeparable k L] [CommRing T] [HenselianLocalRing T] [Algebra k T]
    (j : L →ₐ[k] ResidueField T) :
    ∃! f : L →ₐ[k] T, (residueAlg k T).comp f = j := by
  classical
  have finite_lift (K : IntermediateField k L) [FiniteDimensional k K] :
      ∃ f : K →ₐ[k] T, (residueAlg k T).comp f = j.comp K.val :=
    lift_power_basis (j.comp K.val) (Field.powerBasisOfFiniteOfSeparable k K)
  have lifts (K : IntermediateField k L) (f : K →ₐ[k] T)
      (hf : (residueAlg k T).comp f = j.comp K.val) (a : K) :
      aeval (f a) (minpoly k (a : L)) = 0 ∧ residue T (f a) = j a := by
    refine ⟨?_, DFunLike.congr_fun hf a⟩
    have hp : minpoly k (a : L) = minpoly k a := minpoly.algHom_eq K.val K.val.injective a
    rw [hp, aeval_algHom_apply, minpoly.aeval, map_zero]
  have roots (a : L) : ∃ x : T, aeval x (minpoly k a) = 0 ∧ residue T x = j a := by
    let K := IntermediateField.adjoin k ({a} : Set L)
    letI : FiniteDimensional k K :=
      IntermediateField.adjoin.finiteDimensional (Algebra.IsSeparable.isIntegral k a)
    obtain ⟨f, hf⟩ := finite_lift K
    exact ⟨_, lifts K f hf ⟨a, IntermediateField.subset_adjoin k _ (by simp)⟩⟩
  let g (a : L) : T := (roots a).choose
  have hg (a : L) := (roots a).choose_spec
  have agree (K : IntermediateField k L) (f : K →ₐ[k] T)
      (hf : (residueAlg k T).comp f = j.comp K.val) (a : K) : g a = f a := by
    obtain ⟨h₁, h₂⟩ := lifts K f hf a
    exact equal_lifts (a : L) (g a) (f a) (hg a).1 h₁ ((hg a).2.trans h₂.symm)
  have pair (a b : L) :
      g (a + b) = g a + g b ∧ g (a * b) = g a * g b := by
    let K := IntermediateField.adjoin k ({a, b} : Set L)
    letI : FiniteDimensional k K := IntermediateField.finiteDimensional_adjoin_pair
      (Algebra.IsSeparable.isIntegral k a) (Algebra.IsSeparable.isIntegral k b)
    obtain ⟨f, hf⟩ := finite_lift K
    let a' : K := ⟨a, IntermediateField.subset_adjoin k _ (by simp)⟩
    let b' : K := ⟨b, IntermediateField.subset_adjoin k _ (by simp)⟩
    change g ((a' + b' : K) : L) = g (a' : L) + g (b' : L) ∧
      g ((a' * b' : K) : L) = g (a' : L) * g (b' : L)
    simp only [agree K f hf, map_add, map_mul, and_self]
  have scalar (c : k) : g (algebraMap k L c) = algebraMap k T c := by
    let K := (⊥ : IntermediateField k L)
    obtain ⟨f, hf⟩ := finite_lift K
    exact (agree K f hf (algebraMap k K c)).trans (f.commutes c)
  let f : L →ₐ[k] T :=
    { toFun := g
      map_zero' := by simpa using scalar 0
      map_one' := by simpa using scalar 1
      map_add' := fun a b => (pair a b).1
      map_mul' := fun a b => (pair a b).2
      commutes' := scalar }
  refine ⟨f, AlgHom.ext (fun a => (hg a).2), ?_⟩
  intro v hv
  ext a
  have hvroot : aeval (v a) (minpoly k a) = 0 := by
    rw [aeval_algHom_apply, minpoly.aeval, map_zero]
  exact equal_lifts a (v a) (g a) hvroot (hg a).1
    ((DFunLike.congr_fun hv a).trans (hg a).2.symm)


private theorem tensorResidue_surjective {k H L : Type u} [Field k] [CommRing H]
    [Algebra k H] [Field L] [Algebra k L] (q : H →ₐ[k] k) :
    Function.Surjective (tensorResidue q L) :=
  fun a => ⟨1 ⊗ₜ[k] a, by simp [tensorResidue_tmul]⟩

private theorem tensor_henselian {k H L : Type u} [Field k] [CharZero k] [CommRing H]
    [HenselianLocalRing H] [Algebra k H] [Field L] [Algebra k L] [Algebra.IsAlgebraic k L]
    (q : H →ₐ[k] k) : HenselianLocalRing (H ⊗[k] L) := by
  letI : IsLocalHom q.toRingHom :=
    IsLocalHom.of_surjective q.toRingHom (fun a => ⟨algebraMap k H a, by simp⟩)
  letI : IsLocalRing (H ⊗[k] L) := tensor_local q
  let ρ := tensorResidue q L
  have hk := ker_eq_maximalIdeal ρ.toRingHom (tensorResidue_surjective q)
  refine { toIsLocalRing := inferInstance, is_henselian := ?_ }
  intro f hf a₀ h₁ h₂
  obtain ⟨a, ha, hρ⟩ := tensor_simple_root k H L q f hf (ρ a₀) (by
    rw [← hk] at h₁
    change ρ.toRingHom (f.eval a₀) = 0 at h₁
    change f.eval₂ ρ.toRingHom (ρ.toRingHom a₀) = 0
    rwa [eval₂_at_apply]) (by
    change f.derivative.eval₂ ρ.toRingHom (ρ.toRingHom a₀) ≠ 0
    rw [eval₂_at_apply]
    exact isUnit_iff_ne_zero.mp (h₂.map ρ.toRingHom))
  refine ⟨a, ha, ?_⟩
  rw [← hk]
  change ρ (a - a₀) = 0
  rw [map_sub, hρ, sub_self]

private theorem tensor_initial {k R H L T : Type u} [Field k] [CommRing R] [IsLocalRing R]
    [Algebra k R] [CommRing H] [HenselianLocalRing H] [Algebra k H] [Field L] [Algebra k L]
    [Algebra.IsSeparable k L] [IsLocalRing (H ⊗[k] L)]
    [CommRing T] [HenselianLocalRing T] [Algebra k T]
    (q : H →ₐ[k] k) (i : R →ₐ[k] H) (hi : IsHenselization i)
    (g : R →ₐ[k] T) (hg : IsLocalHom g.toRingHom) (j : L →ₐ[k] ResidueField T) :
    ∃! f : (H ⊗[k] L) →ₐ[k] T, IsLocalHom f.toRingHom ∧
      f.comp (Algebra.TensorProduct.includeLeft.comp i) = g ∧
      (residueAlg k T).comp f = j.comp (tensorResidue q L) := by
  let l : H →ₐ[k] H ⊗[k] L := Algebra.TensorProduct.includeLeft
  let r : L →ₐ[k] H ⊗[k] L := Algebra.TensorProduct.includeRight
  let ρ := tensorResidue q L
  letI : IsLocalHom ρ.toRingHom :=
    IsLocalHom.of_surjective ρ.toRingHom (tensorResidue_surjective q)
  letI : IsLocalHom q.toRingHom :=
    IsLocalHom.of_surjective q.toRingHom (fun a => ⟨algebraMap k H a, by simp⟩)
  letI : IsLocalHom l.toRingHom := by
    have h : ρ.toRingHom.comp l.toRingHom =
        (algebraMap k L).comp q.toRingHom := by
      ext h
      simp [ρ, l, tensorResidue_tmul]
    letI : IsLocalHom (ρ.toRingHom.comp l.toRingHom) := h ▸ inferInstance
    exact isLocalHom_of_comp l.toRingHom ρ.toRingHom
  obtain ⟨fH, ⟨hLocal, hH⟩, hUniqH⟩ := hi.2.2 T g hg
  letI : IsLocalHom fH.toRingHom := hLocal
  obtain ⟨fL, hL, hUniqL⟩ := lift_separable j
  let f := Algebra.TensorProduct.lift fH fL (fun _ _ => Commute.all _ _)
  have hfH (x : H) : residue T (fH x) = algebraMap k (ResidueField T) (q x) := by
    have hker := ker_eq_maximalIdeal q.toRingHom (fun a => ⟨algebraMap k H a, by simp⟩)
    have hm : x - algebraMap k H (q x) ∈ maximalIdeal H := by
      rw [← hker]
      change q (x - algebraMap k H (q x)) = 0
      simp
    have he := (residue_eq_zero_iff _).2 (map_nonunit fH.toRingHom _ hm)
    change (residueAlg k T) (fH (x - algebraMap k H (q x))) = 0 at he
    rw [map_sub, map_sub, AlgHom.commutes, AlgHom.commutes, sub_eq_zero] at he
    exact he
  have hfR : f.comp (l.comp i) = g := by
    ext x
    simpa [f, l] using DFunLike.congr_fun hH x
  have hfL : (residueAlg k T).comp f = j.comp ρ := by
    apply Algebra.TensorProduct.ext
    · ext x
      simpa [f, ρ, tensorResidue_tmul] using hfH x
    · ext a
      simpa [f, ρ, tensorResidue_tmul] using DFunLike.congr_fun hL a
  have hfLocal : IsLocalHom f.toRingHom := by
    have hh : (residue T).comp f.toRingHom = j.toRingHom.comp ρ.toRingHom :=
      congrArg AlgHom.toRingHom hfL
    letI : IsLocalHom ((residue T).comp f.toRingHom) := hh ▸ inferInstance
    exact isLocalHom_of_comp f.toRingHom (residue T)
  refine ⟨f, ⟨hfLocal, hfR, hfL⟩, ?_⟩
  intro v hv
  letI : IsLocalHom v.toRingHom := hv.1
  apply Algebra.TensorProduct.ext
  · have he : v.comp l = fH := hUniqH (v.comp l)
      ⟨show IsLocalHom (v.toRingHom.comp l.toRingHom) from inferInstance, hv.2.1⟩
    simpa [f, l] using he
  · have he : v.comp r = fL := hUniqL (v.comp r) (by
      ext a
      simpa [r, tensorResidue_tmul] using DFunLike.congr_fun hv.2.2 (1 ⊗ₜ[k] a))
    change v.comp r = f.comp r
    simpa [f, r] using he

end OMA.Mo373979

open OMA.Mo373979

theorem OMA.solution : type_of% @OMA.S_mo_373979.main := by
  intro k _ _ X _ p _ _ _ x _ R _ H S _ _ _ _ _ _ iH iS eS hiH hiS
  classical
  letI : Algebra k R := stalkAlgebra p x
  let L := AlgebraicClosure k
  let B := H ⊗[k] L
  let eH : k ≃ₐ[k] ResidueField H := AlgEquiv.ofBijective (Algebra.ofId k (ResidueField H)) hiH.2.1
  let q := eH.symm.toAlgHom.comp (residueAlg k H)
  let ρ := tensorResidue q L
  letI : HenselianLocalRing B := tensor_henselian q
  letI : IsLocalHom ρ.toRingHom :=
    IsLocalHom.of_surjective ρ.toRingHom (tensorResidue_surjective q)
  let l : H →ₐ[k] B := Algebra.TensorProduct.includeLeft
  let r : L →ₐ[k] B := Algebra.TensorProduct.includeRight
  let iB := l.comp iH
  let jB := (residueAlg k B).comp r
  have hleft (a : L) : ResidueField.lift ρ.toRingHom (jB a) = a := by
    change ResidueField.lift ρ.toRingHom (residue B (1 ⊗ₜ[k] a)) = a
    rw [ResidueField.lift_residue_apply]
    change tensorResidue q L (1 ⊗ₜ[k] a) = a
    simp [tensorResidue_tmul]
  have hj (b : B) : jB (ρ b) = residue B b :=
    (ResidueField.lift ρ.toRingHom).injective
      ((hleft (ρ b)).trans (ResidueField.lift_residue_apply ρ.toRingHom b).symm)
  have hiB : IsLocalHom iB.toRingHom := by
    have h : ρ.toRingHom.comp iB.toRingHom =
        ((algebraMap k L).comp q.toRingHom).comp iH.toRingHom := by
      ext x
      change tensorResidue q L (iH x ⊗ₜ[k] 1) = algebraMap k L (q (iH x))
      simp [tensorResidue_tmul]
    letI : IsLocalHom q.toRingHom :=
      IsLocalHom.of_surjective q.toRingHom (fun a => ⟨algebraMap k H a, by simp⟩)
    letI : IsLocalHom iH.toRingHom := hiH.1
    letI : IsLocalHom (ρ.toRingHom.comp iB.toRingHom) := h ▸ inferInstance
    exact isLocalHom_of_comp iB.toRingHom ρ.toRingHom
  obtain ⟨f, ⟨hfl, hfR, hfρ⟩, _⟩ := tensor_initial q iH hiH iS hiS.1 eS.toAlgHom
  obtain ⟨g, ⟨hgl, hgR, hgρ⟩, _⟩ := hiS.2 B iB jB hiB
  letI : IsLocalHom f.toRingHom := hfl
  letI : IsLocalHom g.toRingHom := hgl
  have hfg : f.comp g = AlgHom.id k S := by
    have h := hiS.2 S iS eS.toAlgHom hiS.1
    refine h.unique
      ⟨show IsLocalHom (f.toRingHom.comp g.toRingHom) from inferInstance, ?_, ?_⟩
      ⟨show IsLocalHom (RingHom.id S) from inferInstance, rfl, fun s => ?_⟩
    · rw [AlgHom.comp_assoc, hgR, hfR]
    · intro s
      have hg' : ρ (g s) = eS.symm (residue S s) := by
        have he := hgρ s
        rw [← hj (g s)] at he
        exact (Function.LeftInverse.injective hleft) he
      exact (DFunLike.congr_fun hfρ (g s)).trans (congrArg eS hg')
    · exact (eS.apply_symm_apply _).symm
  have hgf : g.comp f = AlgHom.id k B := by
    have h := tensor_initial q iH hiH iB hiB jB
    refine h.unique
      ⟨show IsLocalHom (g.toRingHom.comp f.toRingHom) from inferInstance, ?_, ?_⟩
      ⟨show IsLocalHom (RingHom.id B) from inferInstance, rfl, AlgHom.ext fun b => (hj b).symm⟩
    · rw [AlgHom.comp_assoc, hfR, hgR]
    · apply AlgHom.ext
      intro b
      change residue B (g (f b)) = jB (ρ b)
      rw [hgρ, show residue S (f b) = eS (ρ b) from DFunLike.congr_fun hfρ b,
        eS.symm_apply_apply]
  let e : B ≃ₐ[k] S :=
    { f with
      invFun := g
      left_inv := DFunLike.congr_fun hgf
      right_inv := DFunLike.congr_fun hfg }
  exact ⟨e, DFunLike.congr_fun hfR, fun a => by
    simpa [e, ρ, tensorResidue_tmul] using DFunLike.congr_fun hfρ (1 ⊗ₜ[k] a)⟩
