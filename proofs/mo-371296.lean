import OMAStatements.S_mo_371296

/-
Crux. Let J = {0, 1, 2}. For every field k and every family
c : J × J → k[T₀^±1,T₁^±1,T₂^±1], suppose that for all a, b ∈ J
and e ∈ ℤ^J the coefficient c(a,b)[e] is zero whenever some
j ∈ J outside {a,b} has e(j) < 0. Suppose also that for all a, b, d ∈ J,
c(b,d) - c(a,d) + c(a,b) = 0. Then there exists a family
p : J → k[T₀^±1,T₁^±1,T₂^±1] such that for all i ∈ J and e ∈ ℤ^J
the coefficient p(i)[e] is zero whenever some j ∈ J outside {i} has
e(j) < 0, and for all a, b ∈ J, c(a,b) = p(b) - p(a).
-/

open CategoryTheory Limits AlgebraicGeometry Opposite
open scoped BigOperators

noncomputable section
namespace Counter371296
open OMA.S_mo_371296

abbrev J := Fin 3
abbrev A (k : Type*) [Field k] := MvPolynomial J k
abbrev L (k : Type*) [Field k] := AddMonoidAlgebra k (J → ℤ)

def exponent : (J →₀ ℕ) →+ (J → ℤ) where
  toFun w j := w j
  map_zero' := rfl
  map_add' x y := by ext j; simp

lemma exponent_injective : Function.Injective exponent := by
  intro a b h
  ext j
  have hh : (a j : ℤ) = (b j : ℤ) := congrFun h j
  exact_mod_cast hh

def intoLaurent {k : Type*} [Field k] : A k →+* L k :=
  AddMonoidAlgebra.mapDomainRingHom k exponent

lemma intoLaurent_injective {k : Type*} [Field k] :
    Function.Injective (intoLaurent (k := k)) :=
  AddMonoidAlgebra.mapDomain_injective exponent_injective

def indicator (I : Finset J) : J → ℤ := fun j => if j ∈ I then 1 else 0

def coord {k : Type*} [Field k] (I : Finset J) : A k :=
  ∏ j ∈ I, MvPolynomial.X j

lemma laurent_X {k : Type*} [Field k] (j : J) :
    intoLaurent (MvPolynomial.X j : A k) = AddMonoidAlgebra.single (indicator {j}) 1 := by
  change AddMonoidAlgebra.mapDomain exponent (AddMonoidAlgebra.single (Finsupp.single j 1) 1) = _
  rw [AddMonoidAlgebra.mapDomain_single]
  congr 1
  ext i
  by_cases h : i = j <;> simp [exponent, indicator, h]

lemma laurent_coord {k : Type*} [Field k] (I : Finset J) :
    intoLaurent (coord (k := k) I) = AddMonoidAlgebra.single (indicator I) 1 := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    have h : indicator ∅ = 0 := by ext j; simp [indicator]
    rw [h, coord, Finset.prod_empty, map_one]
    rfl
  | insert j I hj ih =>
    rw [coord, Finset.prod_insert hj, map_mul, laurent_X, ← coord, ih,
      AddMonoidAlgebra.single_mul_single, one_mul]
    congr 1
    ext i
    by_cases h : i = j
    · subst i
      simp [indicator, hj]
    · simp [indicator, h]

lemma unitsLaurent {k : Type*} [Field k] (I : Finset J) :
    ∀ y : Submonoid.powers (coord (k := k) I), IsUnit (intoLaurent (y : A k)) := by
  have h : IsUnit (intoLaurent (coord (k := k) I)) := by
    rw [laurent_coord]
    refine isUnit_iff_exists_inv.mpr ⟨AddMonoidAlgebra.single (-indicator I) 1, ?_⟩
    rw [AddMonoidAlgebra.single_mul_single, add_neg_cancel, one_mul]
    rfl
  rintro ⟨y, n, rfl⟩
  rw [map_pow]
  exact h.pow n

def locLaurent {k : Type*} [Field k] (I : Finset J) (S : Type*) [CommRing S]
    [Algebra (A k) S] [IsLocalization.Away (coord (k := k) I) S] : S →+* L k :=
  IsLocalization.lift (unitsLaurent I)

lemma locLaurent_base {k : Type*} [Field k] (I : Finset J) (S : Type*) [CommRing S]
    [Algebra (A k) S] [IsLocalization.Away (coord (k := k) I) S] (a : A k) :
    locLaurent (k := k) I S (algebraMap (A k) S a) = intoLaurent a :=
  IsLocalization.lift_eq _ _

lemma locLaurent_injective {k : Type*} [Field k] (I : Finset J) (S : Type*) [CommRing S]
    [Algebra (A k) S] [IsLocalization.Away (coord (k := k) I) S] :
    Function.Injective (locLaurent (k := k) I S) := by
  apply (IsLocalization.lift_injective_iff (unitsLaurent I)).2
  intro a b
  rw [intoLaurent_injective.eq_iff]
  refine ⟨?_, fun h => congrArg _ h⟩
  intro h
  exact intoLaurent_injective (by simpa only [locLaurent_base (k := k)] using congrArg (locLaurent (k := k) I S) h)

def Supported {k : Type*} [Field k] (I : Finset J) (z : L k) : Prop :=
  ∀ e, (∃ j, j ∉ I ∧ e j < 0) → z.coeff e = 0

lemma laurent_nonneg {k : Type*} [Field k] (p : A k) {e : J → ℤ} {j : J}
    (hj : e j < 0) : (intoLaurent p).coeff e = 0 := by
  change (AddMonoidAlgebra.mapDomain exponent p).coeff e = _
  rw [AddMonoidAlgebra.coeff_mapDomain]
  apply Finsupp.mapDomain_of_notMem_range
  rintro ⟨a, rfl⟩
  exact (not_lt_of_ge (Int.natCast_nonneg (a j))) hj

lemma laurent_coord_pow {k : Type*} [Field k] (I : Finset J) (n : ℕ) :
    intoLaurent (coord (k := k) I) ^ n = AddMonoidAlgebra.single (n • indicator I) 1 := by
  induction n with
  | zero => rw [pow_zero, zero_nsmul]; rfl
  | succ n ih =>
    rw [pow_succ, ih, laurent_coord, AddMonoidAlgebra.single_mul_single, one_mul, succ_nsmul,
      add_comm]

lemma locLaurent_supported {k : Type*} [Field k] (I : Finset J) (S : Type*) [CommRing S]
    [Algebra (A k) S] [IsLocalization.Away (coord (k := k) I) S] (z : S) :
    Supported I (locLaurent (k := k) I S z) := by
  rintro e ⟨j, hj, he⟩
  obtain ⟨n, a, ha⟩ := IsLocalization.Away.surj (coord (k := k) I) z
  have h := congrArg (locLaurent (k := k) I S) ha
  rw [map_mul, map_pow, locLaurent_base (k := k), locLaurent_base (k := k), laurent_coord_pow] at h
  have hz := congrArg (fun z : L k => z.coeff (e + n • indicator I)) h
  rw [AddMonoidAlgebra.coeff_mul_single_apply, add_assoc, add_neg_cancel, add_zero, mul_one,
    laurent_nonneg a (j := j)] at hz
  · exact hz
  · simpa [indicator, hj] using he

lemma locLaurent_single {k : Type*} [Field k] (I : Finset J) (S : Type*) [CommRing S]
    [Algebra (A k) S] [IsLocalization.Away (coord (k := k) I) S] (e : J → ℤ) (r : k)
    (h : ∀ j, j ∉ I → 0 ≤ e j) :
    ∃ z : S, locLaurent (k := k) I S z = AddMonoidAlgebra.single e r := by
  classical
  let n := ∑ j : J, (e j).natAbs
  have hn (j : J) : 0 ≤ (e + n • indicator I) j := by
    by_cases hj : j ∈ I
    · have hh : (e j).natAbs ≤ n := Finset.single_le_sum (fun i _ => Nat.zero_le ((e i).natAbs))
        (Finset.mem_univ j)
      have hh' : ((e j).natAbs : ℤ) ≤ n := by exact_mod_cast hh
      simp [indicator, hj]
      omega
    · simpa [indicator, hj] using h j hj
  let a : J →₀ ℕ := Finsupp.equivFunOnFinite.symm fun j => ((e + n • indicator I) j).toNat
  have ha : exponent a = e + n • indicator I := by
    ext j
    change (a j : ℤ) = _
    rw [← Finsupp.equivFunOnFinite_apply, Equiv.apply_symm_apply, Int.toNat_of_nonneg (hn j)]
  let d : Submonoid.powers (coord (k := k) I) := ⟨coord I ^ n, ⟨n, rfl⟩⟩
  refine ⟨IsLocalization.mk' (M := Submonoid.powers (coord (k := k) I)) S (MvPolynomial.monomial a r) d, ?_⟩
  have hd : locLaurent (k := k) I S (algebraMap (A k) S d) =
      AddMonoidAlgebra.single (n • indicator I) 1 := by
    rw [locLaurent_base (k := k)]
    change intoLaurent (coord (k := k) I ^ n) = _
    rw [map_pow, laurent_coord_pow]
  have hm : locLaurent (k := k) I S (algebraMap (A k) S (MvPolynomial.monomial a r)) =
      AddMonoidAlgebra.single (e + n • indicator I) r := by
    rw [locLaurent_base (k := k)]
    change AddMonoidAlgebra.mapDomain exponent (AddMonoidAlgebra.single a r) = _
    rw [AddMonoidAlgebra.mapDomain_single, ha]
  have he := congrArg (locLaurent (k := k) I S)
    (IsLocalization.mk'_spec (M := Submonoid.powers (coord (k := k) I)) (S := S) (MvPolynomial.monomial a r) d)
  rw [map_mul, hd, hm] at he
  have hu : IsUnit (AddMonoidAlgebra.single (n • indicator I) (1 : k)) := by
    rw [← laurent_coord_pow]
    exact (unitsLaurent I ⟨coord I, ⟨1, pow_one _⟩⟩).pow n
  apply hu.mul_right_cancel
  rw [he, AddMonoidAlgebra.single_mul_single, mul_one]

lemma locLaurent_range {k : Type*} [Field k] (I : Finset J) (S : Type*) [CommRing S]
    [Algebra (A k) S] [IsLocalization.Away (coord (k := k) I) S] (z : L k) :
    (∃ v : S, locLaurent (k := k) I S v = z) ↔ Supported I z := by
  refine ⟨?_, ?_⟩
  · rintro ⟨v, rfl⟩
    exact locLaurent_supported I S v
  · intro h
    classical
    have h' : ∀ e ∈ z.coeff.support, ∃ v : S,
        locLaurent (k := k) I S v = AddMonoidAlgebra.single e (z.coeff e) := by
      intro e he
      apply locLaurent_single
      intro j hj
      exact le_of_not_gt fun hneg => Finsupp.mem_support_iff.mp he (h e ⟨j, hj, hneg⟩)
    have hh (e : J → ℤ) : ∃ v : S,
        locLaurent (k := k) I S v = AddMonoidAlgebra.single e (z.coeff e) := by
      by_cases he : e ∈ z.coeff.support
      · exact h' e he
      · exact ⟨0, by simp [Finsupp.notMem_support_iff.mp he]⟩
    refine ⟨∑ e ∈ z.coeff.support, (hh e).choose, ?_⟩
    rw [map_sum]
    simp_rw [fun e => (hh e).choose_spec]
    exact AddMonoidAlgebra.sum_coeff_single z


universe u

section Geometry
variable (k : Type u) [Field k]

abbrev space := Spec (CommRingCat.of (A k))

def principal (I : Finset J) : (space k).Opens :=
  PrimeSpectrum.basicOpen (coord (k := k) I)

def puncture : (space k).Opens := ⨆ j : J, principal k {j}

abbrev source := (puncture k).toScheme
abbrev inc : source k ⟶ space k := (puncture k).ι

def homPolynomial : Polynomial k →+* A k :=
  (Polynomial.aeval (MvPolynomial.X (0 : J))).toRingHom

abbrev affineProjection : space k ⟶ Line k :=
  Spec.map (CommRingCat.ofHom (homPolynomial k))

abbrev projection : source k ⟶ Line k :=
  inc k ≫ affineProjection k

def onSource (I : Finset J) : (source k).Opens :=
  inc k ⁻¹ᵁ principal k I

def cover (j : J) : (source k).Opens := onSource k {j}

lemma principal_le (I K : Finset J) (h : I ⊆ K) :
    principal k K ≤ principal k I := by
  intro x hx hmem
  apply hx
  obtain ⟨c, hc⟩ := Finset.prod_dvd_prod_of_subset I K (fun j => (MvPolynomial.X j : A k)) h
  change (∏ i ∈ K, (MvPolynomial.X i : A k)) ∈ x.asIdeal
  rw [hc]
  exact x.asIdeal.mul_mem_right c hmem

lemma principal_below (I : Finset J) (h : I.Nonempty) :
    principal k I ≤ (inc k).opensRange := by
  obtain ⟨j, hj⟩ := h
  rw [Scheme.Opens.opensRange_ι]
  exact (principal_le k {j} I (Finset.singleton_subset_iff.mpr hj)).trans
    (le_iSup (fun j : J => principal k {j}) j)

lemma cover_affine (j : J) : IsAffineOpen (cover k j) :=
  (IsAffineOpen.Spec_basicOpen (R := CommRingCat.of (A k)) (coord (k := k) {j})).preimage_of_isOpenImmersion
    (inc k) (principal_below k {j} (Finset.singleton_nonempty j))

lemma cover_top : ⨆ j, cover k j = ⊤ := by
  simp only [cover, onSource, ← Scheme.Hom.preimage_iSup]
  exact (puncture k).ι_preimage_self

instance flatAffineProjection : Flat (affineProjection k) := by
  apply Flat.SpecMap_iff.mpr
  change (homPolynomial k).Flat
  letI := (homPolynomial k).toAlgebra
  change Module.Flat (Polynomial k) (A k)
  haveI : Module.IsTorsionFree (Polynomial k) (A k) := by
    apply Module.isTorsionFree_iff_algebraMap_injective.mpr
    change Function.Injective (homPolynomial k)
    let back : A k →+* Polynomial k :=
      MvPolynomial.eval₂Hom Polynomial.C (fun _ => Polynomial.X)
    have h : back.comp (homPolynomial k) = RingHom.id _ := by
      apply Polynomial.ringHom_ext
      · intro c
        simp [homPolynomial, back]
      · simp [homPolynomial, back]
    exact Function.LeftInverse.injective (g := back) (fun x => DFunLike.congr_fun h x)
  infer_instance

instance flatProjection : Flat (projection k) := inferInstance

instance separatedProjection : IsSeparated (projection k) := inferInstance

instance quasiCompactProjection : QuasiCompact (projection k) := by
  apply (quasiCompact_iff_compactSpace _).mpr
  constructor
  rw [← TopologicalSpace.Opens.coe_top, ← cover_top k, TopologicalSpace.Opens.coe_iSup]
  exact isCompact_iUnion (fun j => (cover_affine k j).isCompact)

def sourceAlgebraMap (V : (source k).Opens) : A k →+* Γ(source k, V) :=
  ((Scheme.ΓSpecIso (CommRingCat.of (A k))).inv ≫ (inc k).appLE ⊤ V (by simp)).hom

instance sourceAlgebra (V : (source k).Opens) : Algebra (A k) Γ(source k, V) :=
  (sourceAlgebraMap k V).toAlgebra

lemma sourceAlgebra_res {V W : (source k).Opens} (f : op V ⟶ op W) (a : A k) :
    (source k).presheaf.map f (algebraMap (A k) Γ(source k, V) a) =
      algebraMap (A k) Γ(source k, W) a := by
  have hh := (inc k).appLE_map (U := ⊤) (V := V) (by simp) f
  have h := congrArg (fun g => (Scheme.ΓSpecIso (CommRingCat.of (A k))).inv ≫ g) hh
  simp only [← Category.assoc] at h
  exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom h) a

lemma sourceLocalization (I : Finset J) (hI : I.Nonempty) :
    IsLocalization.Away (coord (k := k) I) Γ(source k, onSource k I) := by
  haveI := (inc k).isIso_app (principal k I) (principal_below k I hI)
  let e : Γ(space k, principal k I) ≃+* Γ(source k, onSource k I) :=
    (asIso ((inc k).app (principal k I))).commRingCatIsoToRingEquiv
  letI : Algebra (A k) Γ(space k, principal k I) :=
    StructureSheaf.openAlgebra (CommRingCat.of (A k)) (op (principal k I))
  haveI : IsLocalization.Away (coord (k := k) I) Γ(space k, principal k I) :=
    StructureSheaf.IsLocalization.to_basicOpen (CommRingCat.of (A k)) (coord (k := k) I)
  apply IsLocalization.isLocalization_of_algEquiv (S := Γ(space k, principal k I))
    (Submonoid.powers (coord (k := k) I))
  refine { e with commutes' := ?_ }
  intro a
  have h : CommRingCat.ofHom (algebraMap (A k) Γ(space k, principal k I)) =
      (Scheme.ΓSpecIso (CommRingCat.of (A k))).inv ≫
        (space k).presheaf.map (homOfLE (show principal k I ≤ ⊤ from le_top)).op := by
    exact (StructureSheaf.algebraMap_self_map (CommRingCat.of (A k)) _ _ _).symm
  change ((CommRingCat.ofHom (algebraMap (A k) Γ(space k, principal k I))) ≫
    (inc k).app (principal k I)) a = (sourceAlgebraMap k (onSource k I)) a
  rw [h, Category.assoc]
  congr 1

def readSection (I : Finset J) (hI : I.Nonempty) {V : (source k).Opens}
    (h : V = onSource k I) : Γ(source k, V) →+* L k := by
  subst V
  letI := sourceLocalization k I hI
  exact locLaurent I _

lemma readSection_base (I : Finset J) (hI : I.Nonempty) {V : (source k).Opens}
    (h : V = onSource k I) (a : A k) :
    readSection k I hI h (algebraMap (A k) Γ(source k, V) a) = intoLaurent a := by
  subst V
  letI := sourceLocalization k I hI
  exact locLaurent_base I _ a

lemma readSection_injective (I : Finset J) (hI : I.Nonempty) {V : (source k).Opens}
    (h : V = onSource k I) : Function.Injective (readSection k I hI h) := by
  subst V
  letI := sourceLocalization k I hI
  exact locLaurent_injective I _

lemma readSection_range (I : Finset J) (hI : I.Nonempty) {V : (source k).Opens}
    (h : V = onSource k I) (z : L k) :
    (∃ v : Γ(source k, V), readSection k I hI h v = z) ↔ Supported I z := by
  subst V
  letI := sourceLocalization k I hI
  exact locLaurent_range I _ z

lemma readSection_res {I K : Finset J} {hI : I.Nonempty} {hK : K.Nonempty}
    {V W : (source k).Opens} (hV : V = onSource k I) (hW : W = onSource k K)
    (f : op V ⟶ op W) (a : Γ(source k, V)) :
    readSection k K hK hW ((source k).presheaf.map f a) = readSection k I hI hV a := by
  subst V W
  letI := sourceLocalization k I hI
  apply DFunLike.congr_fun (f := (readSection k K hK rfl).comp ((source k).presheaf.map f).hom)
    (g := readSection k I hI rfl) _ a
  apply IsLocalization.ringHom_ext (Submonoid.powers (coord (k := k) I))
  apply RingHom.ext
  intro b
  rw [RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply]
  change readSection k K hK rfl ((source k).presheaf.map f
    (algebraMap (A k) Γ(source k, onSource k I) b)) = _
  rw [sourceAlgebra_res, readSection_base, readSection_base]

end Geometry

section Cech
variable (k : Type u) [Field k]

abbrev baseRing := Γ(Line k, ⊤)
abbrev complex := (cechComplexFunctor (cover k)).obj (sectionModules (projection k))
abbrev C := ShortComplex.mk ((complex k).d 0 1) ((complex k).d 1 2)
  ((complex k).d_comp_d 0 1 2)

abbrev Word (n : ℕ) := Fin (n + 1) → J

def letters {n : ℕ} (w : Word n) : Finset J := Finset.univ.image w

lemma mem_letters {n : ℕ} (w : Word n) (j : J) : j ∈ letters w ↔ ∃ a, w a = j := by
  simp [letters]

lemma letters_nonempty {n : ℕ} (w : Word n) : (letters w).Nonempty :=
  ⟨w 0, (mem_letters w _).mpr ⟨0, rfl⟩⟩

lemma principal_inf (I : Finset J) :
    principal k I = ⨅ j ∈ I, principal k {j} := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    rw [principal, coord, Finset.prod_empty, PrimeSpectrum.basicOpen_one]
    exact le_antisymm (le_iInf fun j => le_iInf fun h => (Finset.notMem_empty j h).elim) le_top
  | insert a I ha ih =>
    conv_lhs => rw [principal, coord, Finset.prod_insert ha, PrimeSpectrum.basicOpen_mul]
    rw [Finset.iInf_insert, ← ih]
    simp [principal, coord] <;> rfl

lemma onSource_inf (I : Finset J) : onSource k I = ⨅ j ∈ I, cover k j := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    have h : principal k ∅ = (⊤ : (space k).Opens) := by
      rw [principal, coord, Finset.prod_empty]
      exact PrimeSpectrum.basicOpen_one
    rw [onSource, h, Scheme.Hom.preimage_top]
    exact le_antisymm (le_iInf fun j => le_iInf fun h => (Finset.notMem_empty j h).elim) le_top
  | insert a I ha ih =>
    rw [onSource, principal_inf k (insert a I), Finset.iInf_insert, Scheme.Hom.preimage_inf,
      ← principal_inf k I, Finset.iInf_insert]
    change cover k a ⊓ onSource k I = _
    rw [ih]

abbrev wordOpen {n : ℕ} (w : Word n) : (source k).Opens :=
  ∏ᶜ (cover k ∘ w)

lemma wordOpen_eq {n : ℕ} (w : Word n) : wordOpen k w = onSource k (letters w) := by
  have h (V : (source k).Opens) : V ≤ onSource k (letters w) ↔ ∀ a, V ≤ cover k (w a) := by
    rw [onSource_inf, le_iInf_iff]
    simp only [le_iInf_iff]
    constructor
    · intro hh a
      exact hh _ ((mem_letters w _).2 ⟨a, rfl⟩)
    · intro hh j hj
      obtain ⟨a, rfl⟩ := (mem_letters w j).1 hj
      exact hh a
  apply le_antisymm
  · exact (h _).2 fun a => (Pi.π (cover k ∘ w) a).le
  · exact (Pi.lift fun a => homOfLE ((h _).1 le_rfl a)).le

abbrev components (n : ℕ) (w : Word n) : ModuleCat (baseRing k) :=
  (sectionModules (projection k)).obj (op (wordOpen k w))

lemma cochains_def (n : ℕ) : (complex k).X n = ∏ᶜ (components k n) := rfl

abbrev proj (n : ℕ) (w : Word n) : (complex k).X n ⟶ components k n w :=
  Pi.π (components k n) w

def read (n : ℕ) (w : Word n) : (complex k).X n →+ L k :=
  (readSection k (letters w) (letters_nonempty w) (wordOpen_eq k w)).toAddMonoidHom.comp
    (proj k n w).hom.toAddMonoidHom

lemma read_supported (n : ℕ) (w : Word n) (a : (complex k).X n) :
    Supported (letters w) (read k n w a) :=
  (readSection_range k _ _ (wordOpen_eq k w) _).1 ⟨proj k n w a, rfl⟩

lemma read_ext (n : ℕ) {a b : (complex k).X n}
    (h : ∀ w, read k n w a = read k n w b) : a = b := by
  have hh (w : Word n) : proj k n w a = proj k n w b :=
    readSection_injective k _ _ (wordOpen_eq k w) (h w)
  have he : (ModuleCat.piIsoPi (components k n)).hom a =
      (ModuleCat.piIsoPi (components k n)).hom b := by
    funext w
    have hw := ModuleCat.piIsoPi_hom_ker_subtype (components k n) w
    exact (DFunLike.congr_fun (congrArg ModuleCat.Hom.hom hw) a).trans
      ((hh w).trans (DFunLike.congr_fun (congrArg ModuleCat.Hom.hom hw) b).symm)
  let e := ModuleCat.piIsoPi (components k n)
  have hid (x : (complex k).X n) : e.inv (e.hom x) = x :=
    DFunLike.congr_fun (congrArg ModuleCat.Hom.hom e.hom_inv_id) x
  exact (hid a).symm.trans ((congrArg (fun t => e.inv t) he).trans (hid b))

lemma read_exists (n : ℕ) (a : Word n → L k) (h : ∀ w, Supported (letters w) (a w)) :
    ∃ b : (complex k).X n, ∀ w, read k n w b = a w := by
  choose b hb using fun w => (readSection_range k _ _ (wordOpen_eq k w) (a w)).2 (h w)
  let x : ∀ w, components k n w := b
  refine ⟨(ModuleCat.piIsoPi (components k n)).inv x, fun w => ?_⟩
  have hw := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom
    (ModuleCat.piIsoPi_inv_kernel_ι (components k n) w)) x
  change proj k n w ((ModuleCat.piIsoPi (components k n)).inv x) = b w at hw
  change readSection k _ _ (wordOpen_eq k w)
    (proj k n w ((ModuleCat.piIsoPi (components k n)).inv x)) = a w
  rw [hw, hb]

abbrev cosimplicial :=
  (FormalCoproduct.cosimplicialObjectFunctor (FormalCoproduct.mk _ (cover k)).cech).obj
    (sectionModules (projection k))

open scoped Simplicial

lemma read_face (n : ℕ) (w : Word (n + 1)) (i : Fin (n + 2))
    (x : (complex k).X n) :
    read k (n+1) w ((cosimplicial k).δ i x) = read k n (w ∘ i.succAbove) x := by
  let f : wordOpen k w ⟶ wordOpen k (w ∘ i.succAbove) :=
    Pi.lift fun a => Pi.π (cover k ∘ w) (i.succAbove a)
  have h :
      (cosimplicial k).δ i ≫ proj k (n+1) w =
        proj k n (w ∘ i.succAbove) ≫ (sectionModules (projection k)).map f.op := by
    change Pi.lift _ ≫ Pi.π _ w = _
    apply Pi.lift_π
  have hh := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom h) x
  change proj k (n+1) w ((cosimplicial k).δ i x) =
    (source k).presheaf.map f.op (proj k n (w ∘ i.succAbove) x) at hh
  change readSection k _ _ (wordOpen_eq k w)
    (proj k (n+1) w ((cosimplicial k).δ i x)) = _
  rw [hh]
  exact readSection_res k (wordOpen_eq k (w ∘ i.succAbove)) (wordOpen_eq k w) f.op _

lemma read_diff (n : ℕ) (w : Word (n + 1)) (x : (complex k).X n) :
    read k (n+1) w ((complex k).d n (n+1) x) =
      ∑ i : Fin (n+2), (-1 : ℤ) ^ (i : ℕ) • read k n (w ∘ i.succAbove) x := by
  have h : (complex k).d n (n+1) =
      ∑ i : Fin (n+2), (-1 : ℤ) ^ (i : ℕ) • (cosimplicial k).δ i := by
    change (AlgebraicTopology.AlternatingCofaceMapComplex.obj (cosimplicial k)).d n (n+1) = _
    let X := cosimplicial k
    exact CochainComplex.of_d (fun i => X.obj ⦋i⦌)
      (AlgebraicTopology.AlternatingCofaceMapComplex.objD X) n
  rw [h]
  change read k (n+1) w ((∑ i : Fin (n+2), (-1 : ℤ) ^ (i : ℕ) • (cosimplicial k).δ i).hom x) = _
  have eval : (∑ i : Fin (n+2), (-1 : ℤ) ^ (i : ℕ) • (cosimplicial k).δ i).hom x =
      ∑ i : Fin (n+2), (-1 : ℤ) ^ (i : ℕ) • ((cosimplicial k).δ i).hom x := by
    rw [ModuleCat.hom_sum]
    exact (LinearMap.sum_apply _ _ _).trans (Finset.sum_congr rfl fun i _ => by
      rw [ModuleCat.hom_zsmul]
      exact LinearMap.smul_apply _ _ _)
  rw [eval]
  refine (map_sum (read k (n+1) w) _ _).trans (Finset.sum_congr rfl fun i _ => ?_)
  exact (map_zsmul (read k (n+1) w) _ _).trans
    (congrArg (fun t => (-1 : ℤ) ^ (i : ℕ) • t) (read_face k n w i x))

abbrev w0 (a : J) : Word 0 := fun _ => a
abbrev w1 (a b : J) : Word 1 := ![a,b]
abbrev w2 (a b c : J) : Word 2 := ![a,b,c]

lemma letters_w0 (a : J) : letters (w0 a) = {a} := by
  ext j; simp [mem_letters, w0, eq_comm]
lemma letters_w1 (a b : J) : letters (w1 a b) = {a,b} := by
  ext j; simp [mem_letters, Fin.exists_fin_succ, eq_comm]
lemma letters_w2 (a b c : J) : letters (w2 a b c) = {a,b,c} := by
  ext j; simp [mem_letters, Fin.exists_fin_succ, eq_comm]

lemma word0_eq (w : Word 0) : w = w0 (w 0) := by
  funext a; fin_cases a; rfl
lemma word1_eq (w : Word 1) : w = w1 (w 0) (w 1) := by
  funext a; fin_cases a <;> rfl
lemma word2_eq (w : Word 2) : w = w2 (w 0) (w 1) (w 2) := by
  funext a; fin_cases a <;> rfl

lemma read_f (a b : J) (x : (C k).X₁) :
    read k 1 (w1 a b) ((C k).f x) =
      read k 0 (w0 b) x - read k 0 (w0 a) x := by
  change read k 1 (w1 a b) ((complex k).d 0 1 x) = _
  rw [read_diff k 0 (w1 a b) x, Fin.sum_univ_two]
  have h0 : w1 a b ∘ Fin.succ = w0 b := by funext z; fin_cases z; rfl
  have h1 : w1 a b ∘ (1 : Fin 2).succAbove = w0 a := by funext z; fin_cases z; rfl
  simp [h0, h1, sub_eq_add_neg]

lemma read_g (a b c : J) (x : (C k).X₂) :
    read k 2 (w2 a b c) ((C k).g x) =
      read k 1 (w1 b c) x - read k 1 (w1 a c) x + read k 1 (w1 a b) x := by
  change read k 2 (w2 a b c) ((complex k).d 1 2 x) = _
  rw [read_diff k 1 (w2 a b c) x, Fin.sum_univ_three]
  have h0 : w2 a b c ∘ Fin.succ = w1 b c := by funext z; fin_cases z <;> rfl
  have h1 : w2 a b c ∘ (1 : Fin 3).succAbove = w1 a c := by funext z; fin_cases z <;> rfl
  have h2 : w2 a b c ∘ (2 : Fin 3).succAbove = w1 a b := by funext z; fin_cases z <;> rfl
  simp [h0, h1, h2, sub_eq_add_neg]

end Cech

section Exactness
variable (k : Type u) [Field k]

lemma exists_outside_pair (a b : J) : ∃ j : J, j ∉ ({a,b} : Finset J) := by
  fin_cases a <;> fin_cases b <;> decide

lemma laurent_coboundary (c : J → J → L k)
    (hc : ∀ a b, Supported {a,b} (c a b))
    (hδ : ∀ a b d, c b d - c a d + c a b = 0) :
    ∃ p : J → L k, (∀ i, Supported {i} (p i)) ∧ ∀ a b, c a b = p b - p a := by
  classical
  let pivot (e : J → ℤ) : J := if h : ∃ j, 0 ≤ e j then h.choose else 0
  let p (i : J) : L k := AddMonoidAlgebra.ofCoeff
    (∑ j : J, (c j i).coeff.filter (fun e => pivot e = j))
  have hp (i : J) (e : J → ℤ) : (p i).coeff e = (c (pivot e) i).coeff e := by
    change (∑ j : J, (c j i).coeff.filter (fun e => pivot e = j)) e = _
    simp only [Finsupp.finsetSum_apply, Finsupp.filter_apply]
    simp [Finset.sum_ite_eq]
  have hz (e : J → ℤ) (he : ¬ ∃ j, 0 ≤ e j) (a b : J) : (c a b).coeff e = 0 := by
    obtain ⟨j, hj⟩ := exists_outside_pair a b
    exact hc a b e ⟨j, hj, lt_of_not_ge fun h => he ⟨j, h⟩⟩
  refine ⟨p, ?_, ?_⟩
  · intro i e he
    rw [hp]
    by_cases h : ∃ j, 0 ≤ e j
    · obtain ⟨j, hj, hneg⟩ := he
      have hpos : 0 ≤ e (pivot e) := by simpa [pivot, h] using h.choose_spec
      have hne : j ≠ pivot e := fun hh => (not_lt_of_ge (hh ▸ hpos)) hneg
      exact hc (pivot e) i e ⟨j, by simpa [hne] using hj, hneg⟩
    · exact hz e h (pivot e) i
  · intro a b
    ext e
    have hh := congrArg (fun z : L k => z.coeff e) (hδ (pivot e) a b)
    change (c a b - c (pivot e) b + c (pivot e) a).coeff e = _ at hh
    simp only [AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_sub,
      AddMonoidAlgebra.coeff_zero, Finsupp.add_apply, Finsupp.sub_apply, Finsupp.zero_apply] at hh
    simp only [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, hp]
    exact eq_sub_of_add_eq (by
      calc
        (c a b).coeff e + (c (pivot e) a).coeff e =
            ((c a b).coeff e - (c (pivot e) b).coeff e + (c (pivot e) a).coeff e) +
              (c (pivot e) b).coeff e := by abel
        _ = _ := by rw [hh, zero_add])

lemma exact_ambient : (C k).Exact := by
  apply (C k).moduleCat_exact_iff.mpr
  intro z hz
  let c (a b : J) : L k := read k 1 (w1 a b) z
  have hs (a b : J) : Supported {a,b} (c a b) := by
    simpa only [c, letters_w1] using read_supported k 1 (w1 a b) z
  have hδ (a b d : J) : c b d - c a d + c a b = 0 := by
    exact (read_g k a b d z).symm.trans (by rw [hz]; exact map_zero _)
  obtain ⟨p, hp, hp'⟩ := laurent_coboundary k c hs hδ
  obtain ⟨x, hx⟩ := read_exists k 0 (fun w => p (w 0)) (fun w => by
    rw [word0_eq w, letters_w0]
    exact hp (w 0))
  refine ⟨x, read_ext k 1 (fun w => ?_)⟩
  rw [word1_eq w, read_f, hx, hx]
  exact (hp' _ _).symm

end Exactness

section Specialization
variable (k : Type u) [Field k]

abbrev baseIso := Scheme.ΓSpecIso (CommRingCat.of (Polynomial k))
abbrev fiberField := (Line k).residueField (origin k)
abbrev evaluate : baseRing k →+* fiberField k := ((Line k).Γevaluation (origin k)).hom
abbrev parameter : baseRing k := (baseIso k).inv Polynomial.X

lemma evaluate_parameter : evaluate k (parameter k) = 0 := by
  change (Line k).Γevaluation (origin k) (parameter k) = 0
  rw [(Line k).evaluation_eq_zero_iff_notMem_basicOpen (U := ⊤) (origin k) trivial,
    basicOpen_eq_of_affine]
  exact fun h => (PrimeSpectrum.mem_basicOpen _ _).mp h (by
    change Polynomial.evalRingHom (0 : k) Polynomial.X = 0
    simp)

lemma projection_app (V : (source k).Opens) (r : baseRing k) :
    (projection k).appLE ⊤ V (by simp) r =
      sourceAlgebraMap k V (homPolynomial k ((baseIso k).hom r)) := by
  have h : (affineProjection k).appTop =
      (baseIso k).hom ≫ CommRingCat.ofHom (homPolynomial k) ≫
        (Scheme.ΓSpecIso (CommRingCat.of (A k))).inv := by
    rw [Scheme.ΓSpecIso_inv_naturality, ← Category.assoc, Iso.hom_inv_id, Category.id_comp]
  have hh : (projection k).appLE ⊤ V (by simp) =
      (baseIso k).hom ≫ CommRingCat.ofHom (homPolynomial k) ≫
        (Scheme.ΓSpecIso (CommRingCat.of (A k))).inv ≫ (inc k).appLE ⊤ V (by simp) := by
    let a := (baseIso k).hom
    let b := CommRingCat.ofHom (homPolynomial k)
    let c := (Scheme.ΓSpecIso (CommRingCat.of (A k))).inv
    let d := (inc k).appLE ⊤ V (by simp)
    calc
      _ = (affineProjection k).appTop ≫ d :=
        Scheme.Hom.comp_appLE (inc k) (affineProjection k) ⊤ V (by simp)
      _ = (a ≫ b ≫ c) ≫ d := congrArg (fun f => f ≫ d) h
      _ = a ≫ b ≫ c ≫ d :=
        (Category.assoc a (b ≫ c) d).trans
          (congrArg (fun f => a ≫ f) (Category.assoc b c d))
  exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hh) r

lemma read_smul (n : ℕ) (w : Word n) (r : baseRing k) (x : (complex k).X n) :
    read k n w (r • x) =
      intoLaurent (homPolynomial k ((baseIso k).hom r)) * read k n w x := by
  change readSection k _ _ (wordOpen_eq k w) ((proj k n w).hom (r • x)) = _
  rw [map_smul]
  change readSection k _ _ (wordOpen_eq k w)
    ((projection k).appLE ⊤ (wordOpen k w) (by simp) r *
      (show Γ(source k, wordOpen k w) from proj k n w x)) = _
  rw [projection_app, map_mul]
  change readSection k _ _ (wordOpen_eq k w)
    (algebraMap (A k) Γ(source k, wordOpen k w) (homPolynomial k ((baseIso k).hom r))) * _ = _
  rw [readSection_base]
  rfl

lemma read_parameter (n : ℕ) (w : Word n) (x : (complex k).X n) :
    read k n w (parameter k • x) =
      AddMonoidAlgebra.single (indicator {0}) (1 : k) * read k n w x := by
  rw [read_smul]
  have hh : (baseIso k).hom (parameter k) = Polynomial.X :=
    DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (baseIso k).inv_hom_id) Polynomial.X
  rw [hh]
  change intoLaurent (homPolynomial k Polynomial.X) * _ = _
  simp [homPolynomial, laurent_X]

def specialExponent : J → ℤ := -indicator {1,2}
def fiberSign (a b : J) : ℤ :=
  if a = 1 ∧ b = 2 then 1 else if a = 2 ∧ b = 1 then -1 else 0

lemma pair_sign (a b : J) (h : fiberSign a b ≠ 0) : ({a,b} : Finset J) = {1,2} := by
  fin_cases a <;> fin_cases b <;> revert h <;> decide

lemma triple_sign (a b c : J)
    (h : fiberSign b c - fiberSign a c + fiberSign a b ≠ 0) :
    ({a,b,c} : Finset J) = Finset.univ := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> revert h <;> decide

lemma single_supported (I : Finset J) (e : J → ℤ) (r : k)
    (h : ∀ j, j ∉ I → 0 ≤ e j) : Supported I (AddMonoidAlgebra.single e r) := by
  classical
  rintro d ⟨j, hj, hd⟩
  have hh : e ≠ d := by
    intro he
    exact (not_lt_of_ge (h j hj)) (he.symm ▸ hd)
  simp [Ne.symm hh]

lemma supported_zsmul (I : Finset J) (a : L k) (ha : Supported I a) (n : ℤ) :
    Supported I (n • a) := by
  intro e he
  change (n • a.coeff) e = _
  rw [Finsupp.smul_apply, ha e he, smul_zero]

lemma fiber_witness :
    ∃ z : (C k).X₂, ∃ y : (C k).X₃,
      (C k).g z = parameter k • y ∧
        (read k 1 (w1 1 2) z).coeff specialExponent = 1 := by
  let oneInv : L k := AddMonoidAlgebra.single specialExponent 1
  let twoInv : L k := AddMonoidAlgebra.single (specialExponent - indicator {0}) 1
  let a (w : Word 1) : L k := fiberSign (w 0) (w 1) • oneInv
  let b (w : Word 2) : L k :=
    (fiberSign (w 1) (w 2) - fiberSign (w 0) (w 2) + fiberSign (w 0) (w 1)) • twoInv
  have ha (w : Word 1) : Supported (letters w) (a w) := by
    rw [word1_eq w, letters_w1]
    change Supported {w 0,w 1} (fiberSign (w 0) (w 1) • oneInv)
    by_cases he : fiberSign (w 0) (w 1) = 0
    · rw [he, zero_smul]
      exact fun _ _ => rfl
    · rw [pair_sign _ _ he]
      apply supported_zsmul
      apply single_supported
      intro j hj
      simp [specialExponent, indicator, hj]
  have hb (w : Word 2) : Supported (letters w) (b w) := by
    rw [word2_eq w, letters_w2]
    change Supported {w 0,w 1,w 2}
      ((fiberSign (w 1) (w 2) - fiberSign (w 0) (w 2) + fiberSign (w 0) (w 1)) • twoInv)
    by_cases he : fiberSign (w 1) (w 2) - fiberSign (w 0) (w 2) + fiberSign (w 0) (w 1) = 0
    · rw [he, zero_smul]
      exact fun _ _ => rfl
    · rw [triple_sign _ _ _ he]
      exact fun _ h => False.elim (by simp at h)
  obtain ⟨z, hz⟩ := read_exists k 1 a ha
  obtain ⟨y, hy⟩ := read_exists k 2 b hb
  refine ⟨z, y, read_ext k 2 (fun w => ?_), ?_⟩
  · rw [word2_eq w, read_g, read_parameter, hz, hz, hz, hy]
    change (_ • oneInv - _ • oneInv + _ • oneInv) =
      AddMonoidAlgebra.single (indicator {0}) (1 : k) * (_ • twoInv)
    rw [← sub_smul, ← add_smul, mul_smul_comm]
    congr 1
    dsimp only [oneInv, twoInv]
    rw [AddMonoidAlgebra.single_mul_single, one_mul]
    congr 1
    abel
  · rw [hz]
    change ((fiberSign 1 2) • oneInv).coeff specialExponent = _
    have h : fiberSign 1 2 = 1 := by decide
    simp [h, oneInv]

def scalarInFiber : k →+* fiberField k :=
  (evaluate k).comp ((baseIso k).inv.hom.comp Polynomial.C)

lemma evaluate_coeff (r : Polynomial k) :
    evaluate k ((baseIso k).inv r) = scalarInFiber k (r.coeff 0) := by
  let f : Polynomial k →+* fiberField k := (evaluate k).comp (baseIso k).inv.hom
  have hh : f = (scalarInFiber k).comp (Polynomial.evalRingHom 0) := by
    apply Polynomial.ringHom_ext
    · intro c
      simp [f, scalarInFiber]
    · change evaluate k (parameter k) = _
      simp [evaluate_parameter]
  exact (DFunLike.congr_fun hh r).trans (congrArg (scalarInFiber k) r.coeff_zero_eq_eval_zero.symm)

lemma laurent_monomial (n : ℕ) (a : k) :
    intoLaurent (homPolynomial k (Polynomial.monomial n a)) =
      AddMonoidAlgebra.single (n • indicator {0}) a := by
  rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_mul, map_pow, map_pow]
  have ha : intoLaurent (homPolynomial k (Polynomial.C a)) = AddMonoidAlgebra.single 0 a := by
    rw [show homPolynomial k (Polynomial.C a) = MvPolynomial.C a by simp [homPolynomial]]
    change AddMonoidAlgebra.mapDomain exponent (AddMonoidAlgebra.single 0 a) = _
    rw [AddMonoidAlgebra.mapDomain_single, map_zero]
  rw [ha, show homPolynomial k Polynomial.X = MvPolynomial.X 0 by simp [homPolynomial]]
  rw [← show coord (k := k) {0} = MvPolynomial.X 0 by simp [coord], laurent_coord_pow,
    AddMonoidAlgebra.single_mul_single, zero_add, mul_one]

lemma special_coeff_mul (r : Polynomial k) (a : L k) (ha : Supported {1,2} a) :
    (intoLaurent (homPolynomial k r) * a).coeff specialExponent =
      r.coeff 0 * a.coeff specialExponent := by
  classical
  induction r using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, add_mul, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
      Polynomial.coeff_add, hp, hq]
  | monomial n b =>
    rw [laurent_monomial, mul_comm, AddMonoidAlgebra.coeff_mul_single_apply]
    cases n with
    | zero => simp [mul_comm]
    | succ n =>
      have hh : (specialExponent + -((n+1) • indicator {0})) 0 < 0 := by
        simp [specialExponent, indicator]
        omega
      rw [ha _ ⟨0, by decide, hh⟩, zero_mul]
      simp

abbrev extendFiber := ModuleCat.extendScalars (evaluate k)
abbrev restrictFiber := ModuleCat.restrictScalars (evaluate k)
abbrev fiberUnit := (ModuleCat.extendRestrictScalarsAdj (evaluate k)).unit
abbrev targetModule := ModuleCat.of (fiberField k) (fiberField k)

def detector : (C k).X₂ ⟶ (restrictFiber k).obj (targetModule k) := by
  let φ (x : (C k).X₂) : (restrictFiber k).obj (targetModule k) :=
    scalarInFiber k ((read k 1 (w1 1 2) x).coeff specialExponent)
  refine ModuleCat.ofHom (X := (C k).X₂) (Y := (restrictFiber k).obj (targetModule k))
    { toFun := φ
      map_add' := fun x y => by
        change (scalarInFiber k) ((read k 1 (w1 1 2) (x + y)).coeff specialExponent) =
          scalarInFiber k ((read k 1 (w1 1 2) x).coeff specialExponent) +
            scalarInFiber k ((read k 1 (w1 1 2) y).coeff specialExponent)
        rw [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, map_add]
      map_smul' := ?_ }
  intro r x
  change (show fiberField k from φ (r • x)) =
    evaluate k r * (show fiberField k from φ x)
  dsimp [φ]
  rw [read_smul, special_coeff_mul, map_mul]
  · have h : (baseIso k).inv ((baseIso k).hom r) = r :=
      DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (baseIso k).hom_inv_id) r
    rw [← evaluate_coeff, h]
  · simpa only [letters_w1] using read_supported k 1 (w1 1 2) x

lemma detector_zero : (C k).f ≫ detector k = 0 := by
  apply ModuleCat.hom_ext
  ext x
  change scalarInFiber k ((read k 1 (w1 1 2) ((C k).f x)).coeff specialExponent) = 0
  rw [read_f]
  have h1 := read_supported k 0 (w0 1) x
  have h2 := read_supported k 0 (w0 2) x
  rw [letters_w0] at h1 h2
  simp only [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply,
    h1 specialExponent ⟨2, by decide, by decide⟩,
    h2 specialExponent ⟨1, by decide, by decide⟩, sub_zero, map_zero]

end Specialization

section Conclusion
variable (k : Type u) [Field k]

lemma not_exact_special : ¬ ((C k).map (extendFiber k)).Exact := by
  obtain ⟨z, y, hz, hcoef⟩ := fiber_witness k
  let Adj := ModuleCat.extendRestrictScalarsAdj.{u,u,u} (evaluate k)
  let μ : (extendFiber k).obj (C k).X₂ ⟶ targetModule k :=
    (Adj.homEquiv (C k).X₂ (targetModule k)).symm (detector k)
  have hμ : Adj.unit.app (C k).X₂ ≫ (restrictFiber k).map μ = detector k := by
    exact (Adj.homEquiv_unit (X := (C k).X₂) (Y := targetModule k) (f := μ)).symm.trans
      ((Adj.homEquiv _ _).apply_symm_apply _)
  have hμf : (extendFiber k).map (C k).f ≫ μ = 0 := by
    apply (Adj.homEquiv (C k).X₁ (targetModule k)).injective
    rw [Adj.homEquiv_naturality_left, Adj.homEquiv_unit, hμ, detector_zero]
    rw [Adj.homEquiv_unit]
    change _ = _ ≫ (restrictFiber k).map 0
    simp
  let z' : (extendFiber k).obj (C k).X₂ := Adj.unit.app (C k).X₂ z
  have hc : (extendFiber k).map (C k).g z' = 0 := by
    have naturality := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom
      (Adj.unit.naturality (C k).g)) z
    change Adj.unit.app (C k).X₃ ((C k).g z) = (extendFiber k).map (C k).g z' at naturality
    rw [← naturality, hz, map_smul]
    change evaluate k (parameter k) • (show (extendFiber k).obj (C k).X₃ from
      Adj.unit.app (C k).X₃ y) = 0
    rw [evaluate_parameter, zero_smul]
  intro he
  obtain ⟨w, hw⟩ := (((C k).map (extendFiber k)).moduleCat_exact_iff.mp he) z' hc
  have h1 := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom hμ) z
  change μ z' = scalarInFiber k ((read k 1 (w1 1 2) z).coeff specialExponent) at h1
  rw [hcoef, map_one] at h1
  have h0 := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom hμf) w
  change (extendFiber k).map (C k).f w = z' at hw
  change μ ((extendFiber k).map (C k).f w) = 0 at h0
  rw [hw] at h0
  exact one_ne_zero (h1.symm.trans h0)

def cechIso : cechAt (projection k) (cover k) 1 ≅ C k :=
  (complex k).isoSc' 0 1 2 (CochainComplex.prev_nat_succ 0) (CochainComplex.next ℕ 1)

end Conclusion

end Counter371296

open Counter371296 OMA.S_mo_371296

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_371296.main) := by
  intro hm
  let k := ULift ℚ
  let S := cechAt (projection k) (cover k) 1
  have hzero : IsZero S.homology :=
    (S.exact_iff_isZero_homology).mp
      ((ShortComplex.exact_iff_of_iso (cechIso k)).mpr (exact_ambient k))
  have hi := hm k (source k) (projection k) 1 3 (cover k) (cover_affine k) (cover_top k)
    (fun s _ => Functor.map_isZero _ hzero) (origin k)
  haveI : IsIso (cohomologyComparison (evaluate k) S) := hi
  have htarget : IsZero (S.map (extendFiber k)).homology :=
    ((extendFiber k).map_isZero hzero).of_iso
      (asIso (cohomologyComparison (evaluate k) S)).symm
  exact not_exact_special k
    ((ShortComplex.exact_iff_of_iso ((extendFiber k).mapShortComplex.mapIso (cechIso k))).mp
      ((S.map (extendFiber k)).exact_iff_isZero_homology.mpr htarget))
