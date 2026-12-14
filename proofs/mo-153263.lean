import OMAStatements.S_mo_153263

/-
Crux: affine contraction over the neighborhood of one closed point.
private theorem affine_contraction_chart
    {k A : Type u} [Field k] [CommRing A] [Algebra k A] (e : A →ₐ[k] k)
    {R : CommRingCat.{u}} (κ : k →+* R) {S₀ S : Scheme.{u}}
    [CompactSpace S] [QuasiSeparatedSpace S]
    (i : S₀ ⟶ S) [IsClosedImmersion i] (hi : IsHomeomorph i)
    (p : S ⟶ Spec (CommRingCat.of A)) [LocallyOfFiniteType p]
    (π₀ : S₀ ⟶ Spec R) (U : (Spec R).Opens) [IsIso (π₀ ∣_ U)]
    (m : Spec R) (hm : IsClosed ({m} : Set (Spec R))) (hU : (U : Set (Spec R))ᶜ = {m})
    (hft : κ.FiniteType)
    (hp : i ≫ p = π₀ ≫ Spec.map (CommRingCat.ofHom (κ.comp e.toRingHom))) :
    ∃ (D : CommRingCat.{u}) (π : S ⟶ Spec D) (j : Spec R ⟶ Spec D)
      (q : Spec D ⟶ Spec (CommRingCat.of A)) (V : (Spec D).Opens),
      IsFinite j ∧ IsHomeomorph j ∧ LocallyOfFiniteType q ∧ j ⁻¹ᵁ V = U ∧
      IsIso (π ∣_ V) ∧ i ≫ π = π₀ ≫ j ∧ π ≫ q = p ∧
      j ≫ q = Spec.map (CommRingCat.ofHom (κ.comp e.toRingHom))
-/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open OMA.S_mo_153263
universe u

private theorem augmentation_surjective {k A : Type u} [Field k] [CommRing A]
    [Algebra k A] (e : A →ₐ[k] k) : Function.Surjective e :=
  fun a => ⟨algebraMap k A a, e.commutes a⟩

private theorem augmentation_ker_nilpotent {k A : Type u} [Field k] [CommRing A]
    [Algebra k A] [IsLocalRing A] [IsArtinianRing A] (e : A →ₐ[k] k) :
    IsNilpotent (RingHom.ker e.toRingHom) := by
  have hk := RingHom.ker_isMaximal_of_surjective e.toRingHom (augmentation_surjective e)
  have h := IsArtinianRing.isNilpotent_jacobson_bot (R := A)
  rw [IsLocalRing.jacobson_eq_maximalIdeal _ bot_ne_top, ← IsLocalRing.eq_maximalIdeal hk] at h
  exact h

private theorem augmentation_closed {k A : Type u} [Field k] [CommRing A]
    [Algebra k A] (e : A →ₐ[k] k) :
    IsClosedImmersion (Spec.map (CommRingCat.ofHom e.toRingHom)) := by
  exact IsClosedImmersion.spec_of_surjective _ (augmentation_surjective e)

private theorem augmentation_spec_surjective {k A : Type u} [Field k] [CommRing A]
    [Algebra k A] [IsLocalRing A] [IsArtinianRing A] (e : A →ₐ[k] k) :
    Surjective (Spec.map (CommRingCat.ofHom e.toRingHom)) := by
  have hsub : Subsingleton (PrimeSpectrum A) := ⟨fun a b => by
    apply PrimeSpectrum.ext
    have ha : a.asIdeal.IsMaximal := Ideal.isMaximal_of_isPrime _
    have hb : b.asIdeal.IsMaximal := Ideal.isMaximal_of_isPrime _
    exact (IsLocalRing.eq_maximalIdeal ha).trans (IsLocalRing.eq_maximalIdeal hb).symm⟩
  constructor
  intro y
  exact ⟨default, hsub.elim _ y⟩

private theorem fiber_homeomorph {k A : Type u} [Field k] [CommRing A] [Algebra k A]
    [IsLocalRing A] [IsArtinianRing A] {e : A →ₐ[k] k}
    {X X' : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)}
    {p' : X' ⟶ Spec (CommRingCat.of A)} {f : X ⟶ X'}
    (h : IsPullback f p p' (Spec.map (CommRingCat.ofHom e.toRingHom))) :
    IsHomeomorph fun x => f x := by
  haveI : IsClosedImmersion f :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @IsClosedImmersion)
      h.flip (augmentation_closed e)
  haveI : Surjective f :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @Surjective)
      h.flip (augmentation_spec_surjective e)
  exact isHomeomorph_iff_isEmbedding_surjective.mpr
    ⟨f.isClosedEmbedding.isEmbedding, AlgebraicGeometry.Surjective.surj (f := f)⟩

private theorem pureDimension_homeomorph {T T' : Type u} [TopologicalSpace T]
    [TopologicalSpace T'] (h : T ≃ₜ T') (n : ℕ) (hp : PureDimension T n) :
    PureDimension T' n := by
  refine ⟨hp.1.map h, fun Z hZ => ?_⟩
  have hpre : h ⁻¹' Z ∈ irreducibleComponents T :=
    preimage_mem_irreducibleComponents hZ h.isOpenEmbedding (by
      have hZ' : IsIrreducible Z := hZ.1
      simpa [h.surjective.range_eq] using hZ'.nonempty)
  let e : (h ⁻¹' Z : Set T) ≃ₜ Z := h.subtype (fun _ => Iff.rfl)
  exact (e.isHomeomorph.topologicalKrullDim_eq e).symm.trans (hp.2 _ hpre)

private theorem eq_pow_of_nilpotent_sub {R : Type*} [CommRing R] {x y : R}
    {m n : ℕ} (hm : x ^ m * (y - x) = 0) (hn : (y - x) ^ n = 0)
    {N : ℕ} (hN : m + n ≤ N) : y ^ N = x ^ N := by
  let d := y - x
  have hy : d + x = y := by dsimp [d]; ring
  rw [← hy, add_pow, Finset.sum_eq_single 0]
  · simp
  · intro j hj hj0
    have hjN : j ≤ N := by simpa using hj
    by_cases hnj : n ≤ j
    · have hd : d ^ j = 0 := pow_eq_zero_of_le hnj hn
      simp [hd]
    · have hmj : m ≤ N - j := by omega
      have heq : x ^ (N - j) * d ^ j = 0 := by
        calc
          x ^ (N - j) * d ^ j = x ^ (N - j - m) * x ^ m * (d ^ (j - 1) * d) := by
            rw [← pow_add, Nat.sub_add_cancel hmj, ← pow_succ,
              Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hj0)]
          _ = (x ^ m * d) * (x ^ (N - j - m) * d ^ (j - 1)) := by ring
          _ = 0 := by rw [hm, zero_mul]
      rw [mul_comm (d ^ j), heq, zero_mul]
  · simp

private theorem lift_pow_of_cleared_denominator {R R₀ L : Type*} [CommRing R] [CommRing R₀]
    [CommRing L] [Algebra R L] (φ : R →+* R₀) {x a : R} {y d : L} {m n : ℕ}
    (hd : d = y - algebraMap R L x) (hn : d ^ n = 0) (hn' : 0 < n)
    (ha : d * (algebraMap R L x) ^ m = algebraMap R L a) (ha₀ : φ a = 0)
    {N : ℕ} (hN : (m + 1) * n ≤ N) :
    ∃ z : R, algebraMap R L z = y ^ N ∧ φ z = (φ x) ^ N := by
  have hy' : d + algebraMap R L x = y := by rw [hd]; ring
  let z := ∑ j ∈ Finset.range (N + 1), if j < n then x ^ (N - (m + 1) * j) * a ^ j *
      (N.choose j : R) else 0
  refine ⟨z, ?_, ?_⟩
  · rw [show z = _ from rfl, map_sum, ← hy', add_pow]
    apply Finset.sum_congr rfl
    intro j hj
    by_cases hjn : j < n
    · have hle : (m + 1) * j ≤ N :=
        (Nat.mul_le_mul_left (m + 1) hjn.le).trans hN
      have hexp : N - (m + 1) * j + m * j = N - j := by
        rw [Nat.add_mul, one_mul] at hle ⊢
        omega
      simp only [if_pos hjn, map_mul, map_pow, map_natCast, ← ha, mul_pow, ← pow_mul]
      calc
        algebraMap R L x ^ (N - (m + 1) * j) *
            (d ^ j * algebraMap R L x ^ (m * j)) * (N.choose j : L) =
          d ^ j * algebraMap R L x ^ (N - (m + 1) * j + m * j) * (N.choose j : L) := by
            rw [pow_add]; ring
        _ = _ := by rw [hexp]
    · have hj : d ^ j = 0 := pow_eq_zero_of_le (Nat.le_of_not_gt hjn) hn
      simp [hjn, hj]
  · rw [show z = _ from rfl, map_sum, Finset.sum_eq_single 0]
    · simp [hn']
    · intro j hj hj₀
      by_cases hjn : j < n <;> simp [hjn, ha₀, zero_pow hj₀]
    · simp

private theorem lift_pow_of_localization {R R₀ L L₀ : Type*} [CommRing R] [CommRing R₀]
    [CommRing L] [CommRing L₀] [Algebra R L] [Algebra R₀ L₀]
    (φ : R →+* R₀) (ψ : L →+* L₀)
    (hcomm : ∀ a : R, ψ (algebraMap R L a) = algebraMap R₀ L₀ (φ a))
    (hker : ∀ z : L, ψ z = 0 → IsNilpotent z)
    {x : R} [IsLocalization.Away x L] [IsLocalization.Away (φ x) L₀]
    {y : L} (hy : ψ y = algebraMap R₀ L₀ (φ x)) :
    ∃ M : ℕ, ∀ N ≥ M, ∃ z : R, algebraMap R L z = y ^ N ∧ φ z = (φ x) ^ N := by
  let d : L := y - algebraMap R L x
  have hd : ψ d = 0 := by simp [d, hcomm, hy]
  obtain ⟨n, hn⟩ := hker d hd
  obtain ⟨m, a, ha⟩ := IsLocalization.Away.surj x d
  have haz : algebraMap R₀ L₀ (φ a) = algebraMap R₀ L₀ 0 := by
    simpa only [map_mul, map_pow, hcomm, hd, zero_mul, map_zero] using
      (congrArg ψ ha).symm
  obtain ⟨l, hl⟩ := IsLocalization.Away.exists_of_eq (φ x) haz
  refine ⟨(m + l + 1) * (n + 1), fun N hN => ?_⟩
  apply lift_pow_of_cleared_denominator φ (a := a * x ^ l) (n := n + 1) (m := m + l)
    (d := d) rfl (by rw [pow_succ, hn, zero_mul]) (Nat.succ_pos _) _ _ hN
  · rw [pow_add, ← mul_assoc, ha, map_mul, map_pow]
  · simpa [mul_comm] using hl


private abbrev res {S : Scheme.{u}} {U V : S.Opens} (h : V ≤ U) :
    Γ(S, U) ⟶ Γ(S, V) := S.presheaf.map (homOfLE h).op

private theorem res_comp {S : Scheme.{u}} {U V W : S.Opens} (h : V ≤ U) (h' : W ≤ V) :
    res h ≫ res h' = res (h'.trans h) := by
  rw [← Functor.map_comp]
  rfl

private theorem res_res {S : Scheme.{u}} {U V W : S.Opens} (h : V ≤ U) (h' : W ≤ V)
    (a : Γ(S, U)) : res h' (res h a) = res (h'.trans h) a :=
  congrArg (fun f : Γ(S, U) ⟶ Γ(S, W) => f a) (res_comp h h')

private theorem res_injective_of_eq {S : Scheme.{u}} {U V : S.Opens} (h : U = V) :
    Function.Injective (res h.ge) := by
  subst V
  simpa [res] using (Function.injective_id : Function.Injective (id : Γ(S, U) → Γ(S, U)))

private theorem res_app {S₀ S : Scheme.{u}} (i : S₀ ⟶ S) {U V : S.Opens} (h : V ≤ U)
    (a : Γ(S, U)) : i.app V (res h a) = res (i.preimage_mono h) (i.app U a) := by
  exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (i.naturality (homOfLE h).op)) a

private theorem opens_preimage_injective {S₀ S : Scheme.{u}} (i : S₀ ⟶ S)
    (hi : Function.Surjective i) : Function.Injective (fun U : S.Opens => i ⁻¹ᵁ U) := by
  intro U V h
  apply SetLike.coe_injective
  exact Set.preimage_injective.mpr hi (congrArg (fun W : S₀.Opens => (W : Set S₀)) h)

private theorem nilpotent_of_app_zero {S₀ S : Scheme.{u}} (i : S₀ ⟶ S)
    (hi : Function.Surjective i) {U : S.Opens} (hU : IsCompact (U : Set S))
    (a : Γ(S, U)) (ha : i.app U a = 0) : IsNilpotent a := by
  apply (S.isNilpotent_iff_basicOpen_eq_bot_of_isCompact hU a).mpr
  apply opens_preimage_injective i hi
  change i ⁻¹ᵁ S.basicOpen a = i ⁻¹ᵁ ⊥
  rw [i.preimage_basicOpen, ha, S₀.basicOpen_zero]
  rfl

private theorem basicOpen_of_lift {S₀ S : Scheme.{u}} (i : S₀ ⟶ S)
    (hi : Function.Surjective i) {U W : S.Opens} {r : Γ(S₀, ⊤)}
    (hW : i ⁻¹ᵁ W = S₀.basicOpen r) {a : Γ(S, U)}
    (ha : i.app U a = res le_top r) : S.basicOpen a = U ⊓ W := by
  apply opens_preimage_injective i hi
  change i ⁻¹ᵁ S.basicOpen a = i ⁻¹ᵁ (U ⊓ W)
  rw [i.preimage_basicOpen, ha, S₀.basicOpen_res, i.preimage_inf, hW]

private theorem exists_eventual_local_lifts {S₀ S : Scheme.{u}} (i : S₀ ⟶ S)
    (hi : Function.Surjective i) {U W : S.Opens} (hU : IsAffineOpen U)
    (r : Γ(S₀, ⊤)) (s : Γ(S, W)) (hs : i.app W s = res le_top r)
    (x : Γ(S, U)) (hx : i.app U x = res le_top r) (hD : S.basicOpen x ≤ W)
    (hU₀ : IsAffineOpen (i ⁻¹ᵁ U)) :
    ∃ M : ℕ, ∀ N ≥ M, ∃ z : Γ(S, U),
      res (S.basicOpen_le x) z = (res hD s) ^ N ∧ i.app U z = (res le_top r) ^ N := by
  let D := S.basicOpen x
  let D₀ := S₀.basicOpen (i.app U x)
  have he : i ⁻¹ᵁ D = D₀ := i.preimage_basicOpen x
  let l : D₀ ≤ i ⁻¹ᵁ D := he.ge
  let ψ : Γ(S, D) ⟶ Γ(S₀, D₀) := i.appLE D D₀ l
  haveI := hU.isLocalization_basicOpen x
  haveI := hU₀.isLocalization_basicOpen (i.app U x)
  have hcomm (a : Γ(S, U)) : ψ (res (S.basicOpen_le x) a) =
      res (S₀.basicOpen_le (i.app U x)) (i.app U a) := by
    have h : res (S.basicOpen_le x) ≫ ψ = i.app U ≫
        res (S₀.basicOpen_le (i.app U x)) := by
      dsimp [ψ, res]
      rw [i.map_appLE]
      simpa only [i.appLE_eq_app] using (i.appLE_map (U := U) (V := i ⁻¹ᵁ U)
        le_rfl (homOfLE (S₀.basicOpen_le (i.app U x))).op).symm
    exact congrArg (fun f : Γ(S, U) ⟶ Γ(S₀, D₀) => f a) h
  have hψ (a : Γ(S, D)) : ψ a = res l (i.app D a) := by
    have h : ψ = i.app D ≫ res l := by
      dsimp [ψ, res]
      rw [← i.appLE_eq_app, i.appLE_map]
    exact congrArg (fun f : Γ(S, D) ⟶ Γ(S₀, D₀) => f a) h
  have hker (a : Γ(S, D)) (ha : ψ a = 0) : IsNilpotent a := by
    apply nilpotent_of_app_zero i hi (hU.basicOpen x).isCompact a
    rw [hψ] at ha
    apply res_injective_of_eq he
    simpa only [map_zero] using ha
  have hy : ψ (res hD s) = res (S₀.basicOpen_le (i.app U x)) (i.app U x) := by
    calc
      ψ (res hD s) = res (show D₀ ≤ i ⁻¹ᵁ W from l.trans (i.preimage_mono hD)) (res le_top r) := by
        rw [hψ, res_app, hs, res_res]
      _ = res (S₀.basicOpen_le (i.app U x)) (res le_top r) := by rw [res_res, res_res]
      _ = _ := congrArg (fun a : Γ(S₀, i ⁻¹ᵁ U) => res (S₀.basicOpen_le (i.app U x)) a) hx.symm
  obtain ⟨M, hM⟩ := lift_pow_of_localization (i.app U).hom ψ.hom hcomm hker hy
  refine ⟨M, fun N hN => ?_⟩
  obtain ⟨z, hz, hz₀⟩ := hM N hN
  exact ⟨z, hz, hz₀.trans (congrArg (fun a : Γ(S₀, i ⁻¹ᵁ U) => a ^ N) hx)⟩

private theorem eventual_eq_of_agree_on_basicOpen {S : Scheme.{u}} [QuasiSeparatedSpace S]
    {E : S.Opens} (hE : IsCompact (E : Set S)) {a b : Γ(S, E)}
    (h : res (S.basicOpen_le a) a = res (S.basicOpen_le a) b)
    (hsub : IsNilpotent (b - a)) : ∃ M : ℕ, ∀ N ≥ M, b ^ N = a ^ N := by
  haveI := isLocalization_basicOpen_of_qcqs hE (IsQuasiSeparated.of_quasiSeparatedSpace _) a
  obtain ⟨m, hm⟩ := IsLocalization.Away.exists_of_eq a h
  obtain ⟨n, hn⟩ := hsub
  refine ⟨m + n, fun N hN => eq_pow_of_nilpotent_sub ?_ hn hN⟩
  rw [mul_sub, hm, sub_self]

private theorem glue_pow_sections {S₀ S : Scheme.{u}} [QuasiSeparatedSpace S]
    (i : S₀ ⟶ S) (hi : Function.Surjective i) {ι : Type u} [Fintype ι]
    (U : ι → S.Opens) (hU : ∀ t, IsCompact (U t : Set S))
    (hcover : iSup U = ⊤) {W : S.Opens} {r : Γ(S₀, ⊤)} (hW : i ⁻¹ᵁ W = S₀.basicOpen r)
    (s : Γ(S, W)) (z : ∀ t, Γ(S, U t))
    (hz₀ : ∀ t, i.app (U t) (z t) = res le_top r)
    (hz : ∀ t, res (inf_le_left : U t ⊓ W ≤ U t) (z t) = res inf_le_right s) :
    ∃ (N : ℕ) (b : Γ(S, ⊤)), 0 < N ∧ i.appTop b = r ^ N := by
  classical
  have compat (t u : ι) : ∃ M : ℕ, ∀ N ≥ M,
      res (inf_le_left : U t ⊓ U u ≤ U t) (z t) ^ N =
        res (inf_le_right : U t ⊓ U u ≤ U u) (z u) ^ N := by
    let E := U t ⊓ U u
    let a : Γ(S, E) := res inf_le_left (z t)
    let b : Γ(S, E) := res inf_le_right (z u)
    have ha : i.app E a = res le_top r := by rw [show a = res _ _ from rfl, res_app, hz₀, res_res]
    have hb : i.app E b = res le_top r := by rw [show b = res _ _ from rfl, res_app, hz₀, res_res]
    have he : IsCompact (E : Set S) := (hU t).inter_of_isOpen (hU u) (U t).isOpen (U u).isOpen
    have hD : S.basicOpen a = E ⊓ W := basicOpen_of_lift i hi hW ha
    have ht : S.basicOpen a ≤ U t ⊓ W := by rw [hD]; exact inf_le_inf inf_le_left le_rfl
    have hu : S.basicOpen a ≤ U u ⊓ W := by rw [hD]; exact inf_le_inf inf_le_right le_rfl
    have hDab : res (S.basicOpen_le a) b = res (S.basicOpen_le a) a := by
      calc
        res (S.basicOpen_le a) b = res hu (res (inf_le_left : U u ⊓ W ≤ U u) (z u)) := by
          dsimp [b]; rw [res_res, res_res]
        _ = res ht (res (inf_le_left : U t ⊓ W ≤ U t) (z t)) := by
          rw [hz, hz, res_res, res_res]
        _ = _ := by dsimp [a]; rw [res_res, res_res]
    have hnil : IsNilpotent (b - a) :=
      nilpotent_of_app_zero i hi he _ (by rw [map_sub, ha, hb, sub_self])
    obtain ⟨M, hM⟩ := eventual_eq_of_agree_on_basicOpen he hDab.symm hnil
    exact ⟨M, fun N hN => (hM N hN).symm⟩
  choose m hm using compat
  let N := Finset.univ.sup (fun ij : ι × ι => m ij.1 ij.2) + 1
  have hN : 0 < N := Nat.succ_pos _
  have hcompat : TopCat.Presheaf.IsCompatible S.presheaf U (fun t => z t ^ N) := by
    intro t u
    change res (inf_le_left : U t ⊓ U u ≤ U t) (z t ^ N) =
      res (inf_le_right : U t ⊓ U u ≤ U u) (z u ^ N)
    rw [map_pow, map_pow]
    exact hm t u N ((Finset.le_sup (f := fun ij : ι × ι => m ij.1 ij.2)
      (Finset.mem_univ (t, u))).trans (Nat.le_succ _))
  obtain ⟨b, hb, _⟩ := S.sheaf.existsUnique_gluing' U ⊤ (fun _ => homOfLE le_top)
    hcover.ge (fun t => z t ^ N) hcompat
  have hcover₀ : (⨆ t, i ⁻¹ᵁ U t) = ⊤ := by rw [← i.preimage_iSup, hcover, i.preimage_top]
  refine ⟨N, b, hN, S₀.sheaf.eq_of_locally_eq' (fun t => i ⁻¹ᵁ U t) ⊤
    (fun _ => homOfLE le_top) hcover₀.ge _ _ ?_⟩
  intro t
  change res le_top (i.appTop b) = res le_top (r ^ N)
  have hloc := res_app i (le_top : U t ≤ ⊤) b
  change i.app (U t) (res le_top b) = res le_top (i.appTop b) at hloc
  rw [← hloc, map_pow]
  have ht : res le_top b = z t ^ N := hb t
  rw [ht, map_pow, hz₀]

private theorem exists_pow_lift_on_affine_open {S₀ S : Scheme.{u}}
    [CompactSpace S] [QuasiSeparatedSpace S] (i : S₀ ⟶ S) [IsClosedImmersion i]
    (hi : Function.Surjective i) {r : Γ(S₀, ⊤)} {W : S.Opens}
    (hW : IsAffineOpen W) (hWr : i ⁻¹ᵁ W = S₀.basicOpen r) :
    ∃ (N : ℕ) (b : Γ(S, ⊤)), 0 < N ∧ i.appTop b = r ^ N := by
  classical
  obtain ⟨s, hs⟩ := i.app_surjective W hW (res le_top r)
  have hbasis : Opens.IsBasis (Set.range (Subtype.val : S.affineOpens → S.Opens)) := by
    simpa only [Subtype.range_coe] using S.isBasis_affineOpens
  obtain ⟨ι, hι, A, hcover⟩ := hbasis.exists_iSup_eq_of_isCompact ⊤ CompactSpace.isCompact_univ
  letI := Fintype.ofFinite ι
  let U : ι → S.Opens := fun t => (A t).1
  have hU (t : ι) : IsAffineOpen (U t) := (A t).2
  have localLift (t : ι) : ∃ M : ℕ, ∀ N ≥ M, ∃ z : Γ(S, U t),
      res (inf_le_left : U t ⊓ W ≤ U t) z = res inf_le_right (s ^ N) ∧
        i.app (U t) z = res le_top (r ^ N) := by
    obtain ⟨x, hx⟩ := i.app_surjective (U t) (hU t) (res le_top r)
    have hD : S.basicOpen x = U t ⊓ W := basicOpen_of_lift i hi hWr hx
    obtain ⟨M, hM⟩ := exists_eventual_local_lifts i hi (hU t) r s hs x hx
      (hD.le.trans inf_le_right) ((hU t).preimage i)
    refine ⟨M, fun N hN => ?_⟩
    obtain ⟨z, hz, hz₀⟩ := hM N hN
    refine ⟨z, ?_, ?_⟩
    · refine res_injective_of_eq hD.symm (a₁ := res (inf_le_left : U t ⊓ W ≤ U t) z)
        (a₂ := res inf_le_right (s ^ N)) ?_
      rw [res_res, res_res, map_pow]
      exact hz
    · rw [map_pow]
      exact hz₀
  choose M hM using localLift
  let N := Finset.univ.sup M + 1
  have hN : 0 < N := Nat.succ_pos _
  have hM' (t : ι) := hM t N ((Finset.le_sup (Finset.mem_univ t)).trans (Nat.le_succ _))
  choose z hz hz₀ using hM'
  have hWN : i ⁻¹ᵁ W = S₀.basicOpen (r ^ N) := by rw [S₀.basicOpen_pow r hN, hWr]
  obtain ⟨K, b, hK, hb⟩ := glue_pow_sections i hi U (fun t => (hU t).isCompact)
    hcover.symm hWN (s ^ N) z hz₀ hz
  exact ⟨N * K, b, Nat.mul_pos hN hK, hb.trans (pow_mul r N K).symm⟩

private theorem separated_of_surjective_universallyClosed {S T B : Scheme.{u}}
    (i : S ⟶ T) (g : T ⟶ B) [Surjective i] [UniversallyClosed i]
    [IsSeparated (i ≫ g)] : IsSeparated g := by
  let d : pullback (i ≫ g) (i ≫ g) ⟶ pullback g g :=
    pullback.map (i ≫ g) (i ≫ g) g g i i (𝟙 B) (by simp) (by simp)
  haveI : UniversallyClosed d := MorphismProperty.pullback_map
    (P := @UniversallyClosed) (inferInstance : UniversallyClosed i) inferInstance rfl rfl
  have hc : pullback.diagonal (i ≫ g) ≫ d = i ≫ pullback.diagonal g := by
    apply pullback.hom_ext <;>
      simp only [d, pullback.map, pullback.diagonal, Category.assoc, pullback.lift_fst,
        pullback.lift_snd, pullback.lift_fst_assoc, pullback.lift_snd_assoc,
        Category.id_comp, Category.comp_id]
  constructor
  apply IsClosedImmersion.of_isPreimmersion
  have h := d.isClosedMap _ (pullback.diagonal (i ≫ g)).isClosedEmbedding.isClosed_range
  have he : (fun x => d x) '' Set.range (fun x => pullback.diagonal (i ≫ g) x) =
      Set.range (fun x => pullback.diagonal g x) := by
    rw [← Set.range_comp]
    change Set.range (fun x => (pullback.diagonal (i ≫ g) ≫ d) x) = _
    rw [hc]
    change Set.range ((fun x => pullback.diagonal g x) ∘ (fun x => i x)) = _
    rw [Set.range_comp, (AlgebraicGeometry.Surjective.surj (f := i)).range_eq, Set.image_univ]
  exact he ▸ h

private theorem universallyClosed_of_surjective_source {S₀ S T₀ T : Scheme.{u}}
    (i : S₀ ⟶ S) (g : S ⟶ T) (g₀ : S₀ ⟶ T₀) (j : T₀ ⟶ T)
    [Surjective i] [UniversallyClosed g₀] [UniversallyClosed j]
    (h : i ≫ g = g₀ ≫ j) : UniversallyClosed g := by
  haveI : UniversallyClosed (i ≫ g) := h.symm ▸ inferInstanceAs (UniversallyClosed (g₀ ≫ j))
  exact UniversallyClosed.of_comp_surjective i g

private theorem proper_of_surjective_source {S₀ S T₀ T B : Scheme.{u}}
    (i : S₀ ⟶ S) (g : S ⟶ T) (g₀ : S₀ ⟶ T₀) (j : T₀ ⟶ T)
    (p : S ⟶ B) (q : T ⟶ B) [Surjective i] [IsProper g₀] [UniversallyClosed j]
    [IsSeparated p] [LocallyOfFiniteType p]
    (h : i ≫ g = g₀ ≫ j) (h' : g ≫ q = p) : IsProper g := by
  haveI : UniversallyClosed g := universallyClosed_of_surjective_source i g g₀ j h
  haveI : IsSeparated (g ≫ q) := h'.symm ▸ inferInstanceAs (IsSeparated p)
  haveI : LocallyOfFiniteType (g ≫ q) := h'.symm ▸ inferInstanceAs (LocallyOfFiniteType p)
  haveI : IsSeparated g := IsSeparated.of_comp g q
  haveI : LocallyOfFiniteType g :=
    HasRingHomProperty.of_comp (fun _ _ => RingHom.FiniteType.of_comp_finiteType)
      (inferInstance : LocallyOfFiniteType (g ≫ q))
  constructor

private theorem contractible_of_compatible_contraction {B₀ B S₀ S T₀ T : Scheme.{u}}
    [CompactSpace B₀] [QuasiSeparatedSpace B]
    (e : B₀ ⟶ B) [IsSeparated e] (i : S₀ ⟶ S) [Surjective i]
    (p : S ⟶ B) [IsSeparated p] [LocallyOfFiniteType p] (C : Set S)
    (q₀ : T₀ ⟶ B₀) [QuasiCompact q₀] [IsSeparated q₀] (π₀ : S₀ ⟶ T₀)
    [IsProper π₀] (U : T₀.Opens) (hT : PureDimension T₀ 2)
    (hfin : (U : Set T₀)ᶜ.Finite) (hC : (fun x => i x) ⁻¹' C = (↑(π₀ ⁻¹ᵁ U) : Set S₀)ᶜ)
    (hπ₀ : Function.Surjective π₀)
    (q : T ⟶ B) [LocallyOfFiniteType q] (π : S ⟶ T) (j : T₀ ⟶ T) [UniversallyClosed j]
    (hj : IsHomeomorph j) (V : T.Opens) (hV : j ⁻¹ᵁ V = U) (hiso : IsIso (π ∣_ V))
    (hq : π ≫ q = p) (hjq : j ≫ q = q₀ ≫ e) (hπ : i ≫ π = π₀ ≫ j) :
    Contractible p C := by
  haveI : Surjective j := ⟨hj.surjective⟩
  haveI : IsSeparated (j ≫ q) := hjq.symm ▸ inferInstanceAs (IsSeparated (q₀ ≫ e))
  haveI : IsSeparated q := separated_of_surjective_universallyClosed j q
  haveI : CompactSpace T₀ := QuasiCompact.compactSpace_of_compactSpace q₀
  haveI : CompactSpace T := (hj.homeomorph _).compactSpace
  have hproper : IsProper π := proper_of_surjective_source i π π₀ j p q hπ hq
  have hfinite : (V : Set T)ᶜ.Finite := by
    have he : (fun x => j x) '' (U : Set T₀)ᶜ = (V : Set T)ᶜ := by
      rw [← hV]
      change (fun x => j x) '' ((fun x => j x) ⁻¹' (V : Set T))ᶜ = (V : Set T)ᶜ
      rw [← Set.preimage_compl]
      exact Set.image_preimage_eq _ hj.surjective
    rw [← he]
    exact hfin.image _
  have hC' : C = (↑(π ⁻¹ᵁ V) : Set S)ᶜ := by
    apply Set.preimage_injective.mpr (AlgebraicGeometry.Surjective.surj (f := i))
    rw [hC, Set.preimage_compl]
    congr 1
    change (↑(π₀ ⁻¹ᵁ U) : Set S₀) = ↑(i ⁻¹ᵁ π ⁻¹ᵁ V)
    rw [← Scheme.Hom.comp_preimage, hπ, Scheme.Hom.comp_preimage, hV]
  refine ⟨T, q, π, V, hq, pureDimension_homeomorph (hj.homeomorph _) 2 hT,
    inferInstance, inferInstance, inferInstance, hproper, ?_, hfinite, hC', hiso⟩
  intro t
  obtain ⟨t₀, rfl⟩ := hj.surjective t
  obtain ⟨x, rfl⟩ := hπ₀ t₀
  exact ⟨i x, congrArg (fun g : S₀ ⟶ T => g x) hπ⟩

private theorem eq_top_of_sup_nilpotent_smul_eq_top {A M : Type*} [CommRing A]
    [AddCommGroup M] [Module A M] (I : Ideal A) (hI : IsNilpotent I)
    (C : Submodule A M) (h : C ⊔ I • (⊤ : Submodule A M) = ⊤) : C = ⊤ := by
  have hpow (n : ℕ) : C ⊔ I ^ n • (⊤ : Submodule A M) = ⊤ := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hc : I ^ n • C ≤ C :=
        Submodule.smul_le.mpr fun a _ m hm => C.smul_mem a hm
      calc
        C ⊔ I ^ (n + 1) • (⊤ : Submodule A M) =
            C ⊔ I ^ n • (⊤ : Submodule A M) := by
          have e := congrArg (fun N : Submodule A M => C ⊔ I ^ n • N) h
          change C ⊔ I ^ n • (C ⊔ I • ⊤) = C ⊔ I ^ n • ⊤ at e
          rw [Submodule.smul_sup, ← Submodule.mul_smul, ← pow_succ, ← sup_assoc,
            sup_eq_left.mpr hc] at e
          exact e
        _ = ⊤ := ih
  obtain ⟨n, hn⟩ := hI
  simpa [hn] using hpow n

private theorem finiteType_of_surjective_nilpotent_base_ker {A R S : Type*}
    [CommRing A] [CommRing R] [CommRing S] [Algebra A R] [Algebra A S]
    (f : R →ₐ[A] S) (hf : Function.Surjective f)
    (I : Ideal A) (hI : IsNilpotent I) (hker : RingHom.ker f.toRingHom = I.map (algebraMap A R))
    [Algebra.FiniteType A S] : Algebra.FiniteType A R := by
  classical
  obtain ⟨G, hG, hgen⟩ := Subalgebra.fg_def.mp (Algebra.FiniteType.out (R := A) (A := S))
  let s : S → R := fun x => (hf x).choose
  have hs : Function.RightInverse s f := fun x => (hf x).choose_spec
  let C := Algebra.adjoin A (s '' G)
  have hC : C.map f = ⊤ := by
    rw [← Algebra.adjoin_image, Set.image_image]
    change Algebra.adjoin A ((f ∘ s) '' G) = ⊤
    rw [hs.id, Set.image_id]
    exact hgen
  have hsup : C.toSubmodule ⊔ I • (⊤ : Submodule A R) = ⊤ := by
    apply eq_top_iff.mpr
    intro x _
    have hx : f x ∈ C.map f := by rw [hC]; trivial
    obtain ⟨y, hy, he⟩ := hx
    change f y = f x at he
    refine Submodule.mem_sup.mpr ⟨y, hy, x - y, ?_, by abel⟩
    rw [Ideal.smul_top_eq_map, ← hker]
    change f (x - y) = 0
    rw [map_sub, he, sub_self]
  have htop : C.toSubmodule = ⊤ := eq_top_of_sup_nilpotent_smul_eq_top I hI _ hsup
  refine ⟨Subalgebra.fg_def.mpr ⟨s '' G, hG.image _, ?_⟩⟩
  exact eq_top_iff.mpr (fun x _ => show x ∈ C.toSubmodule from htop ▸ Submodule.mem_top)

private theorem ker_of_surjective_pushout {A K R R₀ : CommRingCat.{u}}
    {a : A ⟶ R} {e : A ⟶ K} {f : R ⟶ R₀} {a₀ : K ⟶ R₀}
    (he : Function.Surjective e) (h : IsPushout a e f a₀) :
    RingHom.ker f.hom = (RingHom.ker e.hom).map a.hom := by
  let I := RingHom.ker e.hom
  let q : R ⟶ CommRingCat.of (R ⧸ I.map a.hom) :=
    CommRingCat.ofHom (Ideal.Quotient.mk _)
  let e' : A ⧸ I ≃+* K := RingHom.quotientKerEquivOfSurjective he
  let b : K ⟶ CommRingCat.of (R ⧸ I.map a.hom) :=
    CommRingCat.ofHom ((Ideal.quotientMap _ a.hom Ideal.le_comap_map).comp e'.symm.toRingHom)
  have hc : a ≫ q = e ≫ b := by
    ext x
    change Ideal.Quotient.mk _ (a x) =
      Ideal.quotientMap (I.map a.hom) a.hom Ideal.le_comap_map (e'.symm (e x))
    have hx : e'.symm (e x) = Ideal.Quotient.mk I x :=
      e'.symm_apply_apply (Ideal.Quotient.mk I x)
    rw [hx]
    rfl
  let s := PushoutCocone.mk q b hc
  let g := h.isColimit.desc s
  have hg : f ≫ g = q := h.isColimit.fac s WalkingSpan.left
  apply le_antisymm
  · intro x hx
    have hx' : f x = 0 := hx
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change q x = 0
    rw [← hg]
    change g (f x) = 0
    rw [hx']
    exact g.hom.map_zero
  · apply Ideal.map_le_iff_le_comap.mpr
    intro x hx
    have hx' : e x = 0 := hx
    change f (a x) = 0
    have hc' := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom h.w) x
    change f (a x) = a₀ (e x) at hc'
    rw [hc', hx', map_zero]

private theorem finiteType_of_affine_fiber {A K : CommRingCat.{u}}
    (e : A ⟶ K) (he : Function.Surjective e) (hI : IsNilpotent (RingHom.ker e.hom))
    {S₀ S : Scheme.{u}} [IsAffine S₀] [IsAffine S]
    {p : S₀ ⟶ Spec K} {p' : S ⟶ Spec A} {i : S₀ ⟶ S}
    (hpb : IsPullback i p p' (Spec.map e)) [LocallyOfFiniteType p]
    [IsClosedImmersion i] : LocallyOfFiniteType p' := by
  let η := (Spec.map e).appTop
  haveI : IsClosedImmersion (Spec.map e) := IsClosedImmersion.spec_of_surjective _ he
  have hη : Function.Surjective η := (Spec.map e).app_surjective ⊤ (isAffineOpen_top _)
  have hcomm : η ≫ (Scheme.ΓSpecIso K).hom = (Scheme.ΓSpecIso A).hom ≫ e := by
    exact Scheme.ΓSpecIso_naturality e
  have hkerη : RingHom.ker η.hom = (RingHom.ker e.hom).comap (Scheme.ΓSpecIso A).hom.hom := by
    ext x
    change η x = 0 ↔ e ((Scheme.ΓSpecIso A).hom x) = 0
    have hx := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hcomm) x
    change (Scheme.ΓSpecIso K).hom (η x) = e ((Scheme.ΓSpecIso A).hom x) at hx
    rw [← hx]
    exact ⟨fun hz => by rw [hz]; exact (Scheme.ΓSpecIso K).hom.hom.map_zero,
      (injective_iff_map_eq_zero _).mp
        (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso K).hom).1 _⟩
  have hnil : IsNilpotent (RingHom.ker η.hom) := by
    let E := (RingEquiv.ofBijective (Scheme.ΓSpecIso A).hom.hom
      (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso A).hom)).symm
    have hE : (RingHom.ker e.hom).comap (Scheme.ΓSpecIso A).hom.hom =
        (RingHom.ker e.hom).map E.toRingHom := (Ideal.map_symm E.symm).symm
    rw [hkerη, hE]
    obtain ⟨n, hn⟩ := hI
    exact ⟨n, by rw [← Ideal.map_pow, hn]; exact Ideal.map_bot⟩
  let a := p'.appTop
  let a₀ := p.appTop
  let f := i.appTop
  have hpo : IsPushout a η f a₀ := isPushout_appTop_of_isPullback hpb
  letI : Algebra Γ(Spec A, ⊤) Γ(S, ⊤) := a.hom.toAlgebra
  letI : Algebra Γ(Spec A, ⊤) Γ(S₀, ⊤) := (η ≫ a₀).hom.toAlgebra
  let fₐ : Γ(S, ⊤) →ₐ[Γ(Spec A, ⊤)] Γ(S₀, ⊤) :=
    { f.hom with
      commutes' := fun x => DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hpo.w) x }
  have hft₀ : a₀.hom.FiniteType :=
    (HasRingHomProperty.iff_of_isAffine (P := @LocallyOfFiniteType)).mp inferInstance
  haveI : Algebra.FiniteType Γ(Spec A, ⊤) Γ(S₀, ⊤) :=
    RingHom.finiteType_algebraMap.mp (hft₀.comp (RingHom.FiniteType.of_surjective η.hom hη))
  haveI : Algebra.FiniteType Γ(Spec A, ⊤) Γ(S, ⊤) :=
    finiteType_of_surjective_nilpotent_base_ker fₐ (i.app_surjective ⊤ (isAffineOpen_top _))
      (RingHom.ker η.hom) hnil (ker_of_surjective_pushout hη hpo)
  exact (HasRingHomProperty.iff_of_isAffine (P := @LocallyOfFiniteType)).mpr
    (RingHom.finiteType_algebraMap.mpr inferInstance)

private theorem locallyOfFiniteType_of_affine_fiber {A K : CommRingCat.{u}}
    (e : A ⟶ K) (he : Function.Surjective e) (hI : IsNilpotent (RingHom.ker e.hom))
    {S₀ S : Scheme.{u}} {p : S₀ ⟶ Spec K} {p' : S ⟶ Spec A} {i : S₀ ⟶ S}
    (hpb : IsPullback i p p' (Spec.map e)) [LocallyOfFiniteType p]
    [IsClosedImmersion i] : LocallyOfFiniteType p' := by
  let W (j : S.affineCover.I₀) : S.affineOpens :=
    ⟨(S.affineCover.f j).opensRange, isAffineOpen_opensRange (S.affineCover.f j)⟩
  refine HasRingHomProperty.of_iSup_eq_top (P := @LocallyOfFiniteType) W
    S.affineCover.iSup_opensRange ?_
  intro j
  let V := (S.affineCover.f j).opensRange
  have hV : IsAffineOpen V := isAffineOpen_opensRange (S.affineCover.f j)
  letI : IsAffine V := hV
  letI : IsAffine (i ⁻¹ᵁ V : S₀.Opens) := hV.preimage i
  have hpb' := (isPullback_morphismRestrict i V).paste_vert hpb
  haveI : LocallyOfFiniteType ((i ⁻¹ᵁ V).ι ≫ p) := inferInstance
  haveI : LocallyOfFiniteType (V.ι ≫ p') := finiteType_of_affine_fiber e he hI hpb'
  have hft := (HasRingHomProperty.iff_of_isAffine (P := @LocallyOfFiniteType)
    (f := V.ι ≫ p')).mp inferInstance
  have hcat : (V.ι ≫ p').appTop ≫ V.topIso.hom = p'.appLE ⊤ V le_top := by
    rw [Scheme.Hom.comp_appTop]
    refine (Category.assoc _ _ _).trans ?_
    have hres : V.ι.appTop ≫ V.topIso.hom = res (le_top : V ≤ ⊤) := by
      rw [Scheme.Opens.ι_appTop, Scheme.Opens.topIso_hom, eqToHom_op]
      exact (S.presheaf.map_comp _ _).symm
    exact congrArg (fun m => p'.appTop ≫ m) hres
  rw [← hcat]
  exact (RingHom.FiniteType.of_surjective _ (ConcreteCategory.bijective_of_isIso V.topIso.hom).2).comp hft

private theorem affine_of_principal_preimage_le {S₀ S : Scheme.{u}} (i : S₀ ⟶ S)
    [IsClosedImmersion i] (hi : Function.Surjective i) {V W : S.Opens}
    (hV : IsAffineOpen V) (hWV : W ≤ V) {r : Γ(S₀, ⊤)}
    (hW : i ⁻¹ᵁ W = S₀.basicOpen r) : IsAffineOpen W := by
  obtain ⟨a, ha⟩ := i.app_surjective V hV (res le_top r)
  have e := basicOpen_of_lift i hi hW ha
  rw [inf_eq_right.mpr hWV] at e
  exact e ▸ hV.basicOpen a

private theorem affine_principal_product {S₀ S : Scheme.{u}} (i : S₀ ⟶ S)
    [IsClosedImmersion i] (hi : Function.Surjective i) {V W : S.Opens}
    (hV : IsAffineOpen V) {r a : Γ(S₀, ⊤)}
    (hVr : i ⁻¹ᵁ V = S₀.basicOpen r)
    (hW : i ⁻¹ᵁ W = S₀.basicOpen (r * a)) : IsAffineOpen W := by
  apply affine_of_principal_preimage_le i hi hV _ hW
  apply inf_eq_right.mp
  apply opens_preimage_injective i hi
  change i ⁻¹ᵁ (V ⊓ W) = i ⁻¹ᵁ W
  rw [i.preimage_inf, hW, hVr, S₀.basicOpen_mul, ← inf_assoc, inf_idem]

private theorem finite_closed_points {T : Type u} [TopologicalSpace T] [T0Space T]
    [JacobsonSpace T] {Z : Set T} (hZ : IsClosed Z) (hfin : Z.Finite) :
    ∀ z ∈ Z, IsClosed ({z} : Set T) := by
  letI : JacobsonSpace Z := JacobsonSpace.of_isClosedEmbedding hZ.isClosedEmbedding_subtypeVal
  letI : Finite Z := hfin.to_subtype
  intro z hz
  have h := hZ.isClosedEmbedding_subtypeVal.isClosedMap {⟨z, hz⟩} isClosed_singleton
  simpa only [Set.image_singleton] using h

open Polynomial

set_option maxHeartbeats 600000 in
private theorem finite_of_polynomial_values_integral {k R D : Type*} [CommRing k]
    [CommRing R] [Nontrivial R] [CommRing D] [Algebra k R] [Algebra k D]
    (g : D →ₐ[k] R) {G : Set R} (hG : G.Finite) (hgen : Algebra.adjoin k G = ⊤)
    (h : ∀ x ∈ G, ∃ (P : k[X]), P.Monic ∧ 0 < P.natDegree ∧
      @IsIntegral D R _ _ g.toRingHom.toAlgebra (aeval x P)) : g.toRingHom.Finite := by
  letI : Algebra D R := g.toRingHom.toAlgebra
  letI : IsScalarTower k D R := IsScalarTower.of_algebraMap_eq (fun c => (g.commutes c).symm)
  have hint (x : R) (hx : x ∈ G) : IsIntegral D x := by
    obtain ⟨P, hP, hdeg, he⟩ := h x hx
    let P' : R[X] := P.map (algebraMap k R)
    have heval : P'.eval x = aeval x P := by
      rw [show P' = _ from rfl, Polynomial.eval_map, aeval_def]
    apply IsIntegral.of_aeval_monic_of_isIntegral_coeff (p := P') (hP.map _)
    · rw [hP.natDegree_map]
      exact hdeg.ne'
    · rw [heval]
      exact he
    · intro j
      change IsIntegral D ((P.map (algebraMap k R)).coeff j)
      rw [coeff_map, IsScalarTower.algebraMap_apply k D R]
      exact isIntegral_algebraMap
  have hle : Algebra.adjoin k G ≤ (Algebra.adjoin D G).restrictScalars k :=
    Algebra.adjoin_le (fun x hx => Algebra.subset_adjoin hx)
  have hgen' : Algebra.adjoin D G = ⊤ := by
    rw [hgen] at hle
    exact eq_top_iff.mpr fun x hx => hle hx
  have hfin := Algebra.finite_adjoin_of_finite_of_isIntegral (R := D) hG hint
  rw [hgen'] at hfin
  change (algebraMap D R).Finite
  apply RingHom.finite_algebraMap.mpr
  letI := hfin
  exact Module.Finite.of_surjective (Subalgebra.topEquiv (R := D) (A := R)).toLinearMap
    (Subalgebra.topEquiv (R := D) (A := R)).surjective

private theorem exists_monic_positive_aeval_mem_maximal {k R : Type*} [Field k]
    [CommRing R] [Algebra k R] [Algebra.FiniteType k R] (m : Ideal R) [m.IsMaximal] (x : R) :
    ∃ P : k[X], P.Monic ∧ 0 < P.natDegree ∧ aeval x P ∈ m := by
  letI := Ideal.Quotient.field m
  letI : Algebra.FiniteType k (R ⧸ m) := inferInstance
  letI : Module.Finite k (R ⧸ m) := finite_of_finite_type_of_isJacobsonRing k (R ⧸ m)
  have hx : IsIntegral k (Ideal.Quotient.mk m x) :=
    Algebra.IsIntegral.isIntegral _
  refine ⟨minpoly k (Ideal.Quotient.mk m x), minpoly.monic hx, minpoly.natDegree_pos hx, ?_⟩
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change (Ideal.Quotient.mkₐ k m) (aeval x _) = 0
  rw [← aeval_algHom_apply]
  exact minpoly.aeval _ _

private theorem radical_span_of_complement_basicOpen {R ι : Type*} [CommRing R]
    (r : ι → R) (m : PrimeSpectrum R)
    (hm : (⋃ l, (PrimeSpectrum.basicOpen (r l) : Set (PrimeSpectrum R)))ᶜ = {m}) :
    (Ideal.span (Set.range r)).radical = m.asIdeal := by
  have hz : PrimeSpectrum.zeroLocus (Set.range r) = {m} := by
    rw [← hm]
    ext p
    simp [PrimeSpectrum.zeroLocus, PrimeSpectrum.mem_basicOpen, Set.range_subset_iff]
  rw [← PrimeSpectrum.vanishingIdeal_zeroLocus_eq_radical, PrimeSpectrum.zeroLocus_span, hz]
  ext x
  simp [PrimeSpectrum.mem_vanishingIdeal]

set_option maxHeartbeats 800000 in
private theorem exists_fg_chart_algebra {k A P R : Type*} [Field k] [CommRing A]
    [CommRing P] [CommRing R] [Nontrivial R] [Algebra k A] [Algebra k R]
    [Algebra A P] [Algebra A R] [IsScalarTower k A R] [Algebra.FiniteType k R]
    (r : P →ₐ[A] R) {ι : Type*} [Fintype ι] (v : ι → R)
    (m : Ideal R) [m.IsMaximal] (hm : (Ideal.span (Set.range v)).radical = m)
    (hlift : ∀ j a, ∃ (n : ℕ) (b : P), 0 < n ∧ r b = (v j * a) ^ n)
    (H : Set P) (hH : H.Finite) :
    ∃ D : Subalgebra A P, D.FG ∧ H ⊆ D ∧ (r.comp D.val).toRingHom.Finite := by
  classical
  obtain ⟨G, hG, hgen⟩ := Subalgebra.fg_def.mp (Algebra.FiniteType.out (R := k) (A := R))
  letI : Finite G := hG.to_subtype
  letI : Fintype G := Fintype.ofFinite G
  letI : Nontrivial A := (algebraMap A R).domain_nontrivial
  have hpol (x : G) : ∃ (P : k[X]) (n : ℕ) (a : ι → R), P.Monic ∧
      0 < P.natDegree ∧ 0 < n ∧ (aeval (x : R) P) ^ n = ∑ j, v j * a j := by
    obtain ⟨P, hP, hdeg, hp⟩ := exists_monic_positive_aeval_mem_maximal (k := k) m (x : R)
    have hp' : aeval (x : R) P ∈ (Ideal.span (Set.range v)).radical := hm.symm ▸ hp
    obtain ⟨n, hn⟩ := hp'
    have hn' := (Ideal.span (Set.range v)).mul_mem_left (aeval (x : R) P) hn
    rw [← pow_succ'] at hn'
    obtain ⟨a, ha⟩ := Ideal.mem_span_range_iff_exists_fun.mp hn'
    exact ⟨P, n + 1, a, hP, hdeg, Nat.succ_pos _, by simpa [mul_comm] using ha.symm⟩
  choose pol n a hmon hdeg hn heq using hpol
  choose N b hN hb using fun (x : G) j => hlift j (a x j)
  let E := H ∪ Set.range (fun t : G × ι => b t.1 t.2)
  let D := Algebra.adjoin A E
  have hE : E.Finite := hH.union (Set.finite_range _)
  refine ⟨D, Subalgebra.fg_def.mpr ⟨E, hE, rfl⟩,
    fun x hx => Algebra.subset_adjoin (Or.inl hx), ?_⟩
  let g := r.comp D.val
  letI : Algebra D R := g.toRingHom.toAlgebra
  have hgen' : Algebra.adjoin A G = ⊤ := by
    have hle : Algebra.adjoin k G ≤ (Algebra.adjoin A G).restrictScalars k :=
      Algebra.adjoin_le (fun x hx => Algebra.subset_adjoin hx)
    rw [hgen] at hle
    exact eq_top_iff.mpr fun x hx => hle hx
  apply finite_of_polynomial_values_integral g hG hgen'
  intro x hx
  let y : G := ⟨x, hx⟩
  let Q := (pol y).map (algebraMap k A)
  have hQ : Q.Monic := (hmon y).map _
  have hQdeg : 0 < Q.natDegree := by
    rw [show Q = _ from rfl, (hmon y).natDegree_map]
    exact hdeg y
  refine ⟨Q, hQ, hQdeg, ?_⟩
  change IsIntegral D (aeval x Q)
  have hval : aeval x Q = aeval x (pol y) := by
    rw [show Q = _ from rfl, aeval_def, aeval_def, Polynomial.eval₂_map]
    congr 1
    exact (IsScalarTower.algebraMap_eq k A R).symm
  rw [hval]
  apply IsIntegral.of_pow (hn y)
  rw [heq y]
  refine IsIntegral.sum (fun j => v j * a y j) ?_
  intro j hj
  have hbD : b y j ∈ D := Algebra.subset_adjoin (Or.inr ⟨(y, j), rfl⟩)
  apply IsIntegral.of_pow (hN y j)
  have hbg : (v j * a y j) ^ N y j = algebraMap D R ⟨b y j, hbD⟩ := (hb y j).symm
  rw [hbg]
  exact isIntegral_algebraMap

private theorem exists_compatible_numerator {R B T L M N : Type*}
    [CommRing R] [CommRing B] [CommRing T] [CommRing L] [CommRing M] [CommRing N]
    (α : R →+* T) (β : B →+* T) {r : R} {b : B} (h : α r = β b)
    [Algebra R L] [IsLocalization.Away r L] [Algebra B M] [IsLocalization.Away b M]
    [Algebra T N] [IsLocalization.Away (α r) N]
    (δ : L →+* N) (γ : M →+* N) (hδ : Function.Surjective δ)
    (hd : ∀ x, δ (algebraMap R L x) = algebraMap T N (α x))
    (hg : ∀ x, γ (algebraMap B M x) = algebraMap T N (β x)) (z : M) :
    ∃ (n : ℕ) (x : R) (y : B), α x = β y ∧ z * (algebraMap B M b) ^ n = algebraMap B M y := by
  obtain ⟨w, hw⟩ := hδ (γ z)
  obtain ⟨i, x, hx⟩ := IsLocalization.Away.surj r w
  obtain ⟨j, y, hy⟩ := IsLocalization.Away.surj b z
  have hx' : γ z * (algebraMap T N (α r)) ^ i = algebraMap T N (α x) := by
    simpa only [map_mul, map_pow, hd, hw] using congrArg δ hx
  have hy' : γ z * (algebraMap T N (α r)) ^ j = algebraMap T N (β y) := by
    simpa only [map_mul, map_pow, hg, ← h] using congrArg γ hy
  have hc : algebraMap T N (α (x * r ^ j)) = algebraMap T N (β (y * b ^ i)) := by
    simp only [map_mul, map_pow, ← h, ← hx', ← hy', mul_assoc, ← pow_add, Nat.add_comm]
  obtain ⟨l, hl⟩ := IsLocalization.Away.exists_of_eq (α r) hc
  refine ⟨j + (i + l), x * r ^ j * r ^ l, y * b ^ (i + l), ?_, ?_⟩
  · simpa only [map_mul, map_pow, ← h, pow_add, mul_assoc, mul_left_comm, mul_comm] using hl
  · rw [pow_add, ← mul_assoc, hy, map_mul, map_pow]

set_option maxHeartbeats 500000 in
private theorem away_map_surjective_of_generators {A D B L M : Type*}
    [CommRing A] [CommRing D] [CommRing B] [CommRing L] [CommRing M]
    [Algebra A D] [Algebra A B] [Algebra A M] [Algebra B M] [IsScalarTower A B M]
    (f : D →ₐ[A] B) (s : D) [Algebra D L] [IsLocalization.Away s L]
    [IsLocalization.Away (f s) M]
    {G : Set M} (hG : Algebra.adjoin A G = ⊤)
    (h : ∀ z ∈ G, ∃ (n : ℕ) (y : D),
      z * (algebraMap B M (f s)) ^ n = algebraMap B M (f y)) :
    Function.Surjective (IsLocalization.Away.map L M f.toRingHom s) := by
  let φ := IsLocalization.Away.map L M f.toRingHom s
  have hφ (x : D) : φ (algebraMap D L x) = algebraMap B M (f x) := by
    simp [φ, IsLocalization.Away.map]
  let C : Subalgebra A M :=
    { φ.range with
      algebraMap_mem' := fun a => ⟨algebraMap D L (algebraMap A D a), by
        rw [hφ, f.commutes, ← IsScalarTower.algebraMap_apply]⟩ }
  have hle : G ⊆ C := by
    intro z hz
    obtain ⟨n, y, hy⟩ := h z hz
    let u := ((IsLocalization.Away.algebraMap_isUnit (S := L) s).pow n).unit
    refine ⟨algebraMap D L y * ↑u⁻¹, ?_⟩
    apply ((IsLocalization.Away.algebraMap_isUnit (S := M) (f s)).pow n).mul_left_cancel
    conv_lhs =>
      rw [← hφ, ← map_pow, ← map_mul, ← mul_assoc,
        mul_comm (algebraMap D L s ^ n) (algebraMap D L y), mul_assoc,
        show algebraMap D L s ^ n = (u : L) from ((IsLocalization.Away.algebraMap_isUnit (S := L) s).pow n).unit_spec.symm,
        Units.mul_inv, mul_one, hφ]
    simpa only [mul_comm z] using hy.symm
  have he : C = ⊤ := top_le_iff.mp (hG ▸ Algebra.adjoin_le hle)
  intro x
  have hx : x ∈ C := by rw [he]; trivial
  exact hx

private theorem chart_localization_injective {D R B L L' M : Type*}
    [CommRing D] [CommRing R] [CommRing B] [CommRing L] [CommRing L'] [CommRing M]
    (r : D →+* R) (b : D →+* B) (s : D)
    (hinj : Function.Injective fun x => (r x, b x))
    [Algebra D L] [IsLocalization.Away s L]
    [Algebra B L'] [IsLocalization.Away (b s) L']
    [Algebra R M] [IsLocalization.Away (r s) M]
    (φ : L →+* L')
    (hφ : ∀ x : D, φ (algebraMap D L x) = algebraMap B L' (b x))
    (hred : ∀ x : D, algebraMap B L' (b x) = 0 → algebraMap R M (r x) = 0) :
    Function.Injective φ := by
  apply (injective_iff_map_eq_zero φ).mpr
  intro z hz
  obtain ⟨n, x, hx⟩ := IsLocalization.Away.surj s z
  have hb : algebraMap B L' (b x) = 0 := by
    rw [← hφ, ← hx, map_mul, hz, zero_mul]
  have hr := hred x hb
  obtain ⟨m, hm⟩ := IsLocalization.Away.exists_of_eq (b s) (hb.trans (map_zero _).symm)
  obtain ⟨l, hl⟩ := IsLocalization.Away.exists_of_eq (r s) (hr.trans (map_zero _).symm)
  have hb' : b (x * s ^ (m + l)) = 0 := by
    rw [map_mul, map_pow, pow_add, ← mul_assoc]
    have h : b x * b s ^ m = 0 := by simpa [mul_comm] using hm
    rw [h, zero_mul]
  have hr' : r (x * s ^ (m + l)) = 0 := by
    rw [Nat.add_comm m l, map_mul, map_pow, pow_add, ← mul_assoc]
    have h : r x * r s ^ l = 0 := by simpa [mul_comm] using hl
    rw [h, zero_mul]
  have hkill : x * s ^ (m + l) = 0 := hinj (Prod.ext (hr'.trans (map_zero _).symm)
      (hb'.trans (map_zero _).symm))
  have halg : algebraMap D L x = 0 := by
    have hn := congrArg (algebraMap D L) hkill
    rw [map_mul, map_pow, map_zero] at hn
    exact ((IsLocalization.Away.algebraMap_isUnit (S := L) s).pow (m + l)).mul_left_eq_zero.mp hn
  have hn := ((IsLocalization.Away.algebraMap_isUnit (S := L) s).pow n)
  exact hn.mul_left_eq_zero.mp (hx.trans halg)

private def transportOpen {S₀ S : Scheme.{u}} (i : S₀ ⟶ S) (hi : IsHomeomorph i)
    (U : S₀.Opens) : S.Opens :=
  ⟨i '' (U : Set S₀), hi.isOpenMap _ U.2⟩

private theorem preimage_transportOpen {S₀ S : Scheme.{u}} (i : S₀ ⟶ S) (hi : IsHomeomorph i)
    (U : S₀.Opens) : i ⁻¹ᵁ transportOpen i hi U = U := by
  apply SetLike.coe_injective
  exact Set.preimage_image_eq _ hi.injective

private theorem transportOpen_le {S₀ S : Scheme.{u}} (i : S₀ ⟶ S) (hi : IsHomeomorph i)
    {U : S₀.Opens} {V : S.Opens} (h : U ≤ i ⁻¹ᵁ V) : transportOpen i hi U ≤ V :=
  Set.image_subset_iff.mpr h

private theorem exists_principal_affine_lift_neighborhood {S₀ S : Scheme.{u}}
    {R : CommRingCat.{u}} (i : S₀ ⟶ S) (hi : IsHomeomorph i)
    (π : S₀ ⟶ Spec R) (U : (Spec R).Opens) [IsIso (π ∣_ U)]
    (t : Spec R) (ht : t ∈ U) :
    ∃ (r : R) (V : S.Opens), IsAffineOpen V ∧ t ∈ PrimeSpectrum.basicOpen r ∧
      PrimeSpectrum.basicOpen r ≤ U ∧
      transportOpen i hi (π ⁻¹ᵁ PrimeSpectrum.basicOpen r) ≤ V := by
  obtain ⟨x, hx⟩ := (asIso (π ∣_ U)).schemeIsoToHomeo.surjective ⟨t, ht⟩
  let V := (S.affineCover.f (S.affineCover.idx (i x.1))).opensRange
  have hV : IsAffineOpen V := isAffineOpen_opensRange _
  have hxV : i x.1 ∈ V := S.affineCover.covers (i x.1)
  let L : (↑(π ⁻¹ᵁ U) : Scheme).Opens := (π ⁻¹ᵁ U).ι ⁻¹ᵁ i ⁻¹ᵁ V
  let g := (π ∣_ U) ≫ U.ι
  haveI : IsOpenImmersion g := inferInstance
  let M := g ''ᵁ L
  have hg : g = (π ⁻¹ᵁ U).ι ≫ π := morphismRestrict_ι _ _
  have htM : t ∈ M := by
    change t ∈ g '' (L : Set (↑(π ⁻¹ᵁ U) : Scheme))
    exact ⟨x, hxV, congrArg Subtype.val hx⟩
  have hMU : M ≤ U := by
    rintro y ⟨z, hz, rfl⟩
    exact ((π ∣_ U) z).2
  obtain ⟨s, hsM, hts⟩ := (isAffineOpen_top (Spec R)).exists_basicOpen_le ⟨t, htM⟩
    (show t ∈ (⊤ : (Spec R).Opens) from trivial)
  let r := (Scheme.ΓSpecIso R).hom s
  have hr : PrimeSpectrum.basicOpen r = (Spec R).basicOpen s := by
    exact (basicOpen_eq_of_affine' s).symm
  refine ⟨r, V, hV, hr.symm ▸ hts, hr.symm ▸ hsM.trans hMU, ?_⟩
  apply transportOpen_le i hi
  intro y hy
  have hyU : π y ∈ U := hMU (hsM (hr ▸ hy))
  obtain ⟨z, hzL, hz⟩ := hsM (hr ▸ hy)
  have hxy : z = (⟨y, hyU⟩ : (↑(π ⁻¹ᵁ U) : Scheme)) := by
    apply g.isOpenEmbedding.injective
    rw [hg] at hz ⊢
    exact hz
  change (⟨y, hyU⟩ : (↑(π ⁻¹ᵁ U) : Scheme)) ∈ L
  rwa [← hxy]

private theorem exists_finite_principal_affine_lifts {S₀ S : Scheme.{u}}
    {R : CommRingCat.{u}} (i : S₀ ⟶ S) (hi : IsHomeomorph i)
    (π : S₀ ⟶ Spec R) (U : (Spec R).Opens) [IsIso (π ∣_ U)] (hU : IsCompact (U : Set (Spec R))) :
    ∃ (ι : Type u) (_ : Fintype ι) (r : ι → R) (V : ι → S.Opens),
      (∀ j, IsAffineOpen (V j)) ∧ (⨆ j, PrimeSpectrum.basicOpen (r j)) = U ∧
      ∀ j, transportOpen i hi (π ⁻¹ᵁ PrimeSpectrum.basicOpen (r j)) ≤ V j := by
  classical
  choose r V hV htr hrU hsub using fun t : U =>
    exists_principal_affine_lift_neighborhood i hi π U t.1 t.2
  let U' : Opens (PrimeSpectrum R) := U
  have hf : (U' : Set (PrimeSpectrum R)) ⊆
      ⋃ t : U, (PrimeSpectrum.basicOpen (r t) : Set (PrimeSpectrum R)) :=
    fun t ht => Set.mem_iUnion.mpr ⟨⟨t, ht⟩, htr ⟨t, ht⟩⟩
  obtain ⟨J, hJ⟩ := hU.elim_finite_subcover _ (fun t => (PrimeSpectrum.basicOpen (r t)).2) hf
  refine ⟨J, inferInstance, fun j => r j.1, fun j => V j.1, fun j => hV j.1, ?_, fun j => hsub j.1⟩
  refine le_antisymm (iSup_le (fun j : ↥J => hrU j.1)) ?_
  intro t ht
  obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (hJ ht)
  obtain ⟨hj', htr⟩ := Set.mem_iUnion.mp hj
  exact (Opens.mem_iSup.mpr ⟨⟨j, hj'⟩, htr⟩)

private noncomputable def sectionMap (S : Scheme.{u}) {D : CommRingCat.{u}}
    (b : D ⟶ Γ(S, ⊤)) : S ⟶ Spec D := S.toSpecΓ ≫ Spec.map b

private theorem sectionMap_appTop (S : Scheme.{u}) {D : CommRingCat.{u}}
    (b : D ⟶ Γ(S, ⊤)) : (sectionMap S b).appTop = (Scheme.ΓSpecIso D).hom ≫ b := by
  simp only [sectionMap, Scheme.Hom.comp_appTop, Scheme.toSpecΓ_appTop, Scheme.ΓSpecIso_naturality]

private theorem sectionMap_comp {S₀ S : Scheme.{u}} (i : S₀ ⟶ S) {D : CommRingCat.{u}}
    (b : D ⟶ Γ(S, ⊤)) : i ≫ sectionMap S b = sectionMap S₀ (b ≫ i.appTop) := by
  rw [sectionMap, ← Category.assoc, Scheme.toSpecΓ_naturality, Category.assoc, ← Spec.map_comp]
  rfl

private theorem sectionMap_spec_comp (S : Scheme.{u}) {D E : CommRingCat.{u}}
    (b : D ⟶ Γ(S, ⊤)) (g : E ⟶ D) : sectionMap S b ≫ Spec.map g = sectionMap S (g ≫ b) := by
  simp only [sectionMap, Category.assoc, Spec.map_comp]

private theorem sectionMap_eta {S : Scheme.{u}} {D : CommRingCat.{u}} (f : S ⟶ Spec D) :
    sectionMap S ((Scheme.ΓSpecIso D).inv ≫ f.appTop) = f := by
  apply ext_of_isAffine
  rw [sectionMap_appTop, Iso.hom_inv_id_assoc]

private theorem sectionMap_preimage_basicOpen (S : Scheme.{u}) {D : CommRingCat.{u}}
    (b : D ⟶ Γ(S, ⊤)) (s : D) :
    (sectionMap S b) ⁻¹ᵁ PrimeSpectrum.basicOpen s = S.basicOpen (b s) := by
  rw [← basicOpen_eq_of_affine s, Scheme.preimage_basicOpen]
  congr 1
  rw [show (sectionMap S b).app ⊤ = (sectionMap S b).appTop from rfl,
    sectionMap_appTop]
  change b ((Scheme.ΓSpecIso D).hom ((Scheme.ΓSpecIso D).inv s)) = b s
  congr 1
  exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (Scheme.ΓSpecIso D).inv_hom_id) s

private theorem isIso_app_of_isIso_restrict {S T : Scheme.{u}} (g : S ⟶ T)
    (U : T.Opens) [IsIso (g ∣_ U)] : IsIso (g.app U) := by
  have h : IsIso (g ∣_ U).appTop := by
    change IsIso (Scheme.Γ.map (g ∣_ U).op)
    infer_instance
  letI : IsIso (g.app (U.ι ''ᵁ ⊤) ≫ S.presheaf.map
      (eqToHom (image_morphismRestrict_preimage g U ⊤)).op) :=
    (morphismRestrict_appTop g U) ▸ h
  have hi : IsIso (g.app (U.ι ''ᵁ ⊤)) := IsIso.of_isIso_comp_right _
    (S.presheaf.map (eqToHom (image_morphismRestrict_preimage g U ⊤)).op)
  rwa [U.ι_image_top] at hi

private theorem isIso_restrict_of_iso_app {S T : Scheme.{u}} (g : S ⟶ T)
    (U : T.Opens) (hU : IsAffineOpen U) (hV : IsAffineOpen (g ⁻¹ᵁ U))
    [IsIso (g.app U)] : IsIso (g ∣_ U) := by
  have h := Scheme.Opens.toSpecΓ_naturality g U
  haveI : IsIso U.toSpecΓ := inferInstanceAs (IsIso hU.isoSpec.hom)
  haveI : IsIso (g ⁻¹ᵁ U).toSpecΓ := inferInstanceAs (IsIso hV.isoSpec.hom)
  haveI : IsIso ((g ∣_ U) ≫ U.toSpecΓ) := h ▸ inferInstanceAs
    (IsIso ((g ⁻¹ᵁ U).toSpecΓ ≫ Spec.map (g.app U)))
  exact IsIso.of_isIso_comp_right _ U.toSpecΓ

private theorem appLE_sectionMap_algebraMap (S : Scheme.{u}) {D : CommRingCat.{u}}
    (b : D ⟶ Γ(S, ⊤)) (U : (Spec D).Opens) (W : S.Opens)
    (hW : W ≤ (sectionMap S b) ⁻¹ᵁ U) (z : D) :
    (sectionMap S b).appLE U W hW (algebraMap D Γ(Spec D, U) z) = res le_top (b z) := by
  have h : (Scheme.ΓSpecIso D).inv ≫ res (le_top : U ≤ ⊤) ≫ (sectionMap S b).appLE U W hW =
      b ≫ res (le_top : W ≤ ⊤) := by
    rw [(sectionMap S b).map_appLE]
    change (Scheme.ΓSpecIso D).inv ≫ ((sectionMap S b).appTop ≫ res le_top) = _
    simp only [sectionMap_appTop, Category.assoc, Iso.inv_hom_id_assoc]
  rw [IsAffineOpen.algebraMap_Spec_obj]
  exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom h) z

private theorem isIso_restrict_iSup {S T : Scheme.{u}} (π : S ⟶ T)
    {ι : Type u} (W : ι → T.Opens) (h : ∀ j, IsIso (π ∣_ W j)) :
    IsIso (π ∣_ (⨆ j, W j)) := by
  let V := ⨆ j, W j
  let U (j : ι) := V.ι ⁻¹ᵁ W j
  have hU : (⨆ j, U j) = ⊤ := by
    rw [show (⨆ j, U j) = ⨆ j, V.ι ⁻¹ᵁ W j from rfl, ← V.ι.preimage_iSup]
    change V.ι ⁻¹ᵁ V = ⊤
    simp
  refine IsZariskiLocalAtTarget.of_iSup_eq_top (P := .isomorphisms _) U hU (fun j => ?_)
  refine (MorphismProperty.arrow_mk_iso_iff (.isomorphisms _)
    (morphismRestrictRestrict π V (U j))).mpr ?_
  have he : V.ι ''ᵁ U j = W j := by
    rw [show U j = V.ι ⁻¹ᵁ W j from rfl, V.ι.image_preimage_eq_opensRange_inf,
      Scheme.Opens.opensRange_ι, inf_eq_right.mpr (le_iSup W j)]
  rw [he]
  exact h j

private theorem finite_spec_surjective {D R : CommRingCat.{u}} (f : D ⟶ R)
    [IsFinite (Spec.map f)] (hf : ∀ x, f x = 0 → IsNilpotent x) :
    Function.Surjective (Spec.map f) := by
  have hd : DenseRange (Spec.map f) :=
    (PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical f.hom).mpr
      (fun x hx => (mem_nilradical).mpr (hf x hx))
  rw [← Set.range_eq_univ, ← hd.closure_range, (Spec.map f).isClosedMap.isClosed_range.closure_eq]

private theorem chart_homeomorph {S₀ S T₀ T : Scheme.{u}} (i : S₀ ⟶ S)
    (hi : Function.Injective i) (π₀ : S₀ ⟶ T₀) (π : S ⟶ T) (j : T₀ ⟶ T)
    [UniversallyClosed j] (hj : Function.Surjective j)
    (U : T₀.Opens) (V : T.Opens) (hV : j ⁻¹ᵁ V = U)
    [IsIso (π₀ ∣_ U)] [IsIso (π ∣_ V)]
    (hc : ((U : Set T₀)ᶜ).Subsingleton) (hw : i ≫ π = π₀ ≫ j) :
    IsHomeomorph j := by
  refine isHomeomorph_iff_continuous_isClosedMap_bijective.mpr ⟨j.continuous, j.isClosedMap, ?_, hj⟩
  intro x y hxy
  by_cases hx : j x ∈ V
  · have hy : j y ∈ V := hxy ▸ hx
    have hxU : x ∈ U := hV ▸ (show x ∈ j ⁻¹ᵁ V from hx)
    have hyU : y ∈ U := hV ▸ (show y ∈ j ⁻¹ᵁ V from hy)
    obtain ⟨a, ha⟩ := (asIso (π₀ ∣_ U)).schemeIsoToHomeo.surjective ⟨x, hxU⟩
    obtain ⟨b, hb⟩ := (asIso (π₀ ∣_ U)).schemeIsoToHomeo.surjective ⟨y, hyU⟩
    have hrestrict {Y Z : Scheme.{u}} (g : Y ⟶ Z) (O : Z.Opens) (z : g ⁻¹ᵁ O) :
        ((g ∣_ O) z).1 = g z.1 :=
      congrArg (fun t : (↑(g ⁻¹ᵁ O) : Scheme) ⟶ Z => t z) (morphismRestrict_ι g O)
    have ha' : π₀ a.1 = x := (hrestrict π₀ U a).symm.trans (congrArg Subtype.val ha)
    have hb' : π₀ b.1 = y := (hrestrict π₀ U b).symm.trans (congrArg Subtype.val hb)
    have hw' (z : S₀) : π (i z) = j (π₀ z) := congrArg (fun g : S₀ ⟶ T => g z) hw
    have haV : i a.1 ∈ π ⁻¹ᵁ V := by change π (i a.1) ∈ V; rwa [hw', ha']
    have hbV : i b.1 ∈ π ⁻¹ᵁ V := by change π (i b.1) ∈ V; rwa [hw', hb']
    have hab : (⟨i a.1, haV⟩ : π ⁻¹ᵁ V) = ⟨i b.1, hbV⟩ := by
      apply (asIso (π ∣_ V)).schemeIsoToHomeo.injective
      apply Subtype.ext
      change ((π ∣_ V) ⟨i a.1, haV⟩).1 = ((π ∣_ V) ⟨i b.1, hbV⟩).1
      rw [hrestrict, hrestrict]
      rw [hw', hw', ha', hb', hxy]
    exact ha'.symm.trans ((congrArg π₀ (hi (congrArg Subtype.val hab))).trans hb')
  · have hy : j y ∉ V := fun hy => hx (hxy.symm ▸ hy)
    have hxU : x ∉ U := by rw [← hV]; exact hx
    have hyU : y ∉ U := by rw [← hV]; exact hy
    exact hc hxU hyU

set_option maxHeartbeats 1000000 in
private theorem chart_algebra_from_local_data
    {k A R B T : Type u} [Field k] [CommRing A] [CommRing R] [Nontrivial R]
    [CommRing B] [CommRing T] [Algebra k A] [Algebra k R]
    [Algebra A R] [Algebra A B] [Algebra A T] [IsScalarTower k A R]
    [Algebra.FiniteType k R] (α : R →ₐ[A] T) (β : B →ₐ[A] T)
    (hβ : ∀ y, β y = 0 → IsNilpotent y)
    {ι : Type u} [Fintype ι] (r : ι → R) (m : Ideal R) [m.IsMaximal]
    (hm : (Ideal.span (Set.range r)).radical = m)
    (hlift : ∀ j a, ∃ (n : ℕ) (b : B), 0 < n ∧ β b = α ((r j * a) ^ n))
    (b : ι → B) (hb : ∀ j, α (r j) = β (b j))
    (L M N : ι → Type u) [∀ j, CommRing (L j)] [∀ j, CommRing (M j)] [∀ j, CommRing (N j)]
    [∀ j, Algebra R (L j)] [∀ j, Algebra B (M j)] [∀ j, Algebra T (N j)]
    [∀ j, IsLocalization.Away (r j) (L j)]
    [∀ j, IsLocalization.Away (b j) (M j)]
    [∀ j, IsLocalization.Away (α (r j)) (N j)]
    [∀ j, Algebra A (M j)] [∀ j, IsScalarTower A B (M j)] [∀ j, Algebra.FiniteType A (M j)]
    (δ : ∀ j, L j →+* N j) (γ : ∀ j, M j →+* N j)
    (hδ : ∀ j, Function.Bijective (δ j))
    (hd : ∀ j x, δ j (algebraMap R (L j) x) = algebraMap T (N j) (α x))
    (hg : ∀ j y, γ j (algebraMap B (M j) y) = algebraMap T (N j) (β y)) :
    ∃ (D : Type u) (_ : CommRing D) (_ : Algebra A D) (_ : Algebra.FiniteType A D)
      (f : D →ₐ[A] R) (g : D →ₐ[A] B) (s : ι → D),
      f.toRingHom.Finite ∧ (∀ x, f x = 0 → IsNilpotent x) ∧
      α.comp f = β.comp g ∧ (∀ j, f (s j) = r j ∧ g (s j) = b j) ∧
      ∀ (j : ι) (Q : Type u) [CommRing Q] [Algebra D Q] [IsLocalization.Away (s j) Q],
        ∀ φ : Q →+* M j,
          (∀ x, φ (algebraMap D Q x) = algebraMap B (M j) (g x)) → Function.Bijective φ := by
  classical
  let a := α.comp (AlgHom.fst A R B)
  let c := β.comp (AlgHom.snd A R B)
  let P := a.equalizer c
  let f := (AlgHom.fst A R B).comp P.val
  let g := (AlgHom.snd A R B).comp P.val
  let p (j : ι) : P := ⟨(r j, b j), hb j⟩
  have hl (j : ι) (x : R) : ∃ (n : ℕ) (w : P), 0 < n ∧ f w = (r j * x) ^ n := by
    obtain ⟨n, y, hn, hy⟩ := hlift j x
    exact ⟨n, ⟨((r j * x) ^ n, y), hy.symm⟩, hn, rfl⟩
  have hgen (j : ι) : ∃ G : Set (M j), G.Finite ∧ Algebra.adjoin A G = ⊤ :=
    Subalgebra.fg_def.mp (Algebra.FiniteType.out (R := A) (A := M j))
  choose G hG hgen using hgen
  letI (j : ι) : Finite (G j) := (hG j).to_subtype
  have hnum (j : ι) (z : G j) : ∃ (n : ℕ) (w : P),
      z.1 * (algebraMap B (M j) (b j)) ^ n = algebraMap B (M j) (g w) := by
    obtain ⟨n, x, y, hxy, hn⟩ := exists_compatible_numerator α.toRingHom β.toRingHom
      (hb j) (δ j) (γ j) (hδ j).2 (hd j) (hg j) z.1
    exact ⟨n, ⟨(x, y), hxy⟩, hn⟩
  choose n w hw using hnum
  let H := Set.range p ∪ Set.range (fun x : Σ j, G j => w x.1 x.2)
  have hH : H.Finite := (Set.finite_range _).union (Set.finite_range _)
  obtain ⟨D, hD, hHD, hf⟩ := exists_fg_chart_algebra (k := k) f r m hm hl H hH
  let f' := f.comp D.val
  let g' := g.comp D.val
  let s (j : ι) : D := ⟨p j, hHD (Or.inl ⟨j, rfl⟩)⟩
  have hg' (j : ι) : g' (s j) = b j := rfl
  have hf' (j : ι) : f' (s j) = r j := rfl
  letI : Algebra.FiniteType A D := (Subalgebra.fg_iff_finiteType D).mp hD
  refine ⟨D, inferInstance, inferInstance, inferInstance, f', g', s, hf, ?_,
    AlgHom.ext (fun x => x.1.2), fun j => ⟨hf' j, hg' j⟩, ?_⟩
  · intro x hx
    have hby : β (g' x) = 0 := by rw [← show α (f' x) = β (g' x) from x.1.2, hx, map_zero]
    obtain ⟨l, hl⟩ := hβ _ hby
    refine ⟨l + 1, ?_⟩
    apply Subtype.ext
    apply Subtype.ext
    apply Prod.ext
    · change f' x ^ (l + 1) = 0
      rw [hx, pow_succ, mul_zero]
    · change g' x ^ (l + 1) = 0
      rw [pow_succ, hl, zero_mul]
  · intro j Q _ _ _ φ hφ
    letI : IsLocalization.Away (g' (s j)) (M j) := inferInstanceAs
      (IsLocalization.Away (b j) (M j))
    letI : IsLocalization.Away (f' (s j)) (L j) := inferInstanceAs
      (IsLocalization.Away (r j) (L j))
    refine ⟨chart_localization_injective (M := L j) f'.toRingHom g'.toRingHom (s j)
      (fun x y h => Subtype.ext (Subtype.ext h)) φ hφ ?_, ?_⟩
    · intro x hx
      apply (injective_iff_map_eq_zero (δ j)).mp (hδ j).1
      change δ j (algebraMap R (L j) (f' x)) = 0
      change algebraMap B (M j) (g' x) = 0 at hx
      rw [hd, show α (f' x) = β (g' x) from x.1.2, ← hg, hx, map_zero]
    · have heq : φ = IsLocalization.Away.map Q (M j) g'.toRingHom (s j) := by
        apply IsLocalization.ringHom_ext (Submonoid.powers (s j))
        ext x
        simp [hφ, IsLocalization.Away.map]
      rw [heq]
      apply away_map_surjective_of_generators g' (s j) (hgen j)
      intro z hz
      let y := w j ⟨z, hz⟩
      have hy : y ∈ D := hHD (Or.inr ⟨⟨j, ⟨z, hz⟩⟩, rfl⟩)
      exact ⟨n j ⟨z, hz⟩, ⟨y, hy⟩, hw j ⟨z, hz⟩⟩

private noncomputable abbrev spec_sections_algebra (R : CommRingCat.{u}) (U : (Spec R).Opens) :
    Algebra R Γ(Spec R, U) := inferInstance

private theorem spec_basicOpen_localization (R : CommRingCat.{u}) (s : R) :
    letI := spec_sections_algebra R (PrimeSpectrum.basicOpen s)
    IsLocalization.Away s Γ(Spec R, PrimeSpectrum.basicOpen s) := by
  letI := spec_sections_algebra R (PrimeSpectrum.basicOpen s)
  exact inferInstanceAs (IsLocalization.Away s Γ(Spec R, PrimeSpectrum.basicOpen s))

private theorem isIso_res_of_eq {S : Scheme.{u}} {V W : S.Opens} (h : V = W) :
    IsIso (res h.ge) := by
  subst V
  change IsIso (S.presheaf.map (𝟙 _))
  infer_instance

set_option maxHeartbeats 1600000 in
private theorem affine_contraction_chart
    {k A : Type u} [Field k] [CommRing A] [Algebra k A] (e : A →ₐ[k] k)
    {R : CommRingCat.{u}} (κ : k →+* R) {S₀ S : Scheme.{u}}
    [CompactSpace S] [QuasiSeparatedSpace S]
    (i : S₀ ⟶ S) [IsClosedImmersion i] (hi : IsHomeomorph i)
    (p : S ⟶ Spec (CommRingCat.of A)) [LocallyOfFiniteType p]
    (π₀ : S₀ ⟶ Spec R) (U : (Spec R).Opens) [IsIso (π₀ ∣_ U)]
    (m : Spec R) (hm : IsClosed ({m} : Set (Spec R))) (hU : (U : Set (Spec R))ᶜ = {m})
    (hft : κ.FiniteType)
    (hp : i ≫ p = π₀ ≫ Spec.map (CommRingCat.ofHom (κ.comp e.toRingHom))) :
    ∃ (D : CommRingCat.{u}) (π : S ⟶ Spec D) (j : Spec R ⟶ Spec D)
      (q : Spec D ⟶ Spec (CommRingCat.of A)) (V : (Spec D).Opens),
      IsFinite j ∧ IsHomeomorph j ∧ LocallyOfFiniteType q ∧ j ⁻¹ᵁ V = U ∧
      IsIso (π ∣_ V) ∧ i ≫ π = π₀ ≫ j ∧ π ≫ q = p ∧
      j ≫ q = Spec.map (CommRingCat.ofHom (κ.comp e.toRingHom)) := by
  classical
  let B := Γ(S, ⊤)
  let T := Γ(S₀, ⊤)
  let a := (Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫ p.appTop
  let α₀ := (Scheme.ΓSpecIso R).inv ≫ π₀.appTop
  let β₀ := i.appTop
  let σ := κ.comp e.toRingHom
  letI : Algebra k R := κ.toAlgebra
  letI : Algebra A R := σ.toAlgebra
  letI : Algebra A B := a.hom.toAlgebra
  letI : Algebra A T := (a ≫ β₀).hom.toAlgebra
  letI : IsScalarTower k A R := IsScalarTower.of_algebraMap_eq (fun x => by
    change κ x = κ (e (algebraMap k A x))
    exact congrArg κ (e.commutes x).symm)
  letI : Algebra.FiniteType k R := RingHom.finiteType_algebraMap.mp hft
  have hα₀ : CommRingCat.ofHom σ ≫ α₀ = a ≫ β₀ := by
    have h := congrArg Scheme.Hom.appTop hp
    simp only [Scheme.Hom.comp_appTop] at h
    have hn := Scheme.ΓSpecIso_naturality (R := CommRingCat.of A) (S := R)
      (CommRingCat.ofHom σ)
    apply (cancel_epi (Scheme.ΓSpecIso (CommRingCat.of A)).hom).mp
    simp only [α₀, a, Category.assoc, Iso.hom_inv_id_assoc]
    rw [← reassoc_of% hn, Iso.hom_inv_id_assoc, h]
  let α : R →ₐ[A] T :=
    { α₀.hom with
      commutes' := fun x => DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hα₀) x }
  let β : B →ₐ[A] T := { β₀.hom with commutes' := fun _ => rfl }
  have hπ₀ : sectionMap S₀ α₀ = π₀ := sectionMap_eta _
  have hp' : sectionMap S a = p := sectionMap_eta _
  haveI : CompactSpace S₀ := (hi.homeomorph _).symm.compactSpace
  haveI : QuasiSeparatedSpace S₀ := quasiSeparatedSpace_of_quasiSeparated i
  letI : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing k R
  have hUc : IsCompact (U : Set (Spec R)) := NoetherianSpace.isCompact _
  haveI : m.asIdeal.IsMaximal := m.isClosed_singleton_iff_isMaximal.mp hm
  haveI : Nontrivial R := nontrivial_of_ne (0 : R) 1 (fun h =>
    m.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr (h ▸ m.asIdeal.zero_mem)))
  obtain ⟨ι, hι, v, V₀, hV₀, hvU, hvV⟩ :=
    exists_finite_principal_affine_lifts i hi π₀ U hUc
  letI : Fintype ι := hι
  have hpre (x : R) : π₀ ⁻¹ᵁ PrimeSpectrum.basicOpen x = S₀.basicOpen (α x) := by
    rw [← hπ₀, sectionMap_preimage_basicOpen]
    rfl
  let W' (j : ι) := transportOpen i hi (π₀ ⁻¹ᵁ PrimeSpectrum.basicOpen (v j))
  have hW' (j : ι) : i ⁻¹ᵁ W' j = S₀.basicOpen (α (v j)) := by
    rw [preimage_transportOpen, hpre]
  have hWa (j : ι) : IsAffineOpen (W' j) :=
    affine_of_principal_preimage_le i hi.surjective (hV₀ j) (hvV j) (hW' j)
  choose n b hn hb using fun j => exists_pow_lift_on_affine_open i hi.surjective (hWa j) (hW' j)
  let r (j : ι) := v j ^ n j
  let W (j : ι) := S.basicOpen (b j)
  let W₀ (j : ι) := S₀.basicOpen (α (r j))
  let Uj (j : ι) : (Spec R).Opens := PrimeSpectrum.basicOpen (r j)
  have hb' (j : ι) : α (r j) = β (b j) := by
    change α (v j ^ n j) = β (b j)
    rw [map_pow]
    exact (hb j).symm
  have hW (j : ι) : i ⁻¹ᵁ W j = W₀ j := by
    rw [show W j = _ from rfl, i.preimage_basicOpen]
    exact congrArg S₀.basicOpen (hb' j).symm
  have hW₀ (j : ι) : π₀ ⁻¹ᵁ Uj j = W₀ j := hpre _
  have hWaff (j : ι) : IsAffineOpen (W j) := by
    suffices W j = W' j by rw [this]; exact hWa j
    apply opens_preimage_injective i hi.surjective
    change i ⁻¹ᵁ W j = i ⁻¹ᵁ W' j
    rw [hW, hW']
    change S₀.basicOpen (α (v j ^ n j)) = S₀.basicOpen (α (v j))
    rw [map_pow, S₀.basicOpen_pow _ (hn j)]
  have hlj (j : ι) (x : R) : ∃ (l : ℕ) (y : B), 0 < l ∧ β y = α ((r j * x) ^ l) := by
    let O := transportOpen i hi (π₀ ⁻¹ᵁ PrimeSpectrum.basicOpen (r j * x))
    have hO : i ⁻¹ᵁ O = S₀.basicOpen (α (r j) * α x) := by
      rw [preimage_transportOpen, hpre, map_mul]
    obtain ⟨l, y, hl, hy⟩ := exists_pow_lift_on_affine_open i hi.surjective
      (affine_principal_product i hi.surjective (hWaff j) (hW j) hO) hO
    exact ⟨l, y, hl, by rw [map_pow, map_mul]; exact hy⟩
  have hpow (j : ι) : Uj j = PrimeSpectrum.basicOpen (v j) :=
    PrimeSpectrum.basicOpen_pow _ _ (hn j)
  have hrU : (⨆ j, Uj j) = U := by simp only [hpow]; exact hvU
  have hrm : (Ideal.span (Set.range r)).radical = m.asIdeal := by
    apply radical_span_of_complement_basicOpen
    change (⋃ j, (Uj j : Set (Spec R)))ᶜ = {m}
    simpa only [Opens.coe_iSup] using
      (congrArg (fun O : (Spec R).Opens => (O : Set (Spec R))ᶜ) hrU).trans hU
  let L (j : ι) := Γ(Spec R, Uj j)
  let M (j : ι) := Γ(S, W j)
  let N (j : ι) := Γ(S₀, W₀ j)
  letI (j : ι) : Algebra A (M j) := (a ≫ res (le_top : W j ≤ ⊤)).hom.toAlgebra
  letI (j : ι) : Algebra B (M j) := (res (le_top : W j ≤ ⊤)).hom.toAlgebra
  letI (j : ι) : Algebra T (N j) := (res (le_top : W₀ j ≤ ⊤)).hom.toAlgebra
  letI (j : ι) : IsScalarTower A B (M j) := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI (j : ι) : Algebra R (L j) := inferInstanceAs (Algebra R Γ(Spec R, Uj j))
  letI (j : ι) : IsLocalization.Away (r j) (L j) := inferInstanceAs
    (IsLocalization.Away (r j) Γ(Spec R, Uj j))
  letI (j : ι) : IsLocalization.Away (b j) (M j) := isLocalization_basicOpen_of_qcqs
    (X := S) (U := ⊤) CompactSpace.isCompact_univ (IsQuasiSeparated.of_quasiSeparatedSpace _) (b j)
  letI (j : ι) : IsLocalization.Away (α (r j)) (N j) := isLocalization_basicOpen_of_qcqs
    (X := S₀) (U := ⊤) CompactSpace.isCompact_univ (IsQuasiSeparated.of_quasiSeparatedSpace _) (α (r j))
  let δ (j : ι) := (π₀.appLE (Uj j) (W₀ j) (hW₀ j).ge).hom
  let γ (j : ι) := (i.appLE (W j) (W₀ j) (hW j).ge).hom
  have hδ (j : ι) : Function.Bijective (δ j) := by
    have hle : Uj j ≤ U := (le_iSup Uj j).trans hrU.le
    have himage : U.ι ''ᵁ (U.ι ⁻¹ᵁ Uj j) = Uj j := by
      rw [U.ι.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι, inf_eq_right.mpr hle]
    haveI : IsIso (π₀ ∣_ Uj j) := by
      rw [← himage]
      apply (MorphismProperty.arrow_mk_iso_iff (.isomorphisms _)
        (morphismRestrictRestrict π₀ U (U.ι ⁻¹ᵁ Uj j))).mp
      exact IsZariskiLocalAtTarget.restrict (P := .isomorphisms _)
        (f := π₀ ∣_ U) inferInstance _
    haveI := isIso_app_of_isIso_restrict π₀ (Uj j)
    haveI : IsIso (π₀.appLE (Uj j) (W₀ j) (hW₀ j).ge) := by
      rw [Scheme.Hom.appLE]
      exact IsIso.comp_isIso' (inferInstanceAs (IsIso (π₀.app (Uj j))))
        (inferInstanceAs (IsIso (S₀.presheaf.map (eqToHom (hW₀ j).symm).op)))
    exact ConcreteCategory.bijective_of_isIso _
  have hd (j : ι) (x : R) : δ j (algebraMap R (L j) x) = algebraMap T (N j) (α x) := by
    change π₀.appLE (Uj j) (W₀ j) _ (algebraMap R Γ(Spec R, Uj j) x) =
      res le_top (α₀ x)
    simpa only [hπ₀] using appLE_sectionMap_algebraMap S₀ α₀ (Uj j) (W₀ j)
      (by rw [hπ₀, hW₀]) x
  have hg (j : ι) (x : B) : γ j (algebraMap B (M j) x) = algebraMap T (N j) (β x) := by
    change i.appLE (W j) (W₀ j) _ (res le_top x) = res le_top (i.appTop x)
    rw [← CommRingCat.comp_apply, i.map_appLE]
    rfl
  have hftM (j : ι) : Algebra.FiniteType A (M j) := by
    have hft' := HasRingHomProperty.appLE (P := @LocallyOfFiniteType) (f := p)
      inferInstance ⟨⊤, isAffineOpen_top _⟩ ⟨W j, hWaff j⟩ (by simp)
    have h := RingHom.FiniteType.comp hft' (RingHom.FiniteType.of_surjective _
      (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of A)).inv).2)
    apply RingHom.finiteType_algebraMap.mp
    convert h using 1
    ext x
    change res le_top (a x) =
      p.appLE ⊤ (W j) _ ((Scheme.ΓSpecIso (CommRingCat.of A)).inv x)
    rfl
  letI := hftM
  obtain ⟨D, _, _, _, f, g, s, hf, hfnil, hfg, hsg, hloc⟩ :=
    chart_algebra_from_local_data (k := k) α β (fun y hy =>
      nilpotent_of_app_zero i hi.surjective CompactSpace.isCompact_univ y hy)
      r m.asIdeal hrm hlj b hb' (fun j => ↥(L j)) (fun j => ↥(M j))
      (fun j => ↥(N j)) δ γ hδ hd hg
  let D' := CommRingCat.of D
  let π := sectionMap S (CommRingCat.ofHom g.toRingHom)
  let j := Spec.map (CommRingCat.ofHom f.toRingHom)
  let q := Spec.map (CommRingCat.ofHom (algebraMap A D))
  let Fj (l : ι) : (Spec D').Opens := PrimeSpectrum.basicOpen (s l)
  let V := ⨆ l, Fj l
  haveI : IsFinite j := (IsFinite.SpecMap_iff _).mpr hf
  haveI : LocallyOfFiniteType q := (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mpr
    (RingHom.finiteType_algebraMap.mpr inferInstance)
  have hpreV : j ⁻¹ᵁ V = U := by
    rw [j.preimage_iSup, ← hrU]
    congr 1
    funext l
    simp [Fj, Uj, j, (hsg l).1] <;> rfl
  have hw : i ≫ π = π₀ ≫ j := by
    rw [show π = _ from rfl, sectionMap_comp, ← hπ₀, show j = _ from rfl, sectionMap_spec_comp]
    congr 1
    exact CommRingCat.hom_ext (RingHom.ext fun x => (DFunLike.congr_fun hfg x).symm)
  have hiso (l : ι) : IsIso (π ∣_ Fj l) := by
    have hWπ : π ⁻¹ᵁ Fj l = W l := by
      rw [show π = _ from rfl, show Fj l = _ from rfl, sectionMap_preimage_basicOpen]
      exact congrArg (fun x : B => S.basicOpen x) (hsg l).2
    letI : Algebra D Γ(Spec D', Fj l) := spec_sections_algebra D' (Fj l)
    letI : IsLocalization.Away (s l) Γ(Spec D', Fj l) :=
      spec_basicOpen_localization D' (s l)
    have hbL : Function.Bijective (π.appLE (Fj l) (W l) hWπ.ge) :=
      hloc l Γ(Spec D', Fj l) (π.appLE (Fj l) (W l) hWπ.ge).hom
        (appLE_sectionMap_algebraMap S _ (Fj l) (W l) hWπ.ge)
    haveI : IsIso (res hWπ.ge) := isIso_res_of_eq hWπ
    haveI : IsIso (π.app (Fj l)) := by
      haveI : IsIso (π.app (Fj l) ≫ res hWπ.ge) :=
        (ConcreteCategory.isIso_iff_bijective _).mpr hbL
      exact IsIso.of_isIso_comp_right _ (res hWπ.ge)
    exact isIso_restrict_of_iso_app π (Fj l) (IsAffineOpen.Spec_basicOpen _)
      (hWπ.symm ▸ hWaff l)
  haveI : IsIso (π ∣_ V) := isIso_restrict_iSup π Fj hiso
  have hj := chart_homeomorph i hi.injective π₀ π j (finite_spec_surjective _ hfnil)
    U V hpreV (by rw [hU]; exact Set.subsingleton_singleton) hw
  refine ⟨D', π, j, q, V, inferInstance, hj, inferInstance, hpreV, inferInstance, hw, ?_, ?_⟩
  · rw [show π = _ from rfl, show q = _ from rfl, sectionMap_spec_comp, ← hp']
    congr 1
    exact CommRingCat.hom_ext (RingHom.ext g.commutes)
  · rw [show j = _ from rfl, show q = _ from rfl, ← Spec.map_comp]
    congr 1
    exact CommRingCat.hom_ext (RingHom.ext f.commutes)

namespace ContractionGluing

private noncomputable abbrev opensCover {S : Scheme.{u}} {ι : Type u}
    (E : ι → S.Opens) (hE : (⨆ i, E i) = ⊤) : S.OpenCover where
  I₀ := ι
  X i := E i
  f i := (E i).ι
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    refine ⟨fun x => ?_, inferInstance⟩
    have h : x ∈ (⨆ i, E i) := by rw [hE]; trivial
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp h
    exact ⟨i, ⟨x, hi⟩, rfl⟩

private theorem opens_inf_pullback {S : Scheme.{u}} {A B O : S.Opens} (ha : A ≤ O) (hb : B ≤ O) :
    IsPullback (S.homOfLE (inf_le_left : A ⊓ B ≤ A))
      (S.homOfLE (inf_le_right : A ⊓ B ≤ B)) (S.homOfLE ha) (S.homOfLE hb) := by
  apply IsOpenImmersion.isPullback
  · simp
  · rw [Scheme.opensRange_homOfLE, Scheme.opensRange_homOfLE]
    ext x
    have he := congrArg (fun f : (↑B : Scheme) ⟶ S => f x) (S.homOfLE_ι hb)
    change O.ι (S.homOfLE hb x) ∈ A ↔ B.ι x ∈ A ∧ B.ι x ∈ B
    change O.ι (S.homOfLE hb x) = B.ι x at he
    rw [he]
    exact ⟨fun hx => ⟨hx, x.2⟩, And.left⟩

private theorem opens_inf_pullback_ι {S : Scheme.{u}} (A B : S.Opens) :
    IsPullback (S.homOfLE (inf_le_left : A ⊓ B ≤ A))
      (S.homOfLE (inf_le_right : A ⊓ B ≤ B)) A.ι B.ι := by
  apply IsOpenImmersion.isPullback
  · simp
  · rw [Scheme.Opens.opensRange_ι, Scheme.opensRange_homOfLE]
    ext x
    exact ⟨fun hx => ⟨hx, x.2⟩, And.left⟩

private theorem glue_compatibility {S T : Scheme.{u}} {ι : Type u}
    (E : ι → S.Opens) (c : ∀ i, (E i : Scheme) ⟶ T)
    (h : ∀ i j, i ≠ j →
      S.homOfLE (inf_le_left : E i ⊓ E j ≤ E i) ≫ c i =
      S.homOfLE (inf_le_right : E i ⊓ E j ≤ E j) ≫ c j) :
    ∀ i j, pullback.fst (E i).ι (E j).ι ≫ c i =
      pullback.snd (E i).ι (E j).ι ≫ c j := by
  intro i j
  by_cases hij : i = j
  · subst j
    rw [fst_eq_snd_of_mono_eq]
  · let p := opens_inf_pullback_ι (E i) (E j)
    rw [← cancel_epi p.isoPullback.hom, p.isoPullback_hom_fst_assoc, p.isoPullback_hom_snd_assoc]
    exact h i j hij

section Glue

variable {S : Scheme.{u}} {ι : Type u}
variable (E G : ι → S.Opens) (hGE : ∀ i, G i ≤ E i)
variable (D : ι → Scheme.{u}) (π : ∀ i, (E i : Scheme) ⟶ D i)
variable (hg : ∀ i, IsOpenImmersion (S.homOfLE (hGE i) ≫ π i))
variable (hG : ∀ i j, i ≠ j → E i ⊓ E j ≤ G i)

private noncomputable def overlapMap (i j : ι) :
    (↑(E i ⊓ E j) : Scheme) ⟶ D i :=
  S.homOfLE inf_le_left ≫ π i

include hg hG in
private theorem overlapMap_open (i j : ι) (h : i ≠ j) :
    IsOpenImmersion (overlapMap E D π i j) := by
  haveI := hg i
  have he : overlapMap E D π i j =
      S.homOfLE (hG i j h) ≫ (S.homOfLE (hGE i) ≫ π i) := by
    simp [overlapMap, ← Category.assoc]
  rw [he]
  infer_instance

include hg hG in
private theorem overlap_pullback (i j k : ι) (hij : i ≠ j) (hik : i ≠ k) :
    IsPullback
      (S.homOfLE (inf_le_left : (E i ⊓ E j) ⊓ (E i ⊓ E k) ≤ E i ⊓ E j))
      (S.homOfLE (inf_le_right : (E i ⊓ E j) ⊓ (E i ⊓ E k) ≤ E i ⊓ E k))
      (overlapMap E D π i j) (overlapMap E D π i k) := by
  let g := S.homOfLE (hGE i) ≫ π i
  haveI : IsOpenImmersion g := hg i
  have h : IsPullback (S.homOfLE (hG i k hik))
      (𝟙 (↑(E i ⊓ E k) : Scheme)) g (S.homOfLE (hG i k hik) ≫ g) :=
    IsPullback.of_vert_isIso_mono ⟨by simp⟩
  have hm := (opens_inf_pullback (hG i j hij) (hG i k hik)).paste_vert h
  simpa only [overlapMap, Category.comp_id, ← Category.assoc, Scheme.homOfLE_homOfLE, g] using hm

private theorem overlap_cycle_le (i j k : ι) :
    (E i ⊓ E j) ⊓ (E i ⊓ E k) ≤ (E j ⊓ E k) ⊓ (E j ⊓ E i) := by
  intro x hx
  exact ⟨⟨hx.1.2, hx.2.2⟩, hx.1.2, hx.1.1⟩

private noncomputable def overlapTrans (i j : ι) :
    (↑(E i ⊓ E j) : Scheme) ⟶ (↑(E j ⊓ E i) : Scheme) :=
  S.homOfLE (inf_comm (a := E i) (b := E j)).le

private noncomputable def overlapTransTriple (i j k : ι) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    pullback (overlapMap E D π i j) (overlapMap E D π i k) ⟶
      pullback (overlapMap E D π j k) (overlapMap E D π j i) :=
  (overlap_pullback E G hGE D π hg hG i j k hij hik).isoPullback.inv ≫
    S.homOfLE (overlap_cycle_le E i j k) ≫
    (overlap_pullback E G hGE D π hg hG j k i hjk hij.symm).isoPullback.hom

set_option maxHeartbeats 500000 in
private noncomputable abbrev chartGlueCore : CategoryTheory.GlueData' Scheme.{u} where
  J := ι
  U := D
  V i j _ := ↑(E i ⊓ E j)
  f i j _ := overlapMap E D π i j
  f_mono i j h := by
    haveI := overlapMap_open E G hGE D π hg hG i j h
    infer_instance
  t i j _ := overlapTrans E i j
  t_inv i j _ := by simp only [overlapTrans, Scheme.homOfLE_homOfLE, Scheme.homOfLE_rfl]
  t' := overlapTransTriple E G hGE D π hg hG
  t_fac i j k hij hik hjk := by
    let e := (overlap_pullback E G hGE D π hg hG i j k hij hik).isoPullback
    rw [← cancel_epi e.hom]
    simp [e, overlapTransTriple, overlapTrans]
  cocycle i j k hij hik hjk := by
    let e := (overlap_pullback E G hGE D π hg hG i j k hij hik).isoPullback
    rw [← cancel_epi e.hom]
    simp [e, overlapTransTriple]

private noncomputable abbrev chartGlue : Scheme.GlueData :=
  { CategoryTheory.GlueData.ofGlueData' (chartGlueCore E G hGE D π hg hG) with
    f_open := by
      classical
      intro i j
      change IsOpenImmersion ((chartGlueCore E G hGE D π hg hG).f' i j)
      unfold CategoryTheory.GlueData'.f'
      split
      · infer_instance
      · rename_i h
        exact @IsOpenImmersion.comp _ _ _ _ _ inferInstance
          (overlapMap_open E G hGE D π hg hG i j h) }

end Glue



section GlueMaps

variable {S : Scheme.{u}} {ι : Type u}
variable (E G : ι → S.Opens) (hGE : ∀ i, G i ≤ E i)
variable (D : ι → Scheme.{u}) (π : ∀ i, (E i : Scheme) ⟶ D i)
variable (hg : ∀ i, IsOpenImmersion (S.homOfLE (hGE i) ≫ π i))
variable (hG : ∀ i j, i ≠ j → E i ⊓ E j ≤ G i)


private theorem chartGlue_V (i j : ι) (hij : i ≠ j) :
    (chartGlue E G hGE D π hg hG).V (i, j) = (↑(E i ⊓ E j) : Scheme) := by
  classical
  exact dif_neg hij

private theorem chartGlue_f (i j : ι) (hij : i ≠ j) :
    (chartGlue E G hGE D π hg hG).f i j = eqToHom (chartGlue_V E G hGE D π hg hG i j hij) ≫ overlapMap E D π i j := by
  classical
  change (chartGlueCore E G hGE D π hg hG).f' i j = _
  unfold CategoryTheory.GlueData'.f'
  split
  · contradiction
  · rfl

private theorem chartGlue_t (i j : ι) (hij : i ≠ j) :
    (chartGlue E G hGE D π hg hG).t i j = eqToHom (chartGlue_V E G hGE D π hg hG i j hij) ≫
      overlapTrans E i j ≫ eqToHom (chartGlue_V E G hGE D π hg hG j i hij.symm).symm := by
  classical
  unfold chartGlue CategoryTheory.GlueData.ofGlueData'
  dsimp only
  split
  · contradiction
  · rfl

private theorem cast_trans_comp {X X' Y Y' Z : Scheme.{u}}
    (hX : X = X') (hY : Y = Y') (t : X' ⟶ Y') (g : Y' ⟶ Z) :
    (eqToHom hX ≫ t ≫ eqToHom hY.symm) ≫ (eqToHom hY ≫ g) =
      eqToHom hX ≫ t ≫ g := by
  subst X'
  subst Y'
  simp

private theorem chartGlue_t_f (i j : ι) (hij : i ≠ j) :
    (chartGlue E G hGE D π hg hG).t i j ≫ (chartGlue E G hGE D π hg hG).f j i =
      eqToHom (chartGlue_V E G hGE D π hg hG i j hij) ≫
        overlapTrans E i j ≫ overlapMap E D π j i := by
  rw [chartGlue_t E G hGE D π hg hG i j hij,
    chartGlue_f E G hGE D π hg hG j i hij.symm]
  exact cast_trans_comp _ _ _ _

private theorem chartGlue_overlap (i j : ι) (hij : i ≠ j) :
    overlapMap E D π i j ≫ (chartGlue E G hGE D π hg hG).ι i =
      overlapTrans E i j ≫ overlapMap E D π j i ≫ (chartGlue E G hGE D π hg hG).ι j := by
  classical
  have h := (chartGlue E G hGE D π hg hG).glue_condition i j
  rw [← Category.assoc, chartGlue_t_f E G hGE D π hg hG i j hij,
    chartGlue_f E G hGE D π hg hG i j hij] at h
  let e := eqToHom (chartGlue_V E G hGE D π hg hG i j hij)
  apply (cancel_epi e).mp
  exact (Category.assoc e _ _).symm.trans (h.symm.trans (Category.assoc e _ _))

private theorem chartGlue_eq_of_ne (i j : ι) (hij : i ≠ j) (y : D i) (z : D j)
    (h : (chartGlue E G hGE D π hg hG).ι i y = (chartGlue E G hGE D π hg hG).ι j z) :
    ∃ x : (↑(E i ⊓ E j) : Scheme), overlapMap E D π i j x = y ∧
      (overlapTrans E i j ≫ overlapMap E D π j i) x = z := by
  classical
  obtain ⟨x, hx, hx'⟩ := ((chartGlue E G hGE D π hg hG).ι_eq_iff i j y z).mp h
  let e := eqToHom (chartGlue_V E G hGE D π hg hG i j hij)
  refine ⟨e x, ?_, ?_⟩
  · rw [chartGlue_f E G hGE D π hg hG i j hij] at hx
    exact hx
  · rw [chartGlue_t_f E G hGE D π hg hG i j hij] at hx'
    exact hx'

private theorem chartGlue_desc {B : Scheme.{u}} (q : ∀ i, D i ⟶ B)
    (hq : ∀ i j, i ≠ j → overlapMap E D π i j ≫ q i =
      overlapTrans E i j ≫ overlapMap E D π j i ≫ q j) :
    ∃ (q' : (chartGlue E G hGE D π hg hG).glued ⟶ B), ∀ i, (chartGlue E G hGE D π hg hG).ι i ≫ q' = q i := by
  classical
  let H := (chartGlue E G hGE D π hg hG).toGlueData
  have hcol (J : Scheme.GlueData.{u}) : HasMulticoequalizer J.toGlueData.diagram := by
    infer_instance
  haveI : HasMulticoequalizer H.diagram := hcol (chartGlue E G hGE D π hg hG)
  have h (i j : ι) : H.diagram.fst (i, j) ≫ q i = H.diagram.snd (i, j) ≫ q j := by
    change (chartGlue E G hGE D π hg hG).f i j ≫ q i = ((chartGlue E G hGE D π hg hG).t i j ≫ (chartGlue E G hGE D π hg hG).f j i) ≫ q j
    by_cases hij : i = j
    · subst j
      have ht : (chartGlue E G hGE D π hg hG).t i i = 𝟙 _ := H.t_id i
      rw [ht, Category.id_comp]
    · rw [chartGlue_t_f E G hGE D π hg hG i j hij, chartGlue_f E G hGE D π hg hG i j hij]
      let e := eqToHom (chartGlue_V E G hGE D π hg hG i j hij)
      exact (Category.assoc e _ _).trans
        ((congrArg (fun k : (↑(E i ⊓ E j) : Scheme) ⟶ B => e ≫ k)
          ((hq i j hij).trans (Category.assoc _ _ _).symm)).trans
            (Category.assoc e _ _).symm)
  exact ⟨Multicoequalizer.desc H.diagram B q (fun a => h a.1 a.2),
    fun i => Multicoequalizer.π_desc H.diagram B q _ i⟩

end GlueMaps



private theorem resLE_left_natural {S T : Scheme.{u}} (f : S ⟶ T)
    {A A' : S.Opens} {B B' : T.Opens} (hA : A ≤ A') (hB : B ≤ B')
    (h : A ≤ f ⁻¹ᵁ B) (h' : A' ≤ f ⁻¹ᵁ B') :
    f.resLE B A h ≫ T.homOfLE hB = S.homOfLE hA ≫ f.resLE B' A' h' := by
  simp [← cancel_mono B'.ι]

private theorem resLE_point {S T : Scheme.{u}} (f : S ⟶ T)
    {A : S.Opens} {B : T.Opens} (h : A ≤ f ⁻¹ᵁ B) (x : (↑A : Scheme)) :
    B.ι (f.resLE B A h x) = f (A.ι x) :=
  congrArg (fun g : (↑A : Scheme) ⟶ T => g x) (f.resLE_comp_ι h)

private theorem homOfLE_point {S : Scheme.{u}} {A B : S.Opens} (h : A ≤ B) (x : (↑A : Scheme)) :
    B.ι (S.homOfLE h x) = A.ι x :=
  congrArg (fun g : (↑A : Scheme) ⟶ S => g x) (S.homOfLE_ι h)

private theorem isIso_restrict_below {S T : Scheme.{u}} (g : S ⟶ T)
    {U V : T.Opens} (h : V ≤ U) [IsIso (g ∣_ U)] :
    IsIso (g ∣_ V) := by
  have hi : U.ι ''ᵁ (U.ι ⁻¹ᵁ V) = V := by
    rw [U.ι.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι, inf_eq_right.mpr h]
  rw [← hi]
  exact (MorphismProperty.arrow_mk_iso_iff (.isomorphisms _)
    (morphismRestrictRestrict g U (U.ι ⁻¹ᵁ V))).mp
      (inferInstance : IsIso ((g ∣_ U) ∣_ (U.ι ⁻¹ᵁ V)))

private theorem isIso_resLE_of_eq {S T : Scheme.{u}} (g : S ⟶ T)
    (U : T.Opens) (W : S.Opens) (hW : W = g ⁻¹ᵁ U) [IsIso (g ∣_ U)] :
    IsIso (g.resLE U W hW.le) := by
  subst W
  rw [Scheme.Hom.resLE_eq_morphismRestrict]
  infer_instance

private theorem open_of_iso_on {S T Y : Scheme.{u}} (g : S ⟶ T)
    (U : T.Opens) [IsIso (g ∣_ U)] (a : Y ⟶ S) [IsOpenImmersion a]
    (h : a.opensRange ≤ g ⁻¹ᵁ U) : IsOpenImmersion (a ≫ g) := by
  let k := S.homOfLE h
  have he : a ≫ g = a.isoOpensRange.hom ≫ k ≫ (g ∣_ U) ≫ U.ι := by
    simp [k, morphismRestrict_ι]
  rw [he]
  infer_instance

private theorem isIso_restrict_of_open_pullback {S T E D : Scheme.{u}}
    (π : S ⟶ T) (i : E ⟶ S) (a : D ⟶ T) [IsOpenImmersion a]
    (g : E ⟶ D) (h : IsPullback g i a π) (V : D.Opens) [IsIso (g ∣_ V)] :
    IsIso (π ∣_ (a ''ᵁ V)) := by
  have he : (V.ι ≫ a).opensRange = a ''ᵁ V := by
    rw [Scheme.Hom.opensRange_comp, Scheme.Opens.opensRange_ι]
  rw [← he]
  apply (MorphismProperty.arrow_mk_iso_iff (.isomorphisms _)
    (morphismRestrictOpensRange π (V.ι ≫ a))).mpr
  have h' := ((isPullback_morphismRestrict g V).paste_vert h).flip
  change IsIso (pullback.snd π (V.ι ≫ a))
  rw [← h'.isoPullback_inv_snd]
  infer_instance

set_option maxHeartbeats 1500000 in
private theorem glue_contraction_charts
    {S₀ S T₀ B₀ B : Scheme.{u}} (i : S₀ ⟶ S) (hi : IsHomeomorph i)
    (π₀ : S₀ ⟶ T₀) (hπ₀ : Function.Surjective π₀)
    (U : T₀.Opens) [IsIso (π₀ ∣_ U)]
    (p : S ⟶ B) (q₀ : T₀ ⟶ B₀) (e : B₀ ⟶ B)
    {ι : Type u} (W : ι → T₀.Opens) (hW : (⨆ a, W a) = ⊤)
    (hdisj : ∀ a b, a ≠ b → W a ⊓ W b ≤ U)
    (E : ι → S.Opens) (hE : ∀ a, i ⁻¹ᵁ E a = π₀ ⁻¹ᵁ W a)
    (D : ι → Scheme.{u}) (g : ∀ a, (↑(E a) : Scheme) ⟶ D a)
    (j : ∀ a, (↑(W a) : Scheme) ⟶ D a) (q : ∀ a, D a ⟶ B)
    (V : ∀ a, (D a).Opens) (hj : ∀ a, IsHomeomorph (j a))
    (hfin : ∀ a, IsFinite (j a)) (hft : ∀ a, LocallyOfFiniteType (q a))
    (hV : ∀ a, j a ⁻¹ᵁ V a = (W a).ι ⁻¹ᵁ U)
    (hiso : ∀ a, IsIso (g a ∣_ V a))
    (hiw : ∀ a,
      i.resLE (E a) (π₀ ⁻¹ᵁ W a) (hE a).ge ≫ g a = (π₀ ∣_ W a) ≫ j a)
    (hgq : ∀ a, g a ≫ q a = (E a).ι ≫ p)
    (hjq : ∀ a, j a ≫ q a = (W a).ι ≫ q₀ ≫ e) :
    ∃ (T : Scheme.{u}) (π : S ⟶ T) (J : T₀ ⟶ T) (Q : T ⟶ B) (O : T.Opens),
      IsFinite J ∧ IsHomeomorph J ∧ LocallyOfFiniteType Q ∧ J ⁻¹ᵁ O = U ∧
      IsIso (π ∣_ O) ∧ i ≫ π = π₀ ≫ J ∧ π ≫ Q = p ∧ J ≫ Q = q₀ ≫ e := by
  classical
  let F : S → T₀ := fun x => π₀ ((hi.homeomorph i).symm x)
  have hF (x : S₀) : F (i x) = π₀ x := by
    change π₀ ((hi.homeomorph i).symm ((hi.homeomorph i) x)) = _
    rw [Homeomorph.symm_apply_apply]
  have hFE (a : ι) (x : S) : x ∈ E a ↔ F x ∈ W a := by
    obtain ⟨y, rfl⟩ := hi.surjective x
    rw [hF]
    change y ∈ i ⁻¹ᵁ E a ↔ y ∈ π₀ ⁻¹ᵁ W a
    rw [hE]
  have heCover : (⨆ a, E a) = ⊤ := by
    apply top_unique
    intro x _
    have hx : F x ∈ (⨆ a, W a) := by rw [hW]; trivial
    obtain ⟨a, ha⟩ := Opens.mem_iSup.mp hx
    exact Opens.mem_iSup.mpr ⟨a, (hFE a x).mpr ha⟩
  let label (a : ι) (y : D a) : T₀ := (W a).ι (((hj a).homeomorph (j a)).symm y)
  have hlabel (a : ι) (t : (↑(W a) : Scheme)) : label a (j a t) = (W a).ι t := by
    change (W a).ι (((hj a).homeomorph (j a)).symm (((hj a).homeomorph (j a)) t)) = _
    rw [Homeomorph.symm_apply_apply]
  have hlabelg (a : ι) (x : (↑(E a) : Scheme)) : label a (g a x) = F ((E a).ι x) := by
    obtain ⟨y, hy⟩ := hi.surjective ((E a).ι x)
    have hym : y ∈ π₀ ⁻¹ᵁ W a := by
      have h := (hFE a (i y)).mp (by rw [hy]; exact x.2)
      change π₀ y ∈ W a
      simpa only [hF] using h
    let z : (↑(π₀ ⁻¹ᵁ W a) : Scheme) := ⟨y, hym⟩
    have hz : i.resLE (E a) (π₀ ⁻¹ᵁ W a) (hE a).ge z = x := by
      apply (E a).ι.injective
      rw [resLE_point]
      exact hy
    have hc := congrArg (fun m : (↑(π₀ ⁻¹ᵁ W a) : Scheme) ⟶ D a => m z) (hiw a)
    change g a (i.resLE (E a) (π₀ ⁻¹ᵁ W a) (hE a).ge z) = j a ((π₀ ∣_ W a) z) at hc
    rw [hz] at hc
    rw [hc, hlabel]
    change ((π₀ ∣_ W a) z).1 = F ((E a).ι x)
    rw [morphismRestrict_base_coe, ← hy, hF]
  have hvlabel (a : ι) (y : D a) : y ∈ V a ↔ label a y ∈ U := by
    obtain ⟨t, rfl⟩ := (hj a).surjective y
    rw [hlabel]
    change t ∈ j a ⁻¹ᵁ V a ↔ t ∈ (W a).ι ⁻¹ᵁ U
    rw [hV]
  let G (a : ι) := (E a).ι ''ᵁ (g a ⁻¹ᵁ V a)
  have hGE (a : ι) : G a ≤ E a := by
    exact (E a).ι.image_le_opensRange _ |>.trans (Scheme.Opens.opensRange_ι _).le
  have hpreG (a : ι) : (E a).ι ⁻¹ᵁ G a = g a ⁻¹ᵁ V a :=
    (E a).ι.preimage_image_eq _
  have hGa (a : ι) : IsOpenImmersion (S.homOfLE (hGE a) ≫ g a) := by
    haveI := hiso a
    apply open_of_iso_on (g a) (V a)
    rw [Scheme.opensRange_homOfLE, hpreG]
  have hG (a b : ι) (hab : a ≠ b) : E a ⊓ E b ≤ G a := by
    intro x hx
    have hu : F x ∈ U := hdisj a b hab ⟨(hFE a x).mp hx.1, (hFE b x).mp hx.2⟩
    let y : (↑(E a) : Scheme) := ⟨x, hx.1⟩
    have hy : y ∈ g a ⁻¹ᵁ V a := by
      change g a y ∈ V a
      rwa [hvlabel, hlabelg]
    exact ⟨y, hy, rfl⟩
  let d := chartGlue E G hGE D g hGa hG
  let T := d.glued
  let a (l : ι) : D l ⟶ T := d.ι l
  haveI ha (l : ι) : IsOpenImmersion (a l) := d.ι_isOpenImmersion l
  have hcompat (l m : ι) (hlm : l ≠ m) :
      overlapMap E D g l m ≫ a l = overlapTrans E l m ≫ overlapMap E D g m l ≫ a m :=
    chartGlue_overlap E G hGE D g hGa hG l m hlm
  let ec := opensCover E heCover
  let wc := opensCover W hW
  let π' : S ⟶ T := ec.glueMorphisms (fun l => g l ≫ a l)
    (glue_compatibility E _ (by
      intro l m hlm
      change S.homOfLE (inf_le_left : E l ⊓ E m ≤ E l) ≫ g l ≫ a l =
        S.homOfLE (inf_le_right : E l ⊓ E m ≤ E m) ≫ g m ≫ a m
      simpa only [overlapMap, overlapTrans, Category.assoc, Scheme.homOfLE_homOfLE_assoc]
        using hcompat l m hlm))
  have hπ' (l : ι) : (E l).ι ≫ π' = g l ≫ a l := ec.ι_glueMorphisms _ _ l
  obtain ⟨Q, hQ⟩ := chartGlue_desc E G hGE D g hGa hG q (by
    intro l m hlm
    simp only [overlapMap, overlapTrans, Category.assoc, hgq, Scheme.homOfLE_ι_assoc])
  have hjcompat (l m : ι) (hlm : l ≠ m) :
      T₀.homOfLE (inf_le_left : W l ⊓ W m ≤ W l) ≫ j l ≫ a l =
      T₀.homOfLE (inf_le_right : W l ⊓ W m ≤ W m) ≫ j m ≫ a m := by
    have hi' : π₀ ⁻¹ᵁ (W l ⊓ W m) ≤ i ⁻¹ᵁ (E l ⊓ E m) := by
      rw [i.preimage_inf, hE, hE, π₀.preimage_inf]
    let f' := i.resLE (E l ⊓ E m) (π₀ ⁻¹ᵁ (W l ⊓ W m)) hi'
    haveI := isIso_restrict_below π₀ (hdisj l m hlm)
    rw [← cancel_epi (π₀ ∣_ (W l ⊓ W m))]
    simp only [morphismRestrict_homOfLE_assoc, ← reassoc_of% (hiw l), ← reassoc_of% (hiw m)]
    have hleft : S₀.homOfLE (π₀.preimage_mono (inf_le_left : W l ⊓ W m ≤ W l)) ≫
        i.resLE (E l) (π₀ ⁻¹ᵁ W l) (hE l).ge =
        f' ≫ S.homOfLE (inf_le_left : E l ⊓ E m ≤ E l) :=
      (resLE_left_natural i _ _ _ _).symm
    have hright : S₀.homOfLE (π₀.preimage_mono (inf_le_right : W l ⊓ W m ≤ W m)) ≫
        i.resLE (E m) (π₀ ⁻¹ᵁ W m) (hE m).ge =
        f' ≫ S.homOfLE (inf_le_right : E l ⊓ E m ≤ E m) :=
      (resLE_left_natural i _ _ _ _).symm
    rw [reassoc_of% hleft, reassoc_of% hright]
    congr 1
    simpa only [overlapMap, overlapTrans, Category.assoc, Scheme.homOfLE_homOfLE_assoc]
      using hcompat l m hlm
  let J : T₀ ⟶ T := wc.glueMorphisms (fun l => j l ≫ a l)
    (glue_compatibility W _ hjcompat)
  have hJ (l : ι) : (W l).ι ≫ J = j l ≫ a l := wc.ι_glueMorphisms _ _ l
  have hJa (l : ι) (z : (↑(W l) : Scheme)) : J ((W l).ι z) = a l (j l z) :=
    congrArg (fun k : (↑(W l) : Scheme) ⟶ T => k z) (hJ l)
  have hπ'a (l : ι) (x : (↑(E l) : Scheme)) : π' ((E l).ι x) = a l (g l x) :=
    congrArg (fun k : (↑(E l) : Scheme) ⟶ T => k x) (hπ' l)
  have haLabel (l : ι) (y : D l) : J (label l y) = a l y := by
    obtain ⟨z, rfl⟩ := (hj l).surjective y
    rw [hlabel, hJa]
  have hpoint (l m : ι) (y : D l) (z : D m) (he : a l y = a m z) :
      label l y = label m z := by
    by_cases hlm : l = m
    · subst m
      exact congrArg (label l) ((a l).injective he)
    · obtain ⟨x, hx, hx'⟩ := chartGlue_eq_of_ne E G hGE D g hGa hG l m hlm y z he
      rw [← hx, ← hx']
      change label l (g l (S.homOfLE inf_le_left x)) =
        label m (g m (S.homOfLE inf_le_left (overlapTrans E l m x)))
      simp only [hlabelg, homOfLE_point, overlapTrans]
  have hJsurj : Function.Surjective J := by
    intro t
    obtain ⟨l, y, hy⟩ := d.ι_jointly_surjective t
    exact ⟨label l y, (haLabel l y).trans hy⟩
  have hJinj : Function.Injective J := by
    intro t t' ht
    obtain ⟨l, z, rfl⟩ := wc.exists_eq t
    obtain ⟨m, z', rfl⟩ := wc.exists_eq t'
    change J ((W l).ι z) = J ((W m).ι z') at ht
    rw [hJa, hJa] at ht
    simpa only [hlabel] using hpoint l m (j l z) (j m z') ht
  have hJpa (l : ι) : J ⁻¹ᵁ (a l).opensRange = W l := by
    ext x
    constructor
    · rintro ⟨y, hy⟩
      have he := hJinj ((haLabel l y).trans hy)
      rw [← he]
      exact (((hj l).homeomorph (j l)).symm y).2
    · intro hx
      exact ⟨j l ⟨x, hx⟩, (hJa l ⟨x, hx⟩).symm⟩
  have hπ'F (x : S) : π' x = J (F x) := by
    obtain ⟨l, y, rfl⟩ := ec.exists_eq x
    change π' ((E l).ι y) = J (F ((E l).ι y))
    rw [hπ'a, ← hlabelg, haLabel]
  have hπ'pa (l : ι) : π' ⁻¹ᵁ (a l).opensRange = E l := by
    ext x
    change π' x ∈ (a l).opensRange ↔ x ∈ E l
    rw [hπ'F, hFE]
    change F x ∈ J ⁻¹ᵁ (a l).opensRange ↔ _
    rw [hJpa]
  have hjpb (l : ι) : IsPullback (j l) (W l).ι (a l) J :=
    IsOpenImmersion.isPullback _ _ _ _ (hJ l) (by simpa using hJpa l)
  have hπpb (l : ι) : IsPullback (g l) (E l).ι (a l) π' :=
    IsOpenImmersion.isPullback _ _ _ _ (hπ' l) (by simpa using hπ'pa l)
  haveI : IsFinite J := by
    letI : IsZariskiLocalAtTarget (@IsFinite.{u}) :=
      @HasAffineProperty.instIsZariskiLocalAtTarget _ _
        IsFinite.instHasAffinePropertyAndIsAffineFiniteCarrierObjOppositeOpensCarrierCarrierCommRingCatPresheafOpOpensTopHomAppTop
    refine IsZariskiLocalAtTarget.of_openCover (P := @IsFinite.{u}) (f := J) d.openCover ?_
    intro l
    change IsFinite (pullback.snd J (a l))
    rw [← (hjpb l).flip.isoPullback_inv_snd]
    haveI := hfin l
    infer_instance
  have hJhome : IsHomeomorph J :=
    isHomeomorph_iff_continuous_isClosedMap_bijective.mpr
      ⟨J.continuous, J.isClosedMap, hJinj, hJsurj⟩
  have hQft : LocallyOfFiniteType Q := by
    letI : IsZariskiLocalAtSource (@LocallyOfFiniteType.{u}) :=
      HasRingHomProperty.instIsZariskiLocalAtSource (P := @LocallyOfFiniteType.{u})
        (Q := RingHom.FiniteType)
    refine IsZariskiLocalAtSource.of_openCover (P := @LocallyOfFiniteType.{u}) (f := Q) d.openCover ?_
    intro l
    change LocallyOfFiniteType (a l ≫ Q)
    rw [show a l ≫ Q = q l from hQ l]
    exact hft l
  let O := ⨆ l, a l ''ᵁ V l
  have hO : J ⁻¹ᵁ O = U := by
    ext t
    change J t ∈ O ↔ t ∈ U
    rw [Opens.mem_iSup]
    constructor
    · rintro ⟨l, y, hy, he⟩
      have hlt : label l y = t := hJinj ((haLabel l y).trans he)
      rw [← hlt]
      exact (hvlabel l y).mp hy
    · intro ht
      obtain ⟨l, y, rfl⟩ := wc.exists_eq t
      change _ ∈ _ at ht
      exact ⟨l, j l y, (hvlabel l (j l y)).mpr (by rw [hlabel]; exact ht), (hJa l y).symm⟩
  have hOi : IsIso (π' ∣_ O) := by
    apply isIso_restrict_iSup π'
    intro l
    haveI := hiso l
    exact isIso_restrict_of_open_pullback π' _ _ _ (hπpb l) _
  refine ⟨T, π', J, Q, O, inferInstance, hJhome, hQft, hO, hOi, ?_, ?_, ?_⟩
  · let sc := opensCover (fun l => π₀ ⁻¹ᵁ W l) (by rw [← π₀.preimage_iSup, hW]; simp)
    apply sc.hom_ext
    intro l
    change (π₀ ⁻¹ᵁ W l).ι ≫ i ≫ π' = (π₀ ⁻¹ᵁ W l).ι ≫ π₀ ≫ J
    rw [← Scheme.Hom.resLE_comp_ι_assoc i (hE l).ge, ← morphismRestrict_ι_assoc,
      hπ', hJ, ← reassoc_of% (hiw l)]
  · exact ec.hom_ext _ _ (fun l => by
      change ((E l).ι ≫ π') ≫ Q = _
      rw [hπ', Category.assoc, show a l ≫ Q = q l from hQ l, hgq])
  · exact wc.hom_ext _ _ (fun l => by
      change ((W l).ι ≫ J) ≫ Q = _
      rw [hJ, Category.assoc, show a l ≫ Q = q l from hQ l, hjq])

end ContractionGluing

private theorem transported_restriction {S₀ S : Scheme.{u}}
    (i : S₀ ⟶ S) [IsClosedImmersion i] (hi : IsHomeomorph i)
    (A : S₀.Opens) :
    let E := transportOpen i hi A
    let hiE := preimage_transportOpen i hi A
    let i' := i.resLE E A hiE.ge
    IsClosedImmersion i' ∧ IsHomeomorph i' := by
  intro E hiE i'
  have hpb : IsPullback i' A.ι E.ι i :=
    IsOpenImmersion.isPullback _ _ _ _ (i.resLE_comp_ι hiE.ge).symm (by simpa using hiE)
  haveI : IsClosedImmersion i' :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @IsClosedImmersion)
      hpb.flip inferInstance
  haveI : Surjective i := ⟨hi.surjective⟩
  haveI : Surjective i' :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @Surjective)
      hpb.flip inferInstance
  exact ⟨inferInstance, isHomeomorph_iff_continuous_isClosedMap_bijective.mpr
    ⟨i'.continuous, i'.isClosedEmbedding.isClosedMap, i'.isClosedEmbedding.injective,
      AlgebraicGeometry.Surjective.surj (f := i')⟩⟩

private theorem contraction_chart_on_open
    {k A : Type u} [Field k] [CommRing A] [Algebra k A] (e : A →ₐ[k] k)
    {S₀ S T₀ : Scheme.{u}} [QuasiSeparatedSpace S]
    (i : S₀ ⟶ S) [IsClosedImmersion i] (hi : IsHomeomorph i)
    (p : S ⟶ Spec (CommRingCat.of A)) [LocallyOfFiniteType p]
    (q₀ : T₀ ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType q₀]
    (π₀ : S₀ ⟶ T₀) [QuasiCompact π₀] (U : T₀.Opens) [IsIso (π₀ ∣_ U)]
    (hp : i ≫ p = π₀ ≫ q₀ ≫ Spec.map (CommRingCat.ofHom e.toRingHom))
    (W : T₀.Opens)
    (hW : W = U ∨ ∃ (x : T₀), x ∈ W ∧ IsClosed ({x} : Set T₀) ∧
      ∀ y ∈ W, y ∉ U ↔ y = x) :
    let E := transportOpen i hi (π₀ ⁻¹ᵁ W)
    let hiE := preimage_transportOpen i hi (π₀ ⁻¹ᵁ W)
    (W = U ∨ IsAffineOpen W) →
    ∃ (D : Scheme.{u}) (g : (↑E : Scheme) ⟶ D) (j : (↑W : Scheme) ⟶ D)
      (q : D ⟶ Spec (CommRingCat.of A)) (V : D.Opens),
      IsHomeomorph j ∧ IsFinite j ∧ LocallyOfFiniteType q ∧
      j ⁻¹ᵁ V = W.ι ⁻¹ᵁ U ∧ IsIso (g ∣_ V) ∧
      i.resLE E (π₀ ⁻¹ᵁ W) hiE.ge ≫ g = (π₀ ∣_ W) ≫ j ∧
      g ≫ q = E.ι ≫ p ∧ j ≫ q = W.ι ≫ q₀ ≫ Spec.map (CommRingCat.ofHom e.toRingHom) := by
  intro E hiE hWaff
  let i' := i.resLE E (π₀ ⁻¹ᵁ W) hiE.ge
  let p' := E.ι ≫ p
  haveI : LocallyOfFiniteType p' := inferInstanceAs (LocallyOfFiniteType (E.ι ≫ p))
  obtain ⟨hi'c, hi'h⟩ := transported_restriction i hi (π₀ ⁻¹ᵁ W)
  haveI : IsClosedImmersion i' := hi'c
  have hbase : i' ≫ p' = (π₀ ∣_ W) ≫ W.ι ≫ q₀ ≫ Spec.map (CommRingCat.ofHom e.toRingHom) := by
    dsimp only [i', p']
    rw [i.resLE_comp_ι_assoc, hp, ← morphismRestrict_ι_assoc]
  by_cases hWU : W = U
  · haveI : IsIso (π₀ ∣_ W) := hWU.symm ▸ inferInstanceAs (IsIso (π₀ ∣_ U))
    let a := inv (π₀ ∣_ W)
    have ha : IsHomeomorph a := (a.homeomorph).isHomeomorph
    have hj : IsHomeomorph (a ≫ i') := hi'h.comp ha
    refine ⟨E, 𝟙 _, a ≫ i', p', ⊤, hj, ?_, inferInstance, ?_, inferInstance, ?_,
      Category.id_comp _, ?_⟩
    · change IsFinite (inv (π₀ ∣_ W) ≫ i')
      infer_instance
    · exact hWU.symm ▸ W.ι_preimage_self.symm
    · change i' ≫ 𝟙 _ = (π₀ ∣_ W) ≫ inv (π₀ ∣_ W) ≫ i'
      simp
    · change (inv (π₀ ∣_ W) ≫ i') ≫ p' = _
      rw [Category.assoc, hbase, IsIso.inv_hom_id_assoc]
  · obtain ⟨x, hx, hxc, hcut⟩ := hW.resolve_left hWU
    have hWa := hWaff.resolve_left hWU
    let R := Γ(T₀, W)
    let b : (↑W : Scheme) ≅ Spec R := hWa.isoSpec
    let q₁ := b.inv ≫ W.ι ≫ q₀
    let a : CommRingCat.of k ⟶ R := (Scheme.Spec.preimage q₁).unop
    have ha : Spec.map a = q₁ := Scheme.Spec.map_preimage q₁
    have hft : a.hom.FiniteType :=
      (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mp
        (ha.symm ▸ inferInstanceAs (LocallyOfFiniteType (b.inv ≫ W.ι ≫ q₀)))
    let V₀ := b.inv ⁻¹ᵁ (W.ι ⁻¹ᵁ U)
    have hV₀ : b.hom ⁻¹ᵁ V₀ = W.ι ⁻¹ᵁ U := by
      rw [← Scheme.Hom.comp_preimage, b.hom_inv_id, Scheme.Hom.id_preimage]
    let x₀ : (↑W : Scheme) := ⟨x, hx⟩
    let m := b.hom x₀
    have hm : IsClosed ({m} : Set (Spec R)) := by
      have h : IsClosed ({x₀} : Set (↑W : Scheme)) := by
        convert hxc.preimage W.ι.continuous using 1
        ext y
        simp only [Set.mem_singleton_iff, Set.mem_preimage]
        exact ⟨fun h => h ▸ rfl, fun h => W.ι.injective h⟩
      have hc' := b.schemeIsoToHomeo.isClosedMap _ h
      rw [Set.image_singleton] at hc'
      exact hc'
    have hV₀c : (V₀ : Set (Spec R))ᶜ = {m} := by
      ext y
      change (b.inv y).1 ∉ U ↔ y = b.hom x₀
      rw [hcut (b.inv y).1 (b.inv y).2]
      constructor
      · intro h
        have he : b.inv y = x₀ := W.ι.injective h
        exact (b.schemeIsoToHomeo.apply_symm_apply y).symm.trans (congrArg b.hom he)
      · rintro rfl
        exact congrArg W.ι (b.schemeIsoToHomeo.symm_apply_apply x₀)
    let g₀ := π₀ ∣_ W
    haveI : IsIso (g₀ ∣_ (W.ι ⁻¹ᵁ U)) := by
      apply (MorphismProperty.arrow_mk_iso_iff (.isomorphisms _)
        (morphismRestrictRestrict π₀ W (W.ι ⁻¹ᵁ U))).mpr
      have he : W.ι ''ᵁ (W.ι ⁻¹ᵁ U) = W ⊓ U := by
        rw [W.ι.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι]
      rw [he, inf_comm]
      have he' : U.ι ''ᵁ (U.ι ⁻¹ᵁ W) = U ⊓ W := by
        rw [U.ι.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι]
      rw [← he']
      exact (MorphismProperty.arrow_mk_iso_iff (.isomorphisms _)
        (morphismRestrictRestrict π₀ U (U.ι ⁻¹ᵁ W))).mp inferInstance
    haveI : IsIso ((g₀ ≫ b.hom) ∣_ V₀) := by
      rw [morphismRestrict_comp]
      have hg₀ : IsIso (g₀ ∣_ (b.hom ⁻¹ᵁ V₀)) := by
        rw [hV₀]
        assumption
      haveI : IsIso b.hom := b.isIso_hom
      exact IsIso.comp_isIso' hg₀
        (IsZariskiLocalAtTarget.restrict (P := .isomorphisms _) (f := b.hom) inferInstance V₀)
    haveI : CompactSpace (↑E : Scheme) := isCompact_iff_compactSpace.mp
      ((π₀.isCompact_preimage hWa.isCompact).image i.continuous)
    haveI : QuasiSeparatedSpace (↑E : Scheme) := quasiSeparatedSpace_of_quasiSeparated E.ι
    have hspec : Spec.map (CommRingCat.ofHom (a.hom.comp e.toRingHom)) =
        q₁ ≫ Spec.map (CommRingCat.ofHom e.toRingHom) := by
      change Spec.map (CommRingCat.ofHom e.toRingHom ≫ a) = _
      rw [Spec.map_comp, ha]
    have hbase' : i' ≫ p' = (g₀ ≫ b.hom) ≫
        Spec.map (CommRingCat.ofHom (a.hom.comp e.toRingHom)) := by
      rw [hspec]
      simpa [g₀, q₁] using hbase
    obtain ⟨D, g, j, q, V, hjf, hjh, hqft, hjV, hgi, hcompat, hgq, hjq⟩ :=
      affine_contraction_chart e a.hom i' hi'h p' (g₀ ≫ b.hom) V₀ m hm hV₀c hft hbase'
    have hjhome : IsHomeomorph (b.hom ≫ j) := hjh.comp b.schemeIsoToHomeo.isHomeomorph
    haveI : IsFinite j := hjf
    refine ⟨Spec D, g, b.hom ≫ j, q, V, hjhome, inferInstance, hqft, ?_, hgi, ?_, hgq, ?_⟩
    · rw [Scheme.Hom.comp_preimage, hjV, hV₀]
    · simpa [g₀] using hcompat
    · rw [Category.assoc, hjq, hspec]
      simp [q₁]

private theorem choose_contraction_cover {T : Scheme.{u}} (U : T.Opens)
    (hfin : (U : Set T)ᶜ.Finite)
    (hc : ∀ x ∈ (U : Set T)ᶜ, IsClosed ({x} : Set T)) :
    ∃ (ι : Type u) (W : ι → T.Opens), (⨆ a, W a) = ⊤ ∧
      (∀ a b, a ≠ b → W a ⊓ W b ≤ U) ∧
      ∀ a, W a = U ∨ IsAffineOpen (W a) ∧
        ∃ (x : T), x ∈ W a ∧ IsClosed ({x} : Set T) ∧ ∀ y ∈ W a, y ∉ U ↔ y = x := by
  classical
  let P := (U : Set T)ᶜ
  have hnbh (x : P) : ∃ W : T.Opens, IsAffineOpen W ∧ x.1 ∈ W ∧
      ∀ y ∈ W, y ∉ U ↔ y = x.1 := by
    let F := P \ {x.1}
    have hF : IsClosed F := by
      rw [← F.biUnion_of_singleton]
      exact (hfin.subset (Set.diff_subset : F ⊆ P)).isClosed_biUnion fun y hy =>
        hc y hy.1
    let O : T.Opens := ⟨Fᶜ, hF.isOpen_compl⟩
    have hx : x.1 ∈ O := by
      change x.1 ∉ P \ {x.1}
      simp
    obtain ⟨W, hWa, hxW, hWO⟩ := Opens.isBasis_iff_nbhd.mp T.isBasis_affineOpens hx
    refine ⟨W, hWa, hxW, fun y hy => ⟨?_, ?_⟩⟩
    · intro hyu
      by_contra hne
      exact hWO hy ⟨hyu, hne⟩
    · rintro rfl
      exact x.2
  choose V hVa hxV hcut using hnbh
  let W : Option P → T.Opens := fun a => a.elim U V
  refine ⟨Option P, W, top_unique ?_, ?_, ?_⟩
  · intro x _
    apply Opens.mem_iSup.mpr
    by_cases hx : x ∈ U
    · exact ⟨none, hx⟩
    · exact ⟨some ⟨x, hx⟩, hxV ⟨x, hx⟩⟩
  · rintro (_ | a) (_ | b) hab
    · exact (hab rfl).elim
    · exact inf_le_left
    · exact inf_le_right
    · intro x hx
      by_contra hxu
      have ha := (hcut a x hx.1).mp hxu
      have hb := (hcut b x hx.2).mp hxu
      exact hab (congrArg some (Subtype.ext (ha.symm.trans hb)))
  · rintro (_ | a)
    · exact Or.inl rfl
    · exact Or.inr ⟨hVa a, a.1, hxV a, hc a.1 a.2, hcut a⟩

private theorem glue_over_artinian_base
    {k A : Type u} [Field k] [CommRing A] [Algebra k A] (e : A →ₐ[k] k)
    {S₀ S T₀ : Scheme.{u}} [QuasiSeparatedSpace S]
    (i : S₀ ⟶ S) [IsClosedImmersion i] (hi : IsHomeomorph i)
    (p : S ⟶ Spec (CommRingCat.of A)) [LocallyOfFiniteType p]
    (q₀ : T₀ ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType q₀]
    (π₀ : S₀ ⟶ T₀) [QuasiCompact π₀] (hπ₀ : Function.Surjective π₀)
    (U : T₀.Opens) [IsIso (π₀ ∣_ U)]
    (hp : i ≫ p = π₀ ≫ q₀ ≫ Spec.map (CommRingCat.ofHom e.toRingHom))
    (hfin : (U : Set T₀)ᶜ.Finite) (hc : ∀ x ∈ (U : Set T₀)ᶜ, IsClosed ({x} : Set T₀)) :
    ∃ (T : Scheme.{u}) (π : S ⟶ T) (j : T₀ ⟶ T)
      (q : T ⟶ Spec (CommRingCat.of A)) (V : T.Opens),
      IsFinite j ∧ IsHomeomorph j ∧ LocallyOfFiniteType q ∧ j ⁻¹ᵁ V = U ∧
      IsIso (π ∣_ V) ∧ i ≫ π = π₀ ≫ j ∧ π ≫ q = p ∧
      j ≫ q = q₀ ≫ Spec.map (CommRingCat.ofHom e.toRingHom) := by
  classical
  obtain ⟨ι, W, hW, hdisj, hcharts⟩ := choose_contraction_cover U hfin hc
  choose D g j q V hj hfinj hft hV hiso hiw hgq hjq using fun a =>
    contraction_chart_on_open e i hi p q₀ π₀ U hp (W a)
      ((hcharts a).imp id And.right) ((hcharts a).imp id And.left)
  exact ContractionGluing.glue_contraction_charts i hi π₀ hπ₀ U p q₀ _ W hW hdisj
    (fun a => transportOpen i hi (π₀ ⁻¹ᵁ W a)) (fun a => preimage_transportOpen i hi _)
    D g j q V hj hfinj hft hV hiso hiw hgq hjq

theorem OMA.solution : type_of% @OMA.S_mo_153263.main := by
  intro k A _ _ _ _ _ e X X' p p' f hpb hflat hsmooth hprojective hdim C' hclosed hcurve hc
  obtain ⟨T, q, π, U, hq, hTdim, hft, hqc, hsep, hproper, hsurj, hfinite, hC, hiso⟩ := hc
  have hf := fiber_homeomorph hpb
  let eₛ := Spec.map (CommRingCat.ofHom e.toRingHom)
  haveI : IsClosedImmersion eₛ := augmentation_closed e
  haveI : IsClosedImmersion f :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @IsClosedImmersion)
      hpb.flip (augmentation_closed e)
  haveI : Surjective f := ⟨hf.surjective⟩
  haveI : LocallyOfFiniteType q := hft
  haveI : QuasiCompact q := hqc
  haveI : IsSeparated q := hsep
  haveI : IsProper π := hproper
  haveI : LocallyOfFiniteType p := hq ▸ inferInstanceAs (LocallyOfFiniteType (π ≫ q))
  haveI : IsSeparated p := hq ▸ inferInstanceAs (IsSeparated (π ≫ q))
  haveI : QuasiCompact p := hq ▸ inferInstanceAs (QuasiCompact (π ≫ q))
  haveI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace p
  haveI : CompactSpace X' := (hf.homeomorph _).compactSpace
  haveI : IsSeparated (f ≫ p') := hpb.w.symm ▸ inferInstanceAs (IsSeparated (p ≫ eₛ))
  haveI : IsSeparated p' := separated_of_surjective_universallyClosed f p'
  haveI : QuasiSeparatedSpace X' := quasiSeparatedSpace_of_quasiSeparated p'
  haveI : LocallyOfFiniteType p' := locallyOfFiniteType_of_affine_fiber
    (CommRingCat.ofHom e.toRingHom) (augmentation_surjective e) (augmentation_ker_nilpotent e) hpb
  haveI : JacobsonSpace T := LocallyOfFiniteType.jacobsonSpace q
  have hclosedPoints := finite_closed_points U.2.isClosed_compl hfinite
  haveI : IsIso (π ∣_ U) := hiso
  have hbase : f ≫ p' = π ≫ q ≫ eₛ := by
    exact hpb.w.trans (by rw [← hq, Category.assoc])
  obtain ⟨T', π', j, q', V, hjfin, hj, hqft, hV, hVi, hw, hp', hjq⟩ :=
    glue_over_artinian_base e f hf p' q π hsurj U hbase hfinite hclosedPoints
  haveI : IsFinite j := hjfin
  haveI : LocallyOfFiniteType q' := hqft
  exact contractible_of_compatible_contraction eₛ f p' C' q π U hTdim hfinite hC hsurj
    q' π' j hj V hV hVi hp' hjq hw
