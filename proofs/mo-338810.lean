import OMAStatements.S_mo_338810

/- The crux is that for every characteristic-zero field k, every smooth commutative
k-algebra A, every ideal I of A, every cochain complex J of left D(A)-modules
that vanishes in degrees below some integer lo and has injective terms in every
integer degree, if for every j : ℤ, a ∈ I and x ∈ H^j(J) there exists n : ℕ
with a^n x = 0, then for every j : ℤ the inclusion
H^j(Γ_I J) → H^j(J) is an isomorphism. Here Γ_I J in degree j consists
of the x ∈ J^j such that for every a ∈ I there exists n : ℕ with a^n x = 0. -/

open CategoryTheory CategoryTheory.Limits
open OMA.S_mo_338810
open scoped TensorProduct

universe u
namespace OMA

variable {k A : Type u} [Field k] [CommRing A] [Algebra k A]

private theorem order_mono_step (n : ℕ) (d : Module.End k A)
    (h : HasOrderAtMost k A n d) : HasOrderAtMost k A (n + 1) d := by
  induction n generalizing d with
  | zero =>
      intro a
      rw [show d * Algebra.lmul k A a - Algebra.lmul k A a * d = 0 from
        sub_eq_zero.mpr (h a)]
      intro b
      change (0 : Module.End k A) * Algebra.lmul k A b = Algebra.lmul k A b * 0
      rw [zero_mul, mul_zero]
  | succ n ih =>
      exact fun a => ih _ (h a)

private theorem order_mono {m n : ℕ} (h : m ≤ n) {d : Module.End k A}
    (hd : HasOrderAtMost k A m d) : HasOrderAtMost k A n d := by
  induction h with
  | refl => exact hd
  | step _ ih => exact order_mono_step _ _ ih

private theorem order_add (n : ℕ) {d e : Module.End k A}
    (hd : HasOrderAtMost k A n d) (he : HasOrderAtMost k A n e) :
    HasOrderAtMost k A n (d + e) := by
  induction n generalizing d e with
  | zero =>
      intro a
      change (d + e) * Algebra.lmul k A a = Algebra.lmul k A a * (d + e)
      rw [add_mul, mul_add, hd a, he a]
  | succ n ih =>
      intro a
      change HasOrderAtMost k A n ((d + e) * Algebra.lmul k A a - Algebra.lmul k A a * (d + e))
      rw [show (d + e) * Algebra.lmul k A a - Algebra.lmul k A a * (d + e) =
        (d * Algebra.lmul k A a - Algebra.lmul k A a * d) +
          (e * Algebra.lmul k A a - Algebra.lmul k A a * e) by noncomm_ring]
      exact ih (hd a) (he a)

private theorem commutator_neg {R : Type*} [Ring R] (d f : R) :
    (-d) * f - f * (-d) = -(d * f - f * d) := by
  simp only [neg_mul, mul_neg]
  abel

private theorem commutator_mul {R : Type*} [Ring R] (d e f : R) :
    (d * e) * f - f * (d * e) = d * (e * f - f * e) + (d * f - f * d) * e := by
  simp only [mul_sub, sub_mul, mul_assoc]
  abel

private theorem order_neg (n : ℕ) {d : Module.End k A}
    (hd : HasOrderAtMost k A n d) : HasOrderAtMost k A n (-d) := by
  induction n generalizing d with
  | zero =>
      intro a
      apply sub_eq_zero.mp
      rw [commutator_neg, sub_eq_zero.mpr (hd a), neg_zero]
  | succ n ih =>
      intro a
      rw [commutator_neg]
      exact ih (hd a)

private theorem order_mul {m n : ℕ} {d e : Module.End k A}
    (hd : HasOrderAtMost k A m d) (he : HasOrderAtMost k A n e) :
    HasOrderAtMost k A (m + n) (d * e) := by
  match m, n with
  | 0, 0 =>
    intro a
    apply sub_eq_zero.mp
    rw [commutator_mul, sub_eq_zero.mpr (hd a), sub_eq_zero.mpr (he a),
      zero_mul, mul_zero, add_zero]
  | 0, n + 1 =>
    rw [Nat.zero_add]
    intro a
    rw [commutator_mul, sub_eq_zero.mpr (hd a), zero_mul, add_zero]
    simpa only [Nat.zero_add] using order_mul hd (he a)
  | m + 1, 0 =>
    rw [Nat.add_zero]
    intro a
    rw [commutator_mul, sub_eq_zero.mpr (he a), mul_zero, zero_add]
    simpa only [Nat.add_zero] using order_mul (hd a) he
  | m + 1, n + 1 =>
    intro a
    rw [commutator_mul]
    exact order_add _ (order_mul hd (he a))
      (by
        have hn : m + (n + 1) = (m + 1) + n := by omega
        change HasOrderAtMost k A ((m + 1) + n) _
        rw [← hn]
        exact order_mul (hd a) he)
termination_by m + n
decreasing_by all_goals omega

private theorem exists_order (d : DifferentialOperators k A) :
    ∃ n, HasOrderAtMost k A n d.val := by
  refine Subring.closure_induction (fun _ hx => hx)
    ⟨0, fun a => by change 0 * _ = _ * 0; rw [zero_mul, mul_zero]⟩
    ⟨0, fun a => by change 1 * _ = _ * 1; rw [one_mul, mul_one]⟩
    ?_ ?_ ?_ d.property
  · rintro x y _ _ ⟨m, hm⟩ ⟨n, hn⟩
    exact ⟨max m n, order_add _ (order_mono (le_max_left ..) hm) (order_mono (le_max_right ..) hn)⟩
  · rintro x _ ⟨n, hn⟩
    exact ⟨n, order_neg _ hn⟩
  · rintro x y _ _ ⟨m, hm⟩ ⟨n, hn⟩
    exact ⟨m + n, order_mul hm hn⟩

private theorem pow_smul_operator_eq_zero {M : DModule k A} (a : A)
    {n p : ℕ} (d : DifferentialOperators k A) (x : M)
    (hd : HasOrderAtMost k A n d.val)
    (hx : (multiplicationOperator k A a ^ p) • x = 0) :
    (multiplicationOperator k A a ^ (n + p)) • (d • x) = 0 := by
  let f := multiplicationOperator k A a
  change (f ^ p) • x = 0 at hx
  change (f ^ (n + p)) • (d • x) = 0
  induction n generalizing p d x with
  | zero =>
    have hcomm : Commute f d := by
      apply Subtype.ext
      exact (hd a).symm
    rw [Nat.zero_add, ← mul_smul, (hcomm.pow_left _).eq, mul_smul, hx, smul_zero]
  | succ n ih =>
    induction p generalizing x with
    | zero =>
      rw [pow_zero, one_smul] at hx
      simp [hx]
    | succ p ih' =>
      let c := d * f - f * d
      have hc : HasOrderAtMost k A n c.val := hd a
      have hd' : f • (d • x) = d • (f • x) - c • x := by
        simp only [c, sub_smul, ← mul_smul]
        abel
      have hx' : (f ^ p) • (f • x) = 0 := by rwa [← mul_smul, ← pow_succ]
      have h₁ : (f ^ (n + 1 + p)) • (d • (f • x)) = 0 := ih' _ hx'
      have h₂ : (f ^ (n + (p + 1))) • (c • x) = 0 := ih c x hc hx
      rw [Nat.add_succ, pow_succ, mul_smul, hd', smul_sub, h₁,
        show n + 1 + p = n + (p + 1) by omega, h₂, sub_zero]

private def torsion (I : Ideal A) (M : DModule k A) :
    Submodule (DifferentialOperators k A) M where
  carrier := { x | ∀ a ∈ I, ∃ n : ℕ, (multiplicationOperator k A a ^ n) • x = 0 }
  zero_mem' := fun _ _ => ⟨0, smul_zero _⟩
  add_mem' := by
    intro x y hx hy a ha
    obtain ⟨p, hp⟩ := hx a ha
    obtain ⟨q, hq⟩ := hy a ha
    have hp' : (multiplicationOperator k A a ^ (p + q)) • x = 0 := by
      rw [Nat.add_comm p q, pow_add, mul_smul, hp, smul_zero]
    have hq' : (multiplicationOperator k A a ^ (p + q)) • y = 0 := by
      rw [pow_add, mul_smul, hq, smul_zero]
    exact ⟨p + q, by rw [smul_add, hp', hq', add_zero]⟩
  smul_mem' := by
    intro d x hx a ha
    obtain ⟨n, hn⟩ := exists_order d
    obtain ⟨p, hp⟩ := hx a ha
    exact ⟨n + p, pow_smul_operator_eq_zero a d x hn hp⟩

end OMA

open scoped Pointwise

namespace OMA

section Primary

variable {R M : Type u} [CommRing R] [IsNoetherianRing R] [AddCommGroup M] [Module R M]
variable (I : Ideal R)

private theorem mem_primary_iff (x : M) :
    x ∈ I.primaryComponent M ↔ ∀ a ∈ I, ∃ n : ℕ, (a ^ n) • x = 0 := by
  rw [Ideal.primaryComponent_mem]
  constructor
  · rintro ⟨n, hn⟩ a ha
    exact ⟨n, (Submodule.mem_torsionBySet_iff _ _).mp hn ⟨a ^ n, Ideal.pow_mem_pow ha n⟩⟩
  · intro hx
    have h : I ≤ (Ideal.torsionOf R M x).radical := fun a ha => hx a ha
    obtain ⟨n, hn⟩ := Ideal.exists_pow_le_of_le_radical_of_fg h (IsNoetherian.noetherian _)
    exact ⟨n, (Submodule.mem_torsionBySet_iff _ _).mpr (fun a => hn a.property)⟩

private theorem injective_primary [Module.Injective R M] :
    Module.Injective R (I.primaryComponent M) := by
  classical
  apply Module.Baer.injective
  intro J g
  let f : J →ₗ[R] M := (I.primaryComponent M).subtype.comp g
  let N : ℕ →o Submodule R J :=
    ⟨fun n => (Submodule.torsionBySet R M (↑(I ^ n) : Set R)).comap f,
      fun i j hij => Submodule.comap_mono (Submodule.torsionBySet_le_torsionBySet_pow i j hij I)⟩
  have hN : iSup N = ⊤ := by
    apply eq_top_iff.mpr
    intro x _
    obtain ⟨n, hn⟩ := (Ideal.primaryComponent_mem M I (f x)).mp (g x).property
    exact (le_iSup N n) (show x ∈ N n from hn)
  obtain ⟨n, hn⟩ := Submodule.FG.stabilizes_of_iSup_eq (IsNoetherian.noetherian (⊤ : Submodule R J)) N hN
  have hkill (a : R) (ha : a ∈ I ^ n) (x : J) : a • f x = 0 := by
    have hx : x ∈ N n := hn ▸ Submodule.mem_top
    exact (Submodule.mem_torsionBySet_iff _ _).mp hx ⟨a, ha⟩
  obtain ⟨c, hc⟩ := I.exists_pow_inf_eq_pow_smul J
  let K : Ideal R := I ^ (c + n)
  have hK : K ⊓ J = I ^ n • (I ^ c ⊓ J) := by
    have h := hc (c + n) (Nat.le_add_right c n)
    simpa only [Ideal.smul_eq_mul, Ideal.mul_top, Nat.add_sub_cancel_left] using h
  have hf (x : J) (hx : (x : R) ∈ K) : f x = 0 := by
    have hle : K ⊓ J ≤ (LinearMap.ker f).map J.subtype := by
      rw [hK]
      apply Submodule.smul_le.mpr
      intro a ha y hy
      refine ⟨a • (⟨y, hy.2⟩ : J), ?_, rfl⟩
      exact (LinearMap.mem_ker).mpr (by rw [map_smul, hkill a ha])
    obtain ⟨z, hz, he⟩ := hle (show (x : R) ∈ K ⊓ J from ⟨hx, x.property⟩)
    exact (Subtype.ext he : z = x) ▸ LinearMap.mem_ker.mp hz
  let q : J →ₗ[R] R ⧸ K := K.mkQ.comp J.subtype
  have hfq : LinearMap.ker q ≤ LinearMap.ker f := by
    intro x hx
    apply LinearMap.mem_ker.mpr
    apply hf
    exact (Submodule.Quotient.mk_eq_zero K).mp (LinearMap.mem_ker.mp hx)
  have hmono : Function.Injective ((LinearMap.ker q).liftQ q le_rfl) :=
    LinearMap.ker_eq_bot.mp (Submodule.ker_liftQ_eq_bot _ _ _ le_rfl)
  obtain ⟨l, hl⟩ := Module.Injective.out ((LinearMap.ker q).liftQ q le_rfl) hmono
    ((LinearMap.ker q).liftQ f hfq)
  let F : R →ₗ[R] M := l.comp K.mkQ
  have hF (x : R) : F x ∈ I.primaryComponent M := by
    rw [Ideal.primaryComponent_mem]
    refine ⟨c + n, (Submodule.mem_torsionBySet_iff _ _).mpr ?_⟩
    intro a
    rw [← map_smul]
    have hax : (a : R) • x ∈ K := K.mul_mem_right _ a.property
    have he : K.mkQ ((a : R) • x) = 0 := Submodule.Quotient.mk_eq_zero K |>.mpr hax
    change l (K.mkQ ((a : R) • x)) = 0
    rw [he, map_zero]
  refine ⟨F.codRestrict _ hF, fun x hx => Subtype.ext ?_⟩
  exact hl ((LinearMap.ker q).mkQ ⟨x, hx⟩)

end Primary
end OMA


namespace OMA

variable {k A : Type u} [Field k] [CommRing A] [Algebra k A]
variable (I : Ideal A)

private def gammaModule (M : DModule k A) : DModule k A :=
  ModuleCat.of _ (torsion I M)

private def gammaMap {M N : DModule k A} (f : M ⟶ N) :
    gammaModule I M ⟶ gammaModule I N :=
  ModuleCat.ofHom ((f.hom.comp (torsion I M).subtype).codRestrict _ (by
    intro x a ha
    obtain ⟨n, hn⟩ := x.property a ha
    exact ⟨n, by change _ • f x.val = 0; rw [← map_smul, hn, map_zero]⟩))

private def gammaModuleι (M : DModule k A) : gammaModule I M ⟶ M :=
  ModuleCat.ofHom (torsion I M).subtype

private instance (M : DModule k A) : Mono (gammaModuleι I M) :=
  (ModuleCat.mono_iff_injective _).mpr Subtype.val_injective

private theorem gammaModule_supported (M : DModule k A) :
    Supported k I (gammaModule I M) := by
  intro a ha x
  obtain ⟨n, hn⟩ := x.property a ha
  exact ⟨n, Subtype.ext hn⟩

private theorem supported_of_mono {M N : DModule k A} (f : M ⟶ N) [Mono f]
    (hN : Supported k I N) : Supported k I M := by
  intro a ha x
  obtain ⟨n, hn⟩ := hN a ha (f x)
  refine ⟨n, (ModuleCat.mono_iff_injective f).mp inferInstance ?_⟩
  rw [map_smul, hn, map_zero]

private def gammaFunctor : DModule k A ⥤ DModule k A where
  obj := gammaModule I
  map := gammaMap I
  map_id := by intro; ext x; rfl
  map_comp := by intros; ext x; rfl

private instance : (gammaFunctor (k := k) I).Additive where
  map_add := by intros; ext x; rfl

private def gamma (J : AmbientComplex k A) : AmbientComplex k A :=
  ((gammaFunctor I).mapHomologicalComplex _).obj J

private def gammaι (J : AmbientComplex k A) : gamma I J ⟶ J where
  f j := gammaModuleι I (J.X j)
  comm' := by intros; ext x; rfl

private instance (J : AmbientComplex k A) (j : ℤ) : Mono ((gammaι I J).f j) :=
  inferInstanceAs (Mono (gammaModuleι I (J.X j)))

private instance (J : AmbientComplex k A) : Mono (gammaι I J) :=
  HomologicalComplex.mono_of_mono_f _ fun _ => inferInstance

private theorem gamma_isStrictlyGE (J : AmbientComplex k A) (lo : ℤ)
    [J.IsStrictlyGE lo] : (gamma I J).IsStrictlyGE lo := by
  apply (CochainComplex.isStrictlyGE_iff _ _).mpr
  intro j hj
  exact (J.isZero_of_isStrictlyGE lo j hj).of_mono ((gammaι I J).f j)

private def factorGamma {K J : AmbientComplex k A} (f : K ⟶ J)
    (hK : ∀ j, Supported k I (K.X j)) : K ⟶ gamma I J where
  f j := ModuleCat.ofHom ((f.f j).hom.codRestrict (torsion I (J.X j)) (by
    intro x a ha
    obtain ⟨n, hn⟩ := hK j a ha x
    exact ⟨n, by change _ • f.f j x = 0; rw [← map_smul, hn, map_zero]⟩))
  comm' := by
    intro i j hij
    apply (cancel_mono (gammaModuleι I (J.X j))).mp
    exact f.comm i j

private theorem factorGamma_comp {K J : AmbientComplex k A} (f : K ⟶ J)
    (hK : ∀ j, Supported k I (K.X j)) :
    factorGamma I f hK ≫ gammaι I J = f := by
  ext j x
  rfl


private noncomputable abbrev restriction : DModule k A ⥤ ModuleCat.{u} A :=
  ModuleCat.restrictScalars (multiplicationOperator k A)

private def AnnSupport {R : Type u} [CommRing R] (I : Ideal R) (M : ModuleCat.{u} R) :
    Prop :=
  ∀ a ∈ I, ∀ x : M, ∃ n : ℕ, (a ^ n) • x = 0

private def NoAnnSupport {R : Type u} [CommRing R] (I : Ideal R) (M : ModuleCat.{u} R) :
    Prop :=
  ∀ x : M, (∀ a ∈ I, ∃ n : ℕ, (a ^ n) • x = 0) → x = 0

private theorem supported_restriction (M : DModule k A) :
    AnnSupport I (restriction.obj M) ↔ Supported k I M := by
  constructor
  · intro h a ha x
    obtain ⟨n, hn⟩ := h a ha x
    change multiplicationOperator k A (a ^ n) • x = 0 at hn
    exact ⟨n, by simpa only [map_pow] using hn⟩
  · intro h a ha x
    obtain ⟨n, hn⟩ := h a ha x
    refine ⟨n, ?_⟩
    change multiplicationOperator k A (a ^ n) • (show M from x) = 0
    rwa [map_pow]

private theorem ann_of_mono {R : Type u} [CommRing R] {I : Ideal R}
    {M N : ModuleCat.{u} R} (f : M ⟶ N) [Mono f] (h : AnnSupport I N) :
    AnnSupport I M := by
  intro a ha x
  obtain ⟨n, hn⟩ := h a ha (f x)
  exact ⟨n, (ModuleCat.mono_iff_injective f).mp inferInstance
    (by rw [map_smul, hn, map_zero])⟩

private theorem noAnn_of_mono {R : Type u} [CommRing R] {I : Ideal R}
    {M N : ModuleCat.{u} R} (f : M ⟶ N) [Mono f] (h : NoAnnSupport I N) :
    NoAnnSupport I M := by
  intro x hx
  apply (ModuleCat.mono_iff_injective f).mp inferInstance
  rw [map_zero]
  apply h
  intro a ha
  obtain ⟨n, hn⟩ := hx a ha
  exact ⟨n, by rw [← map_smul, hn, map_zero]⟩

private theorem ann_homology {R : Type u} [CommRing R] {I : Ideal R}
    (K : CochainComplex (ModuleCat.{u} R) ℤ) (i : ℤ) (h : AnnSupport I (K.X i)) :
    AnnSupport I (K.homology i) := by
  have hc := ann_of_mono (K.iCycles i) h
  intro a ha x
  obtain ⟨y, rfl⟩ := (ModuleCat.epi_iff_surjective (K.homologyπ i)).mp inferInstance x
  obtain ⟨n, hn⟩ := hc a ha y
  exact ⟨n, by rw [← map_smul, hn, map_zero]⟩

private theorem ann_of_exact {R : Type u} [CommRing R] {I : Ideal R}
    (S : ShortComplex (ModuleCat.{u} R)) (hS : S.Exact)
    (h₁ : AnnSupport I S.X₁) (h₃ : AnnSupport I S.X₃) : AnnSupport I S.X₂ := by
  intro a ha x
  obtain ⟨n, hn⟩ := h₃ a ha (S.g x)
  have hz : S.g ((a ^ n) • x) = 0 := by rw [map_smul, hn]
  obtain ⟨y, hy⟩ := ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact S).mp hS
    ((a ^ n) • x)).mp hz
  obtain ⟨m, hm⟩ := h₁ a ha y
  refine ⟨m + n, ?_⟩
  rw [pow_add, mul_smul, ← hy, ← map_smul, hm, map_zero]

-- At each step the inclusion of opcycles splits once the homology vanishes.
-- Its cokernel is therefore again injective and has no supported elements.
private theorem acyclic_of_injective_noAnn {R : Type u} [CommRing R] {I : Ideal R}
    (K : CochainComplex (ModuleCat.{u} R) ℤ) (lo : ℤ) [K.IsStrictlyGE lo]
    (hI : ∀ j, Injective (K.X j)) (hT : ∀ j, NoAnnSupport I (K.X j))
    (hH : ∀ j, AnnSupport I (K.homology j)) : K.Acyclic := by
  have hstep (j : ℤ) (ht : NoAnnSupport I (K.opcycles j)) : K.ExactAt j := by
    have h := noAnn_of_mono (K.homologyι j) ht
    rw [HomologicalComplex.exactAt_iff_isZero_homology, ModuleCat.isZero_iff_subsingleton]
    exact ⟨fun x y => (h x (fun a ha => hH j a ha x)).trans
      (h y (fun a ha => hH j a ha y)).symm⟩
  have hcycles (j : ℤ) (hj : lo ≤ j) :
      Injective (K.opcycles j) ∧ NoAnnSupport I (K.opcycles j) := by
    induction j, hj using Int.leInduction with
    | base =>
      let e := K.pOpcyclesIso (lo - 1) lo (by simp)
        ((K.isZero_of_isStrictlyGE lo (lo - 1) (by omega)).eq_of_src _ _)
      exact ⟨Retract.injective ⟨e.inv, e.hom, e.inv_hom_id⟩, noAnn_of_mono e.inv (hT lo)⟩
    | succ j hj ih =>
      have hi := ih.1
      let d := K.fromOpcycles j (j + 1)
      have hd : Mono d := by
        let T := K.sc' (j - 1) j (j + 1)
        have hT' : T.Exact := (K.exactAt_iff' (j - 1) j (j + 1) (by simp) (by simp)).mp
          (hstep j ih.2)
        have : Mono T.fromOpcycles := hT'.mono_fromOpcycles
        let e := K.opcyclesIsoSc' (j - 1) j (j + 1) (by simp) (by simp)
        have he : e.inv ≫ d = T.fromOpcycles :=
          K.opcyclesIsoSc'_inv_fromOpcycles (j - 1) j (j + 1) (by simp) (by simp)
        have hd' : d = e.hom ≫ T.fromOpcycles :=
          (e.hom_inv_id_assoc d).symm.trans (congrArg (e.hom ≫ ·) he)
        exact hd'.symm ▸ (inferInstance : Mono (e.hom ≫ T.fromOpcycles))
      let r := Injective.factorThru (𝟙 (K.opcycles j)) d
      have hr : d ≫ r = 𝟙 _ := Injective.comp_factorThru _ _
      let p := K.pOpcycles (j + 1)
      have hdp : d ≫ p = 0 := by
        apply (cancel_epi (K.pOpcycles j)).mp
        simp [d, p, ← Category.assoc]
      have hz : K.d j (j + 1) ≫ (𝟙 _ - r ≫ d) = 0 := by
        rw [← K.p_fromOpcycles j (j + 1)]
        change (K.pOpcycles j ≫ d) ≫ (𝟙 _ - r ≫ d) = 0
        rw [Category.assoc, Preadditive.comp_sub, ← Category.assoc d r d, hr]
        simp
      let s := K.descOpcycles (𝟙 _ - r ≫ d) j (by simp) hz
      have hs : s ≫ p = 𝟙 _ := by
        apply (cancel_epi p).mp
        simp [p, s, ← Category.assoc, Preadditive.sub_comp, Category.assoc r, hdp]
      have : Mono s := mono_of_mono_fac hs
      exact ⟨Retract.injective ⟨s, p, hs⟩, noAnn_of_mono s (hT (j + 1))⟩
  intro j
  by_cases hj : lo ≤ j
  · exact hstep j (hcycles j hj).2
  · exact (K.sc j).exact_of_isZero_X₂ (K.isZero_of_isStrictlyGE lo j (by omega))

end OMA

namespace OMA
section Induction
noncomputable section

variable {R S : Type u} [CommRing R] [Ring S] (f : R →+* S)

private def RightScalars (_ : R →+* S) := Sᵐᵒᵖ

private instance : AddCommGroup (RightScalars f) := inferInstanceAs (AddCommGroup Sᵐᵒᵖ)

private instance : Module R (RightScalars f) :=
  Module.compHom Sᵐᵒᵖ (f.toOpposite fun a b => by
    show f a * f b = f b * f a
    rw [← map_mul, ← map_mul, mul_comm a b])

private def rightLeftMul (s : S) : RightScalars f →ₗ[R] RightScalars f where
  toFun x := MulOpposite.op (s * (show Sᵐᵒᵖ from x).unop)
  map_add' x y := by
    change MulOpposite.op (s * ((show Sᵐᵒᵖ from x) + (show Sᵐᵒᵖ from y)).unop) = _
    rw [MulOpposite.unop_add, mul_add, MulOpposite.op_add] <;> rfl
  map_smul' a x := by
    change MulOpposite.op (s * ((show Sᵐᵒᵖ from x).unop * f a)) =
      MulOpposite.op ((s * (show Sᵐᵒᵖ from x).unop) * f a)
    rw [mul_assoc]

variable (X : Type u) [AddCommGroup X] [Module R X]

private def BaseChange := RightScalars f ⊗[R] X

private instance : AddCommGroup (BaseChange f X) :=
  inferInstanceAs (AddCommGroup (RightScalars f ⊗[R] X))

private def baseChangeAction : S →+* Module.End R (RightScalars f ⊗[R] X) where
  toFun s := (rightLeftMul f s).rTensor X
  map_one' := by
    apply TensorProduct.ext'
    intro x y
    change (show RightScalars f from MulOpposite.op (1 * (show Sᵐᵒᵖ from x).unop)) ⊗ₜ[R] y =
      x ⊗ₜ[R] y
    rw [one_mul] <;> rfl
  map_mul' a b := by
    apply TensorProduct.ext'
    intro x y
    change (show RightScalars f from MulOpposite.op ((a * b) * (show Sᵐᵒᵖ from x).unop)) ⊗ₜ[R] y =
      (show RightScalars f from MulOpposite.op (a * (b * (show Sᵐᵒᵖ from x).unop))) ⊗ₜ[R] y
    rw [mul_assoc] <;> rfl
  map_zero' := by
    apply TensorProduct.ext'
    intro x y
    change (show RightScalars f from MulOpposite.op (0 * (show Sᵐᵒᵖ from x).unop)) ⊗ₜ[R] y = 0
    rw [zero_mul]
    exact TensorProduct.zero_tmul _ _
  map_add' a b := by
    apply TensorProduct.ext'
    intro x y
    let w := (show Sᵐᵒᵖ from x).unop
    let x₁ : RightScalars f := MulOpposite.op (a * w)
    let x₂ : RightScalars f := MulOpposite.op (b * w)
    have h : (show RightScalars f from MulOpposite.op ((a + b) * w)) = x₁ + x₂ := by
      rw [add_mul] <;> rfl
    change (show RightScalars f from MulOpposite.op ((a + b) * w)) ⊗ₜ[R] y =
      x₁ ⊗ₜ[R] y + x₂ ⊗ₜ[R] y
    rw [h, TensorProduct.add_tmul]

private instance : Module S (BaseChange f X) :=
  Module.compHom (RightScalars f ⊗[R] X) (baseChangeAction f X)

private theorem baseChange_smul_tmul (s : S) (t : RightScalars f) (x : X) :
    s • (show BaseChange f X from t ⊗ₜ[R] x) =
      ((rightLeftMul f s) t) ⊗ₜ[R] x :=
  LinearMap.rTensor_tmul _ _ _ _

variable {X}

private def baseChangeMap {Y : Type u} [AddCommGroup Y] [Module R Y] (g : X →ₗ[R] Y) :
    BaseChange f X →ₗ[S] BaseChange f Y where
  toFun := g.lTensor (RightScalars f)
  map_add' := map_add _
  map_smul' s z := by
    induction z using TensorProduct.induction_on with
    | zero =>
      change g.lTensor (RightScalars f) (s • (0 : BaseChange f X)) = s • (0 : BaseChange f Y)
      rw [smul_zero, smul_zero]
      exact (g.lTensor (RightScalars f)).map_zero
    | tmul a x =>
      change g.lTensor (RightScalars f) (s • (show BaseChange f X from a ⊗ₜ[R] x)) =
        s • (show BaseChange f Y from g.lTensor (RightScalars f) (a ⊗ₜ[R] x))
      rw [baseChange_smul_tmul, LinearMap.lTensor_tmul, LinearMap.lTensor_tmul,
        baseChange_smul_tmul]
    | add a b ha hb =>
      let a' : BaseChange f X := a
      let b' : BaseChange f X := b
      let l : BaseChange f X →+ BaseChange f Y := (g.lTensor (RightScalars f)).toAddMonoidHom
      change l (s • (a' + b')) = s • l (a' + b')
      rw [smul_add, map_add, map_add, smul_add]
      exact congrArg₂ (· + ·) ha hb

variable (M : ModuleCat.{u} S)

private def baseChangeLift (g : X →ₗ[R] (ModuleCat.restrictScalars.{u} f).obj M) :
    BaseChange f X →ₗ[S] M := by
  let B : RightScalars f →+ X →+ M :=
    { toFun := fun s => (smulAddHom S M (show Sᵐᵒᵖ from s).unop).comp g.toAddMonoidHom
      map_zero' := by ext x; exact zero_smul S (g x)
      map_add' := fun a b => by
        apply AddMonoidHom.ext
        intro x
        change ((show Sᵐᵒᵖ from a).unop + (show Sᵐᵒᵖ from b).unop) • (g x : M) =
          (show Sᵐᵒᵖ from a).unop • (g x : M) + (show Sᵐᵒᵖ from b).unop • (g x : M)
        exact add_smul _ _ _ }
  let B' := TensorProduct.liftAddHom B (fun r s x => by
    change ((show Sᵐᵒᵖ from s).unop * f r) • (show M from g x) = _
    rw [mul_smul]
    congr 1
    exact (map_smul g r x).symm)
  refine { toFun := B', map_add' := map_add B', map_smul' := fun s z => ?_ }
  induction z using TensorProduct.induction_on with
  | zero =>
    change B' (s • (0 : BaseChange f X)) = s • (0 : M)
    rw [smul_zero, smul_zero]
    exact B'.map_zero
  | tmul a x =>
    change B' (s • (show BaseChange f X from a ⊗ₜ[R] x)) = s • B' (a ⊗ₜ[R] x)
    rw [baseChange_smul_tmul]
    simp only [B', TensorProduct.liftAddHom_tmul]
    exact mul_smul s (show Sᵐᵒᵖ from a).unop (g x : M)
  | add a b ha hb =>
    let a' : BaseChange f X := a
    let b' : BaseChange f X := b
    let l : BaseChange f X →+ M := B'
    change l (s • (a' + b')) = s • l (a' + b')
    rw [smul_add, map_add, map_add, smul_add]
    exact congrArg₂ (· + ·) ha hb

private theorem baseChangeLift_tmul (g : X →ₗ[R] (ModuleCat.restrictScalars.{u} f).obj M)
    (s : RightScalars f) (x : X) :
    baseChangeLift f M g (s ⊗ₜ[R] x) = (show Sᵐᵒᵖ from s).unop • (g x : M) := by
  simp [baseChangeLift, TensorProduct.liftAddHom_tmul]
  rfl

private theorem injective_restrict_of_flat [Module.Flat R (RightScalars f)] [Injective M] :
    Injective ((ModuleCat.restrictScalars.{u} f).obj M) := by
  let N := (ModuleCat.restrictScalars.{u} f).obj M
  apply (Module.injective_iff_injective_object R N).mp
  apply Module.Baer.injective
  intro J g
  let i := baseChangeMap f J.subtype
  have hi : Function.Injective i :=
    (Module.Flat.iff_lTensor_injective' (R := R) (M := RightScalars f)).mp inferInstance J
  have hM : Module.Injective S M := (Module.injective_iff_injective_object S M).mpr inferInstance
  obtain ⟨L, hL⟩ := Module.Injective.out i hi (baseChangeLift f M g)
  let e : RightScalars f := (1 : Sᵐᵒᵖ)
  let z : N := L (e ⊗ₜ[R] (1 : R))
  refine ⟨(LinearMap.id : R →ₗ[R] R).smulRight z, fun x hx => ?_⟩
  have h : i (e ⊗ₜ[R] (⟨x, hx⟩ : J)) = e ⊗ₜ[R] x :=
    LinearMap.lTensor_tmul _ _ _ _
  have hz := hL (e ⊗ₜ[R] (⟨x, hx⟩ : J))
  rw [h, baseChangeLift_tmul] at hz
  change L (e ⊗ₜ[R] x) = (1 : S) • g ⟨x, hx⟩ at hz
  rw [one_smul] at hz
  change f x • (show M from z) = (g ⟨x, hx⟩ : M)
  rw [← hz]
  let t : BaseChange f R := e ⊗ₜ[R] (1 : R)
  have hr : (rightLeftMul f (f x)) e = x • e := by
    change MulOpposite.op (f x * 1) = MulOpposite.op (1 * f x)
    rw [mul_one, one_mul]
  have ht : f x • t = (show BaseChange f R from e ⊗ₜ[R] x) := by
    refine (baseChange_smul_tmul f R (f x) e 1).trans ?_
    rw [hr, TensorProduct.smul_tmul, smul_eq_mul, mul_one]
  exact (L.map_smul (f x) t).symm.trans (congrArg L ht)

end
end Induction
end OMA

namespace OMA
variable {k A : Type u} [Field k] [CommRing A] [Algebra k A]
variable (I : Ideal A)

end OMA

namespace OMA
open Algebra
noncomputable section

section PolynomialQuotient

variable {A : Type u} [CommRing A] {σ : Type u} [Finite σ]

private noncomputable def truncatedPolynomialEquiv (n : ℕ) :
    (MvPolynomial σ A ⧸ MvPolynomial.idealOfVars σ A ^ n) ≃ₗ[A]
    ({s : σ →₀ ℕ // s.degree < n} → A) := by
  classical
  let ι := {s : σ →₀ ℕ // s.degree < n}
  letI : Fintype ι := (Finsupp.finite_of_degree_lt (σ := σ) n).fintype
  let P := (MvPolynomial.idealOfVars σ A ^ n).restrictScalars A
  let l : MvPolynomial σ A →ₗ[A] (ι → A) :=
    LinearMap.pi fun s => MvPolynomial.lcoeff A s.val
  have hP (p : MvPolynomial σ A) : p ∈ P ↔ l p = 0 := by
    change p ∈ MvPolynomial.idealOfVars σ A ^ n ↔ _
    rw [MvPolynomial.mem_pow_idealOfVars_iff']
    exact ⟨fun h => funext fun s => h s.val s.property, fun h s hs => congrFun h ⟨s, hs⟩⟩
  let L : (MvPolynomial σ A ⧸ MvPolynomial.idealOfVars σ A ^ n) →ₗ[A] (ι → A) :=
    P.liftQ l (fun p hp => LinearMap.mem_ker.mpr ((hP p).mp hp))
  apply LinearEquiv.ofBijective L
  constructor
  · apply (injective_iff_map_eq_zero L).mpr
    intro q hq
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective q
    exact (Ideal.Quotient.eq_zero_iff_mem).mpr ((hP p).mpr hq)
  · intro x
    refine ⟨Ideal.Quotient.mk _ (∑ s : ι, MvPolynomial.monomial s.val (x s)), ?_⟩
    change l (∑ s : ι, MvPolynomial.monomial s.val (x s)) = x
    funext s
    change MvPolynomial.coeff s.val (∑ t : ι, MvPolynomial.monomial t.val (x t)) = x s
    rw [MvPolynomial.coeff_sum, Finset.sum_eq_single s]
    · simp
    · intro t _ ht
      have hne : t.val ≠ s.val := fun h => ht (Subtype.ext h)
      simp [MvPolynomial.coeff_monomial, hne, Ne.symm hne]
    · simp

end PolynomialQuotient

variable {k A : Type u} [Field k] [CommRing A] [Algebra k A]

private abbrev Diagonal (k A : Type u) [Field k] [CommRing A] [Algebra k A] :=
  KaehlerDifferential.ideal k A

private abbrev PrincipalParts (k A : Type u) [Field k] [CommRing A] [Algebra k A] (n : ℕ) :=
  (A ⊗[k] A) ⧸ Diagonal k A ^ (n + 1)

private theorem vars_eq_ker_constantCoeff (σ : Type u) :
    MvPolynomial.idealOfVars σ A = RingHom.ker MvPolynomial.constantCoeff := by
  ext p
  rw [← pow_one (MvPolynomial.idealOfVars σ A), MvPolynomial.mem_pow_idealOfVars_iff']
  change (∀ s : σ →₀ ℕ, s.degree < 1 → p.coeff s = 0) ↔ p.coeff 0 = 0
  refine ⟨fun h => h 0 (by simp), ?_⟩
  intro h s hs
  have h₀ : s = 0 := (Finsupp.degree_eq_zero_iff s).mp (by omega)
  simpa [h₀] using h

-- Shift the polynomial generators by their values along the diagonal.
-- Formal smoothness then splits the quotient map on truncated algebras.
private theorem principalParts_projective_finite [Algebra.Smooth k A] (n : ℕ) :
    Module.Projective A (PrincipalParts k A n) ∧ Module.Finite A (PrincipalParts k A n) := by
  classical
  obtain ⟨σ, hσ, p, hp⟩ :=
    (Algebra.FiniteType.iff_quotient_mvPolynomial' (R := k) (S := A)).mp inferInstance
  letI := hσ
  let C := A ⊗[k] A
  let J : Ideal C := Diagonal k A
  let B := MvPolynomial σ A
  let V : Ideal B := MvPolynomial.idealOfVars σ A
  let r : A →ₐ[k] C := Algebra.TensorProduct.includeRight
  let aug : C →ₐ[A] A := Algebra.TensorProduct.lmul'' k
  let v (i : σ) := p (MvPolynomial.X i)
  let q : B →ₐ[A] C := MvPolynomial.aeval fun i => r (v i) - algebraMap A C (v i)
  have haq : aug.comp q = MvPolynomial.aeval (fun _ : σ => (0 : A)) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [AlgHom.comp_apply, q, MvPolynomial.aeval_X, map_sub, AlgHom.commutes]
    change aug (1 ⊗ₜ[k] v i) - _ = _
    change 1 * v i - algebraMap A A (v i) = 0
    simp
  have hq : Function.Surjective q := by
    have hv (i : σ) : r (v i) ∈ q.range := by
      have hx : q (MvPolynomial.X i) ∈ q.range := ⟨_, rfl⟩
      rw [show q (MvPolynomial.X i) = r (v i) - algebraMap A C (v i) from
        MvPolynomial.aeval_X _ _] at hx
      have h := q.range.add_mem hx (q.range.algebraMap_mem (v i))
      rwa [sub_add_cancel] at h
    have hr (a : A) : r a ∈ q.range := by
      obtain ⟨x, rfl⟩ := hp a
      let rp := r.comp p
      change rp x ∈ q.range
      induction x using MvPolynomial.induction_on with
      | C c =>
        rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes,
          IsScalarTower.algebraMap_apply k A C]
        exact q.range.algebraMap_mem _
      | add x y hx hy =>
        rw [map_add]
        exact q.range.add_mem hx hy
      | mul_X x i hx =>
        rw [map_mul]
        exact q.range.mul_mem hx (hv i)
    intro z
    change z ∈ q.range
    induction z using TensorProduct.induction_on with
    | zero => exact q.range.zero_mem
    | tmul x y =>
      have h := q.range.mul_mem (q.range.algebraMap_mem x) (hr y)
      change (x ⊗ₜ[k] (1 : A)) * ((1 : A) ⊗ₜ[k] y) ∈ q.range at h
      simpa only [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul] using h
    | add x y hx hy => exact q.range.add_mem hx hy
  have hV : J.comap q = V := by
    ext x
    change aug (q x) = 0 ↔ x ∈ V
    have h := AlgHom.congr_fun haq x
    change aug (q x) = _ at h
    change aug (q x) = 0 ↔ x ∈ MvPolynomial.idealOfVars σ A
    rw [h, MvPolynomial.aeval_zero', algebraMap_self_apply, vars_eq_ker_constantCoeff]
    rfl
  have hVJ : Ideal.map q V = J := hV ▸ Ideal.map_comap_of_surjective q hq J
  let N := n + 1
  have hpow : V ^ N ≤ (J ^ N).comap q := Ideal.map_le_iff_le_comap.mp (by
    rw [Ideal.map_pow, hVJ])
  let F : B ⧸ V ^ N →ₐ[A] C ⧸ J ^ N := Ideal.quotientMapₐ (J ^ N) q hpow
  have hF : Function.Surjective F := by
    intro x
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨z, rfl⟩ := hq y
    exact ⟨Ideal.Quotient.mk _ z, rfl⟩
  let U : Ideal (B ⧸ V ^ N) := V.map (Ideal.Quotient.mk (V ^ N))
  have hU : U ^ N = ⊥ := by
    change Ideal.map (Ideal.Quotient.mk (V ^ N)) V ^ N = ⊥
    rw [← Ideal.map_pow, Ideal.map_quotient_self]
  have hN : N ≠ 0 := Nat.succ_ne_zero _
  have hker : RingHom.ker F.toRingHom ≤ U := by
    intro x hx
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
    change Ideal.Quotient.mk (J ^ N) (q b) = 0 at hx
    have hb : q b ∈ J := (Ideal.pow_le_self hN) (Ideal.Quotient.eq_zero_iff_mem.mp hx)
    exact Ideal.mem_map_of_mem _ (show b ∈ V by rw [← hV]; exact hb)
  have hnil : IsNilpotent (RingHom.ker (F.restrictScalars k).toRingHom) := by
    refine ⟨N, le_antisymm ?_ bot_le⟩
    change RingHom.ker F.toRingHom ^ N ≤ ⊥
    rw [← hU]
    exact Ideal.pow_right_mono hker N
  let aC : C ⧸ J ^ N →ₐ[A] A := Ideal.Quotient.liftₐ _ aug fun _ hx => Ideal.pow_le_self hN hx
  let aB : B ⧸ V ^ N →ₐ[A] A := aC.comp F
  let r' : A →ₐ[k] C ⧸ J ^ N := (Ideal.Quotient.mkₐ k _).comp r
  let g : A →ₐ[k] B ⧸ V ^ N :=
    FormallySmooth.liftOfSurjective r' (F.restrictScalars k) hF hnil
  have hg (a : A) : F (g a) = r' a :=
    FormallySmooth.liftOfSurjective_apply r' (F.restrictScalars k) hF hnil a
  let s := AlgHom.liftEquiv k A A (B ⧸ V ^ N) g
  have hs : F.comp s = Ideal.Quotient.mkₐ A (J ^ N) := by
    apply Algebra.TensorProduct.ext_ring (R := k)
    ext a
    change F (s ((1 : A) ⊗ₜ[k] a)) = r' a
    simp only [s, AlgHom.liftEquiv_tmul, one_smul, hg]
  have ha : RingHom.ker aB.toRingHom ≤ U := by
    intro x hx
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
    change aug (q b) = 0 at hx
    exact Ideal.mem_map_of_mem _ (show b ∈ V by rw [← hV]; exact hx)
  have hsJ : Ideal.map s J ≤ U := by
    rw [Ideal.map_le_iff_le_comap]
    intro x hx
    apply ha
    change aC (F (s x)) = 0
    rw [show F (s x) = Ideal.Quotient.mk (J ^ N) x from AlgHom.congr_fun hs x]
    exact hx
  have hsPow : Ideal.map s (J ^ N) ≤ ⊥ := by
    rw [Ideal.map_pow, ← hU]
    exact Ideal.pow_right_mono hsJ N
  let s' : C ⧸ J ^ N →ₐ[A] B ⧸ V ^ N := Ideal.Quotient.liftₐ _ s fun x hx =>
    hsPow (Ideal.mem_map_of_mem s hx)
  have hs' : F.comp s' = AlgHom.id A (C ⧸ J ^ N) := by
    apply Ideal.Quotient.algHom_ext A
    exact hs
  let e := truncatedPolynomialEquiv (A := A) (σ := σ) N
  have : Finite {x : σ →₀ ℕ // x.degree < N} := Finsupp.finite_of_degree_lt N
  letI := Fintype.ofFinite {x : σ →₀ ℕ // x.degree < N}
  have hP : Module.Projective A (B ⧸ V ^ N) := Module.Projective.of_equiv e.symm
  have hT : Module.Finite A (B ⧸ V ^ N) := Module.Finite.of_surjective e.symm.toLinearMap e.symm.surjective
  exact ⟨Module.Projective.of_split s'.toLinearMap F.toLinearMap (congrArg AlgHom.toLinearMap hs'),
    Module.Finite.of_surjective F.toLinearMap hF⟩

end
end OMA

namespace OMA
open Algebra
section Pairing
noncomputable section
variable {k A : Type u} [Field k] [CommRing A] [Algebra k A]
private abbrev pairing (d : Module.End k A) : A ⊗[k] A →ₗ[A] A := d.liftBaseChange A

private abbrev delta (a : A) : A ⊗[k] A :=
  (1 : A) ⊗ₜ[k] a - a ⊗ₜ[k] (1 : A)

private abbrev comm (d : Module.End k A) (a : A) :=
  d * Algebra.lmul k A a - Algebra.lmul k A a * d

private theorem pairing_delta (d : Module.End k A) (a : A) (z : A ⊗[k] A) :
    pairing d (delta a * z) = pairing (comm d a) z := by
  induction z using TensorProduct.induction_on with
  | zero => rw [mul_zero, map_zero, map_zero]
  | add x y hx hy => rw [mul_add, map_add, map_add, hx, hy]
  | tmul x y =>
    simp only [sub_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, map_sub,
      LinearMap.liftBaseChange_tmul, smul_eq_mul, LinearMap.sub_apply, Module.End.mul_apply]
    change x * d (a * y) - (a * x) * d y = x * d (a * y) - x * (a * d y)
    ring

private def annihilates (n : ℕ) (d : Module.End k A) : Prop :=
  ∀ z ∈ Diagonal k A ^ n, pairing d z = 0

private theorem annihilates_zero (d : Module.End k A) : annihilates 0 d ↔ d = 0 := by
  refine ⟨fun h => LinearMap.ext fun b => ?_, ?_⟩
  · have hb := h ((1 : A) ⊗ₜ[k] b) (by rw [pow_zero, Ideal.one_eq_top]; trivial)
    simpa only [LinearMap.liftBaseChange_tmul, one_smul, LinearMap.zero_apply] using hb
  · rintro rfl z _
    simp [pairing]

private theorem annihilates_succ (n : ℕ) (d : Module.End k A) :
    annihilates (n + 1) d ↔ ∀ a : A, annihilates n (comm d a) := by
  constructor
  · intro h a y hy
    rw [← pairing_delta]
    apply h
    rw [pow_succ']
    exact Ideal.mul_mem_mul (KaehlerDifferential.one_smul_sub_smul_one_mem_ideal k a) hy
  · intro h z hz
    rw [pow_succ'] at hz
    refine Submodule.mul_induction_on (C := fun z => pairing d z = 0) hz ?_ ?_
    · intro x hx y hy
      let F := (pairing d).comp (Algebra.lmul A (A ⊗[k] A) y)
      have hF : (Diagonal k A).restrictScalars A ≤ LinearMap.ker F := by
        rw [← KaehlerDifferential.submodule_span_range_eq_ideal, Submodule.span_le]
        rintro _ ⟨a, rfl⟩
        change pairing d (y * delta a) = 0
        rw [mul_comm, pairing_delta]
        exact h a y hy
      change x ∈ (Diagonal k A).restrictScalars A at hx
      have hp := LinearMap.mem_ker.mp (hF hx)
      change pairing d (y * x) = 0 at hp
      rwa [mul_comm y x] at hp
    · intro x y hx hy
      rw [map_add, hx, hy, add_zero]

private theorem order_iff_annihilates (n : ℕ) (d : Module.End k A) :
    HasOrderAtMost k A n d ↔ annihilates (n + 1) d := by
  induction n generalizing d with
  | zero =>
    rw [annihilates_succ]
    simp only [HasOrderAtMost, annihilates_zero, comm, sub_eq_zero]
  | succ n ih =>
    rw [annihilates_succ]
    exact forall_congr' fun a => ih (comm d a)

end
end Pairing
noncomputable section

section Split
variable {R E M N : Type u} [CommRing R] [AddCommGroup E] [Module R E]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

private def kernelProjection (p : M →ₗ[R] N) (s : N →ₗ[R] M) (hs : p.comp s = LinearMap.id) :
    M →ₗ[R] LinearMap.ker p :=
  (LinearMap.id - s.comp p).codRestrict _ (fun x => by
    have h := LinearMap.congr_fun hs (p x)
    change p (s (p x)) = p x at h
    simp [LinearMap.mem_ker, h])

private theorem kernelProjection_subtype (p : M →ₗ[R] N) (s : N →ₗ[R] M)
    (hs : p.comp s = LinearMap.id) (x : LinearMap.ker p) :
    kernelProjection p s hs x.val = x := by
  apply Subtype.ext
  have hx := LinearMap.mem_ker.mp x.property
  simp [kernelProjection, hx]

private theorem projective_of_split_exact [Module.Projective R E] [Module.Projective R N]
    (i : E →ₗ[R] M) (p : M →ₗ[R] N) (hi : Function.Injective i)
    (hp : Function.Surjective p) (h : LinearMap.range i = LinearMap.ker p) :
    Module.Projective R M := by
  obtain ⟨s, hs⟩ := Module.projective_lifting_property p LinearMap.id hp
  let i' := i.codRestrict (LinearMap.ker p) (fun x => by
    rw [← h]
    exact LinearMap.mem_range_self i x)
  let e : E ≃ₗ[R] LinearMap.ker p := LinearEquiv.ofBijective i' (by
    refine ⟨fun x y hxy => hi (congrArg Subtype.val hxy), ?_⟩
    intro x
    have hx : x.val ∈ LinearMap.range i := by rw [h]; exact x.property
    obtain ⟨y, hy⟩ := LinearMap.mem_range.mp hx
    exact ⟨y, Subtype.ext hy⟩)
  let j : M →ₗ[R] E × N := (e.symm.toLinearMap.comp (kernelProjection p s hs)).prod p
  refine Module.Projective.of_split j (i.coprod s) (LinearMap.ext fun x => ?_)
  change i (e.symm (kernelProjection p s hs x)) + s (p x) = x
  have h' : i (e.symm (kernelProjection p s hs x)) = (kernelProjection p s hs x).val :=
    congrArg Subtype.val (e.apply_symm_apply _)
  rw [h']
  exact sub_add_cancel _ _

end Split

variable {A B C : Type u} [CommRing A] [CommRing B] [CommRing C]
  [Algebra A B] [Algebra A C]

private def TwistedDual (r : A →+* B) := B →ₗ[A] A

private instance (r : A →+* B) : AddCommGroup (TwistedDual r) :=
  inferInstanceAs (AddCommGroup (B →ₗ[A] A))

private def twistedMul (r : A →+* B) (a : A) (f : TwistedDual r) : TwistedDual r :=
  (show B →ₗ[A] A from f).comp (Algebra.lmul A B (r a))

private instance (r : A →+* B) : Module A (TwistedDual r) where
  smul := twistedMul r
  one_smul f := by
    apply LinearMap.ext
    intro x
    change (show B →ₗ[A] A from f) (r 1 * x) = (show B →ₗ[A] A from f) x
    rw [map_one, one_mul]
  mul_smul a b f := by
    apply LinearMap.ext
    intro x
    change (show B →ₗ[A] A from f) (r (a * b) * x) = (show B →ₗ[A] A from f) (r b * (r a * x))
    have h : r (a * b) * x = r b * (r a * x) := by
      rw [r.map_mul]
      ring
    exact congrArg (fun z : B => (show B →ₗ[A] A from f) z) h
  smul_zero a := LinearMap.ext fun _ => rfl
  smul_add a f g := LinearMap.ext fun _ => rfl
  add_smul a b f := by
    apply LinearMap.ext
    intro x
    change (show B →ₗ[A] A from f) (r (a + b) * x) =
      (show B →ₗ[A] A from f) (r a * x) + (show B →ₗ[A] A from f) (r b * x)
    rw [map_add, add_mul, map_add]
  zero_smul f := by
    apply LinearMap.ext
    intro x
    change (show B →ₗ[A] A from f) (r 0 * x) = 0
    rw [map_zero, zero_mul, map_zero]

private abbrev TwistedDual.eval {r : A →+* B} (f : TwistedDual r) (x : B) :=
  (show B →ₗ[A] A from f) x

private def twistedDualComp (p : B →ₐ[A] C) (r : A →+* B) :
    TwistedDual (p.toRingHom.comp r) →ₗ[A] TwistedDual r where
  toFun f := (show C →ₗ[A] A from f).comp p.toLinearMap
  map_add' _ _ := LinearMap.ext fun _ => rfl
  map_smul' a f := by
    apply LinearMap.ext
    intro x
    change f.eval (p (r a) * p x) = f.eval (p (r a * x))
    rw [map_mul]

private def twistedDualRestrict (p : B →ₐ[A] C) (r : A →+* B)
    (hr : ∀ (a : A) (x : LinearMap.ker p.toLinearMap), r a * x.val = a • x.val) :
    TwistedDual r →ₗ[A] Module.Dual A (LinearMap.ker p.toLinearMap) where
  toFun f := (show B →ₗ[A] A from f).comp (LinearMap.ker p.toLinearMap).subtype
  map_add' _ _ := LinearMap.ext fun _ => rfl
  map_smul' a f := by
    ext x
    change f.eval (r a * x.val) = a • f.eval x.val
    rw [hr]
    exact (show B →ₗ[A] A from f).map_smul a x.val

private theorem projective_twistedDual [Module.Projective A B] [Module.Projective A C]
    [Module.Finite A B] (p : B →ₐ[A] C) (r : A →+* B)
    (hp : Function.Surjective p)
    (hr : ∀ (a : A) (x : LinearMap.ker p.toLinearMap), r a * x.val = a • x.val)
    [Module.Projective A (TwistedDual (p.toRingHom.comp r))] :
    Module.Projective A (TwistedDual r) := by
  let q := p.toLinearMap
  obtain ⟨s, hs⟩ := Module.projective_lifting_property q LinearMap.id hp
  let K := LinearMap.ker q
  have hK : Module.Projective A K := Module.Projective.of_split K.subtype (kernelProjection q s hs)
    (LinearMap.ext (kernelProjection_subtype q s hs))
  have hFK : Module.Finite A K := Module.Finite.of_surjective (kernelProjection q s hs)
    (fun x => ⟨x.val, kernelProjection_subtype q s hs x⟩)
  let g := twistedDualComp p r
  let f := twistedDualRestrict p r hr
  apply projective_of_split_exact g f
  · intro x y hxy
    apply LinearMap.ext
    intro z
    obtain ⟨w, rfl⟩ := hp z
    exact LinearMap.congr_fun hxy w
  · intro φ
    refine ⟨φ.comp (kernelProjection q s hs), ?_⟩
    exact LinearMap.ext fun x => congrArg φ (kernelProjection_subtype q s hs x)
  · ext φ
    constructor
    · rintro ⟨ψ, rfl⟩
      apply LinearMap.mem_ker.mpr
      apply LinearMap.ext
      intro x
      change ψ.eval (q x.val) = 0
      rw [LinearMap.mem_ker.mp x.property]
      exact (show C →ₗ[A] A from ψ).map_zero
    · intro hf
      have hφ (x : K) : φ.eval x.val = 0 := LinearMap.congr_fun (LinearMap.mem_ker.mp hf) x
      refine ⟨(show B →ₗ[A] A from φ).comp s, ?_⟩
      apply LinearMap.ext
      intro x
      change φ.eval (s (q x)) = φ.eval x
      have h₀ := hφ (kernelProjection q s hs x)
      change (show B →ₗ[A] A from φ) (x - s (q x)) = 0 at h₀
      rw [map_sub] at h₀
      exact (sub_eq_zero.mp h₀).symm

end
section Jets
noncomputable section

variable {k A : Type u} [Field k] [CommRing A] [Algebra k A]

private abbrev Jet (k A : Type u) [Field k] [CommRing A] [Algebra k A] (n : ℕ) :=
  (A ⊗[k] A) ⧸ Diagonal k A ^ n

private abbrev jetQuot (n : ℕ) : A ⊗[k] A →ₐ[A] Jet k A n :=
  Ideal.Quotient.mkₐ A _

private abbrev jetRight (n : ℕ) : A →+* Jet k A n :=
  (jetQuot (k := k) (A := A) n).toRingHom.comp
    (Algebra.TensorProduct.includeRight : A →ₐ[k] A ⊗[k] A).toRingHom

private abbrev jetStep (n : ℕ) : Jet k A (n + 1) →ₐ[A] Jet k A n :=
  Ideal.Quotient.factorₐ A (Ideal.pow_le_pow_right (Nat.le_succ n))

private theorem jet_zero_subsingleton : Subsingleton (Jet k A 0) := by
  refine ⟨fun x y => ?_⟩
  have hz (z : Jet k A 0) : z = 0 := by
    obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective z
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    rw [pow_zero, Ideal.one_eq_top]
    trivial
  exact (hz x).trans (hz y).symm

private theorem jet_projective_finite [Algebra.Smooth k A] (n : ℕ) :
    Module.Projective A (Jet k A n) ∧ Module.Finite A (Jet k A n) := by
  cases n with
  | zero =>
    have := jet_zero_subsingleton (k := k) (A := A)
    exact ⟨inferInstance, inferInstance⟩
  | succ n => exact principalParts_projective_finite n

private theorem jetRight_on_kernel (n : ℕ) (a : A)
    (x : LinearMap.ker (jetStep (k := k) (A := A) n).toLinearMap) :
    jetRight (n + 1) a * x.val = a • x.val := by
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective x.val
  have hx : y ∈ Diagonal k A ^ n := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    have h := LinearMap.mem_ker.mp x.property
    change (jetStep n) x.val = 0 at h
    rw [← hy] at h
    exact h
  have hδ : delta (k := k) a * y ∈ Diagonal k A ^ (n + 1) := by
    rw [pow_succ']
    exact Ideal.mul_mem_mul (KaehlerDifferential.one_smul_sub_smul_one_mem_ideal k a) hx
  have hz := Ideal.Quotient.eq_zero_iff_mem.mpr hδ
  have hh : jetQuot (n + 1) (delta (k := k) a * y) = 0 := hz
  rw [map_mul, map_sub, sub_mul, sub_eq_zero] at hh
  rw [← hy]
  rw [Algebra.smul_def]
  have hl : jetQuot (n + 1) (a ⊗ₜ[k] (1 : A)) = algebraMap A (Jet k A (n + 1)) a :=
    (jetQuot (k := k) (A := A) (n + 1)).commutes a
  rw [hl] at hh
  exact hh

-- The two A-actions agree on each successive kernel, so the dual filtration
-- has projective quotients for the action by precomposition.
private theorem jetDual_projective [Algebra.Smooth k A] (n : ℕ) :
    Module.Projective A (TwistedDual (jetRight (k := k) (A := A) n)) := by
  induction n with
  | zero =>
    have : Subsingleton (Jet k A 0) := jet_zero_subsingleton
    have : Subsingleton (TwistedDual (jetRight (k := k) (A := A) 0)) :=
      ⟨fun f g => LinearMap.ext fun x => by
        rw [Subsingleton.elim x 0]
        exact ((show Jet k A 0 →ₗ[A] A from f).map_zero).trans
          ((show Jet k A 0 →ₗ[A] A from g).map_zero).symm⟩
    infer_instance
  | succ n ih =>
    have h := jet_projective_finite (k := k) (A := A) n
    have h' := jet_projective_finite (k := k) (A := A) (n + 1)
    letI := h.1
    letI := h'.1
    letI := h'.2
    let p := jetStep (k := k) (A := A) n
    have hp : Function.Surjective p :=
      Ideal.Quotient.factor_surjective (Ideal.pow_le_pow_right (Nat.le_succ n))
    have : Module.Projective A (TwistedDual (p.toRingHom.comp (jetRight (n + 1)))) := ih
    exact projective_twistedDual p (jetRight (n + 1)) hp (jetRight_on_kernel n)

private abbrev rightOperators (k A : Type u) [Field k] [CommRing A] [Algebra k A] :=
  RightScalars (multiplicationOperator k A)

private def jetLift (n : ℕ) (f : TwistedDual (jetRight (k := k) (A := A) n)) :
    Module.End k A :=
  (LinearMap.liftBaseChangeEquiv A).symm
    ((show Jet k A n →ₗ[A] A from f).comp (jetQuot n).toLinearMap)

private theorem jetLift_annihilates (n : ℕ) (f : TwistedDual (jetRight (k := k) (A := A) n)) :
    annihilates n (jetLift n f) := by
  intro z hz
  let e := LinearMap.liftBaseChangeEquiv A (R := k) (M := A) (N := A)
  let g := (show Jet k A n →ₗ[A] A from f).comp (jetQuot n).toLinearMap
  change e (e.symm g) z = 0
  rw [LinearEquiv.apply_symm_apply]
  change (show Jet k A n →ₗ[A] A from f) (jetQuot n z) = 0
  rw [show jetQuot n z = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr hz, map_zero]

private def jetOperator (n : ℕ) :
    TwistedDual (jetRight (k := k) (A := A) n) →ₗ[A] rightOperators k A where
  toFun f := MulOpposite.op ⟨jetLift n f, Subring.subset_closure ⟨n,
    (order_iff_annihilates n _).mpr fun z hz =>
      jetLift_annihilates n f z (Ideal.pow_le_pow_right (Nat.le_succ n) hz)⟩⟩
  map_add' f g := by
    apply MulOpposite.unop_injective
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    rfl
  map_smul' a f := by
    apply MulOpposite.unop_injective
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    change f.eval (jetRight n a * jetQuot n ((1 : A) ⊗ₜ[k] x)) =
      f.eval (jetQuot n ((1 : A) ⊗ₜ[k] (a * x)))
    apply congrArg (fun z : Jet k A n => f.eval z)
    change jetQuot n ((1 : A) ⊗ₜ[k] a) * jetQuot n ((1 : A) ⊗ₜ[k] x) = _
    rw [← map_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul]

private theorem jetOperator_injective (n : ℕ) :
    Function.Injective (jetOperator (k := k) (A := A) n) := by
  intro f g h
  have h' := congrArg (fun x : rightOperators k A => (show (DifferentialOperators k A)ᵐᵒᵖ from x).unop.val) h
  change jetLift n f = jetLift n g at h'
  have h'' := (LinearMap.liftBaseChangeEquiv A).symm.injective h'
  apply LinearMap.ext
  intro z
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
  exact LinearMap.congr_fun h'' x

private theorem jetOperator_surjects_order (n : ℕ) (d : DifferentialOperators k A)
    (hd : HasOrderAtMost k A n d.val) :
    ∃ f, jetOperator (n + 1) f = (show rightOperators k A from MulOpposite.op d) := by
  let P := (Diagonal k A ^ (n + 1)).restrictScalars A
  let f : TwistedDual (jetRight (n + 1)) :=
    P.liftQ (pairing d.val) ((order_iff_annihilates n _).mp hd)
  refine ⟨f, ?_⟩
  apply MulOpposite.unop_injective
  apply Subtype.ext
  change jetLift (n + 1) f = d.val
  apply (LinearMap.liftBaseChangeEquiv A).injective
  unfold jetLift
  rw [LinearEquiv.apply_symm_apply]
  exact P.liftQ_mkQ _ _

-- A finite relation among operators is already a relation in one jet dual.
private theorem differentialOperators_right_flat [Algebra.Smooth k A] :
    Module.Flat A (rightOperators k A) := by
  classical
  apply Module.Flat.of_forall_isTrivialRelation
  intro l b x h
  choose orders horders using fun i : Fin l =>
    exists_order (show DifferentialOperators k A from
      (show (DifferentialOperators k A)ᵐᵒᵖ from x i).unop)
  let n := Finset.univ.sup orders
  have hbound (i : Fin l) : orders i ≤ n := Finset.le_sup (Finset.mem_univ i)
  have hpre (i : Fin l) : ∃ y, jetOperator (n + 1) y = x i := by
    exact jetOperator_surjects_order n _ (order_mono (hbound i) (horders i))
  choose y hy using hpre
  have := jetDual_projective (k := k) (A := A) (n + 1)
  have hY : ∑ i, b i • y i = 0 := by
    apply jetOperator_injective (k := k) (A := A) (n + 1)
    rw [map_sum, map_zero]
    simp_rw [map_smul, hy]
    exact h
  obtain ⟨m, c, z, hx, hc⟩ := Module.Flat.isTrivialRelation_of_sum_smul_eq_zero hY
  refine ⟨m, c, fun j => jetOperator (n + 1) (z j), fun i => ?_, hc⟩
  rw [← hy i, hx i, map_sum]
  simp only [map_smul]

end
end Jets
end OMA

namespace OMA
variable {k A : Type u} [Field k] [CommRing A] [Algebra k A]
variable (I : Ideal A)

private theorem injective_restriction [CharZero k] [Algebra.Smooth k A]
    (M : DModule k A) [Injective M] : Injective (restriction.obj M) := by
  have := differentialOperators_right_flat (k := k) (A := A)
  exact injective_restrict_of_flat (multiplicationOperator k A) M

-- The quotient complex has supported homology, while its terms split off
-- from the restricted injectives and have no supported elements.
private theorem gamma_quasiIso [CharZero k] [Algebra.Smooth k A] (J : AmbientComplex k A)
    (lo : ℤ) [J.IsStrictlyGE lo] (hJ : ∀ j, Injective (J.X j))
    (hs : ∀ j, Supported k I (J.homology j)) :
    QuasiIso (gammaι I J) := by
  let F := ModuleCat.restrictScalars.{u} (multiplicationOperator k A)
  have hF : F.PreservesHomology := by
    constructor <;> intro X Y f <;> dsimp [F] <;> infer_instance
  let G := F.mapHomologicalComplex (ComplexShape.up ℤ)
  let f := G.map (gammaι I J)
  have hf : Mono f := HomologicalComplex.mono_of_mono_f _ (fun j =>
    inferInstanceAs (Mono (F.map ((gammaι I J).f j))))
  let S := ShortComplex.mk f (cokernel.π f) (cokernel.condition f)
  have hS : S.ShortExact :=
    { exact := S.exact_of_g_is_cokernel (cokernelIsCokernel f)
      mono_f := hf
      epi_g := inferInstanceAs (Epi (cokernel.π f)) }
  have hPoint (j : ℤ) :
      (S.map (HomologicalComplex.eval (ModuleCat.{u} A) (.up ℤ) j)).ShortExact :=
    hS.map _
  have hJs (j : ℤ) : AnnSupport I (S.X₂.homology j) := by
    let e : S.X₂.homology j ≅ F.obj (J.homology j) := (J.sc j).mapHomologyIso F
    exact ann_of_mono e.hom ((supported_restriction I _).mpr (hs j))
  have hΓ (j : ℤ) : AnnSupport I (S.X₁.X j) :=
    (supported_restriction I _).mpr (gammaModule_supported I (J.X j))
  have hH (j : ℤ) : AnnSupport I (S.X₃.homology j) :=
    ann_of_exact _ (hS.homology_exact₃ j (j + 1) (by simp)) (hJs j)
      (ann_homology S.X₁ _ (hΓ _))
  have hBelow : CochainComplex.IsStrictlyGE S.X₃ lo :=
    (CochainComplex.isStrictlyGE_iff S.X₃ lo).mpr (fun j hj => by
    let T := S.map (HomologicalComplex.eval (ModuleCat.{u} A) (.up ℤ) j)
    have hE : Epi T.g := (hPoint j).epi_g
    have hz : IsZero T.X₂ := F.map_isZero (J.isZero_of_isStrictlyGE lo j hj)
    change IsZero T.X₃
    exact @IsZero.of_epi (ModuleCat.{u} A) _ _ T.X₂ T.X₃ T.g hE hz)
  have hTerms (j : ℤ) : Injective (S.X₃.X j) ∧ NoAnnSupport I (S.X₃.X j) := by
    let T := S.map (HomologicalComplex.eval (ModuleCat.{u} A) (.up ℤ) j)
    have hj := hJ j
    have hM : Injective T.X₂ := injective_restriction (J.X j)
    let M := F.obj (J.X j)
    have hN : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
    have hMI : Module.Injective A M := (Module.injective_iff_injective_object A M).mpr hM
    have hP := injective_primary (M := M) I
    let e : T.X₁ ≅ ModuleCat.of A (I.primaryComponent M) :=
      (show F.obj (gammaModule I (J.X j)) ≃ₗ[A] I.primaryComponent M from
        { toFun := fun x => ⟨x.val, (mem_primary_iff (M := M) I x.val).mpr (by
            intro a ha
            obtain ⟨n, hn⟩ := (show (x : torsion I (J.X j)).val ∈ torsion I (J.X j)
              from x.property) a ha
            exact ⟨n, by change multiplicationOperator k A (a ^ n) • x.val = 0; rwa [map_pow]⟩)⟩
          invFun := fun x => ⟨x.val, by
            intro a ha
            obtain ⟨n, hn⟩ := (mem_primary_iff (M := M) I x.val).mp x.property a ha
            exact ⟨n, by change multiplicationOperator k A a ^ n • _ = 0; rw [← map_pow]; exact hn⟩⟩
          left_inv := fun x => Subtype.ext rfl
          right_inv := fun x => Subtype.ext rfl
          map_add' := fun x y => Subtype.ext rfl
          map_smul' := fun a x => Subtype.ext rfl }).toModuleIso
    have hP' := (Module.injective_iff_injective_object A (I.primaryComponent M)).mp hP
    have hT : Injective T.X₁ := Retract.injective ⟨e.hom, e.inv, e.hom_inv_id⟩
    let t : T.Splitting := (show T.ShortExact from hPoint j).splittingOfInjective
    refine ⟨Retract.injective ⟨t.s, T.g, t.s_g⟩, ?_⟩
    change ∀ x : T.X₃, (∀ a ∈ I, ∃ n : ℕ, (a ^ n) • x = 0) → x = 0
    intro x hx
    have hx' : ∀ a ∈ I, ∃ n : ℕ, (a ^ n) • t.s x = 0 := by
      intro a ha
      obtain ⟨n, hn⟩ := hx a ha
      refine ⟨n, ?_⟩
      exact (t.s.hom.map_smul (a ^ n) x).symm.trans
        ((congrArg t.s.hom hn).trans t.s.hom.map_zero)
    let y : T.X₁ := ⟨t.s x, by
      intro a ha
      obtain ⟨n, hn⟩ := hx' a ha
      exact ⟨n, by change multiplicationOperator k A a ^ n • _ = 0; rw [← map_pow]; exact hn⟩⟩
    have he : T.f y = t.s x := rfl
    have hzero := DFunLike.congr_fun (ModuleCat.hom_ext_iff.mp T.zero) y
    have he' := DFunLike.congr_fun (ModuleCat.hom_ext_iff.mp t.s_g) x
    change T.g (t.s x) = x at he'
    change T.g (T.f y) = 0 at hzero
    exact he'.symm.trans (he ▸ hzero)
  have hac := acyclic_of_injective_noAnn S.X₃ lo (fun j => (hTerms j).1)
    (fun j => (hTerms j).2) hH
  apply (HomologicalComplex.quasiIso_map_iff_of_preservesHomology (gammaι I J) F).mp
  apply (quasiIso_iff f).mpr
  intro j
  have hij : (ComplexShape.up ℤ).Rel (j - 1) j := by simp
  have hprev := (hac (j - 1)).isZero_homology
  have hcur := (hac j).isZero_homology
  have := (hS.homology_exact₁ (j - 1) j hij).mono_g (hprev.eq_of_src _ _)
  have := (hS.homology_exact₂ j).epi_f (hcur.eq_of_tgt _ _)
  apply (quasiIsoAt_iff_isIso_homologyMap f j).mpr
  exact isIso_of_mono_of_epi (HomologicalComplex.homologyMap S.f j)

private theorem supported_truncGamma {J : AmbientComplex k A} (lo hi : ℤ)
    [J.IsStrictlyGE lo] :
    SupportedBoundedComplex k I ((gamma I J).truncLE hi) := by
  have := gamma_isStrictlyGE I J lo
  refine ⟨fun j => ?_, lo, hi, fun j hj => ?_⟩
  · let f := ((gamma I J).ιTruncLE hi).f j
    have : Mono f := inferInstanceAs
      (Mono ((HomologicalComplex.ιTruncLE (gamma I J) (ComplexShape.embeddingUpIntLE hi)).f j))
    exact supported_of_mono I f (gammaModule_supported I (J.X j))
  · rcases hj with hj | hj
    · exact ((gamma I J).truncLE hi).isZero_of_isStrictlyGE lo j hj
    · exact ((gamma I J).truncLE hi).isZero_of_isStrictlyLE hi j hj

private theorem supported_homology_of_quasiIso {K J : AmbientComplex k A} (f : K ⟶ J)
    [QuasiIso f] (hs : ∀ j, Supported k I (K.homology j)) :
    ∀ j, Supported k I (J.homology j) :=
  fun j => supported_of_mono I (inv (HomologicalComplex.homologyMap f j)) (hs j)

private theorem bounded_homology_of_quasiIso {K J : AmbientComplex k A} (f : K ⟶ J)
    [QuasiIso f] (j : ℤ) (h : IsZero (K.homology j)) : IsZero (J.homology j) :=
  (Iso.isZero_iff (asIso (HomologicalComplex.homologyMap f j))).1 h

private theorem comparison_essSurj [CharZero k] [Algebra.Smooth k A] :
    (derivedComparison k I).EssSurj where
  mem_essImage Y := by
    let Q : AmbientComplex k A ⥤ DerivedCategory (DModule k A) := DerivedCategory.Q
    let K := Q.objPreimage Y.obj
    let e : Q.obj K ≅ Y.obj := Q.objObjPreimageIso Y.obj
    obtain ⟨hs, lo, hi, hb⟩ := Y.property
    let eh (j : ℤ) : K.homology j ≅ (DerivedCategory.homologyFunctor _ j).obj Y.obj :=
      ((DerivedCategory.homologyFunctorFactors (DModule k A) j).app K).symm ≪≫
        (DerivedCategory.homologyFunctor _ j).mapIso e
    have hKs (j : ℤ) : Supported k I (K.homology j) :=
      supported_of_mono I (eh j).hom (hs j)
    have hKb (j : ℤ) (hj : j < lo ∨ hi < j) : IsZero (K.homology j) :=
      (Iso.isZero_iff (eh j)).2 (hb j hj)
    have : K.IsGE lo := (K.isGE_iff lo).mpr fun j hj =>
      (HomologicalComplex.exactAt_iff_isZero_homology _ _).mpr (hKb j (Or.inl hj))
    have hp : QuasiIso (K.πTruncGE lo) := (K.quasiIso_πTruncGE_iff lo).mpr inferInstance
    obtain ⟨J, f, hf, hJ, hJlo⟩ := CochainComplex.Plus.modelCategoryQuillen.exists_quasiIso_injective
      (K.truncGE lo) lo
    have hu : QuasiIso (K.πTruncGE lo ≫ f) := inferInstance
    let u := K.πTruncGE lo ≫ f
    have hJs := supported_homology_of_quasiIso I u hKs
    have hg := gamma_quasiIso I J lo hJ hJs
    have hle : (gamma I J).IsLE hi := ((gamma I J).isLE_iff hi).mpr fun j hj =>
      (HomologicalComplex.exactAt_iff_isZero_homology _ _).mpr
        ((Iso.isZero_iff (asIso (HomologicalComplex.homologyMap (gammaι I J) j))).2
          (bounded_homology_of_quasiIso u j (hKb j (Or.inr hj))))
    have ht : QuasiIso ((gamma I J).ιTruncLE hi) :=
      ((gamma I J).quasiIso_ιTruncLE_iff hi).mpr hle
    let T : (SupportedBoundedComplex k I).FullSubcategory :=
      ⟨(gamma I J).truncLE hi, supported_truncGamma I lo hi⟩
    refine ⟨(supportedQuasiIso k I).Q.obj T, ⟨ObjectProperty.isoMk _ ?_⟩⟩
    change Q.obj ((gamma I J).truncLE hi) ≅ Y.obj
    exact asIso (Q.map ((gamma I J).ιTruncLE hi)) ≪≫
      asIso (Q.map (gammaι I J)) ≪≫ (asIso (Q.map u)).symm ≪≫ e

end OMA

namespace OMA

variable {k A : Type u} [Field k] [CommRing A] [Algebra k A]
variable (I : Ideal A)

private abbrev BoundedSupported := (SupportedBoundedComplex k I).FullSubcategory

private noncomputable def compareAmbient :
    (supportedQuasiIso k I).Localization ⥤ DerivedCategory (DModule k A) :=
  derivedComparison k I ⋙ (SupportedBoundedDerived k I).ι

private theorem compareAmbient_map {X Y : BoundedSupported (k := k) I} (f : X ⟶ Y) :
    (compareAmbient I).map ((supportedQuasiIso k I).Q.map f) =
      DerivedCategory.Q.map f.hom := by
  have h : (supportedQuasiIso k I).Q ⋙ derivedComparison k I = toSupportedDerived k I :=
    Localization.Construction.fac _ _
  have hf := Functor.congr_hom h f
  change (derivedComparison k I).map ((supportedQuasiIso k I).Q.map f) =
    𝟙 _ ≫ (toSupportedDerived k I).map f ≫ 𝟙 _ at hf
  rw [Category.comp_id, Category.id_comp] at hf
  exact congrArg ((SupportedBoundedDerived k I).ι.map) hf

private theorem supported_bounded_homology (X : BoundedSupported (k := k) I) (j : ℤ) :
    Supported k I (X.obj.homology j) := by
  intro a ha x
  obtain ⟨y, rfl⟩ := (ModuleCat.epi_iff_surjective (X.obj.homologyπ j)).mp inferInstance x
  have h := supported_of_mono I (X.obj.iCycles j) (X.property.1 j)
  obtain ⟨n, hn⟩ := h a ha y
  exact ⟨n, by rw [← map_smul, hn, map_zero]⟩

private theorem exists_supported_resolution [CharZero k] [Algebra.Smooth k A]
    (Y : BoundedSupported (k := k) I) :
    ∃ (J : AmbientComplex k A) (lo hi : ℤ) (u : Y.obj ⟶ J),
      J.IsStrictlyGE lo ∧ Y.obj.IsStrictlyLE hi ∧ J.IsKInjective ∧
      QuasiIso u ∧ QuasiIso (gammaι I J) ∧ (gamma I J).IsLE hi := by
  obtain ⟨lo, hi, hb⟩ := Y.property.2
  have hlo : Y.obj.IsStrictlyGE lo :=
    (Y.obj.isStrictlyGE_iff lo).mpr fun j hj => hb j (.inl hj)
  have hhi : Y.obj.IsStrictlyLE hi :=
    (Y.obj.isStrictlyLE_iff hi).mpr fun j hj => hb j (.inr hj)
  obtain ⟨J, f, hf, hJ, hJlo⟩ := CochainComplex.Plus.modelCategoryQuillen.exists_quasiIso_injective Y.obj lo
  have hG := gamma_quasiIso I J lo hJ
    (supported_homology_of_quasiIso I f (supported_bounded_homology I Y))
  refine ⟨J, lo, hi, f, hJlo, hhi, CochainComplex.isKInjective_of_injective _ lo, hf, hG, ?_⟩
  apply ((gamma I J).isLE_iff hi).mpr
  intro j hj
  apply (HomologicalComplex.exactAt_iff_isZero_homology _ _).mpr
  apply (Iso.isZero_iff (asIso (HomologicalComplex.homologyMap (gammaι I J) j))).mpr
  exact bounded_homology_of_quasiIso f j
    ((Y.obj.exactAt_of_isLE hi j hj).isZero_homology)

private theorem exists_chain_map {J X : AmbientComplex k A} [J.IsKInjective]
    (f : DerivedCategory.Q.obj X ⟶ DerivedCategory.Q.obj J) :
    ∃ g : X ⟶ J, DerivedCategory.Q.map g = f := by
  let H := HomotopyCategory.quotient (DModule k A) (ComplexShape.up ℤ)
  let e := DerivedCategory.quotientCompQhIso (DModule k A)
  obtain ⟨g, hg⟩ := (CochainComplex.IsKInjective.Qh_map_bijective (H.obj X) J).surjective
    (e.hom.app X ≫ f ≫ e.inv.app J)
  refine ⟨H.preimage g, ?_⟩
  apply (cancel_mono (e.inv.app J)).mp
  rw [DerivedCategory.quotientCompQhIso_inv_naturality, Functor.map_preimage, hg]
  change e.inv.app X ≫ e.hom.app X ≫ f ≫ e.inv.app J = _
  simp

private theorem homotopy_of_Q_map_eq {J X : AmbientComplex k A} [J.IsKInjective]
    {f g : X ⟶ J} (h : DerivedCategory.Q.map f = DerivedCategory.Q.map g) :
    Nonempty (Homotopy f g) := by
  let H := HomotopyCategory.quotient (DModule k A) (ComplexShape.up ℤ)
  let e := DerivedCategory.quotientCompQhIso (DModule k A)
  refine ⟨HomotopyCategory.homotopyOfEq f g
    ((CochainComplex.IsKInjective.Qh_map_bijective (H.obj X) J).injective ?_)⟩
  apply (cancel_mono (e.hom.app J)).mp
  rw [DerivedCategory.quotientCompQhIso_hom_naturality,
    DerivedCategory.quotientCompQhIso_hom_naturality, h]

private noncomputable def truncFactor {K J : AmbientComplex k A} (m : ℤ)
    [K.IsStrictlyLE m] (f : K ⟶ J) : K ⟶ J.truncLE m :=
  inv (K.ιTruncLE m) ≫ CochainComplex.truncLEMap f m

private theorem truncFactor_comp {K J : AmbientComplex k A} (m : ℤ)
    [K.IsStrictlyLE m] (f : K ⟶ J) : truncFactor m f ≫ J.ιTruncLE m = f := by
  simp [truncFactor]

private noncomputable def supportedTrunc {J : AmbientComplex k A} (lo m : ℤ)
    [J.IsStrictlyGE lo] : BoundedSupported (k := k) I :=
  ⟨(gamma I J).truncLE m, supported_truncGamma I lo m⟩

private noncomputable def supportedTruncι (J : AmbientComplex k A) (m : ℤ) :
    (gamma I J).truncLE m ⟶ J :=
  (gamma I J).ιTruncLE m ≫ gammaι I J

private instance (J : AmbientComplex k A) (m : ℤ) : Mono (supportedTruncι I J m) := by
  have : Mono ((gamma I J).ιTruncLE m) := HomologicalComplex.mono_of_mono_f _ fun j =>
    inferInstanceAs (Mono ((HomologicalComplex.ιTruncLE (gamma I J)
      (ComplexShape.embeddingUpIntLE m)).f j))
  unfold supportedTruncι
  infer_instance

private noncomputable def supportedFactor {X : BoundedSupported (k := k) I}
    {J : AmbientComplex k A} (lo m : ℤ) [J.IsStrictlyGE lo] [X.obj.IsStrictlyLE m]
    (f : X.obj ⟶ J) : X ⟶ supportedTrunc I (J := J) lo m :=
  ObjectProperty.homMk (truncFactor m (factorGamma I f X.property.1))

private theorem supportedFactor_comp {X : BoundedSupported (k := k) I}
    {J : AmbientComplex k A} (lo m : ℤ) [J.IsStrictlyGE lo] [X.obj.IsStrictlyLE m]
    (f : X.obj ⟶ J) : (supportedFactor I lo m f).hom ≫ supportedTruncι I J m = f := by
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (fun g => g ≫ gammaι I J) (truncFactor_comp m (factorGamma I f X.property.1))).trans
      (factorGamma_comp I f X.property.1))

private theorem supportedTruncι_qi {J : AmbientComplex k A} (m : ℤ)
    [(gamma I J).IsLE m] [QuasiIso (gammaι I J)] :
    QuasiIso (supportedTruncι I J m) := by
  have := ((gamma I J).quasiIso_ιTruncLE_iff m).mpr inferInstance
  exact inferInstanceAs (QuasiIso ((gamma I J).ιTruncLE m ≫ gammaι I J))

private theorem supportedFactor_qi {X : BoundedSupported (k := k) I} {J : AmbientComplex k A}
    (lo m : ℤ) [J.IsStrictlyGE lo] [X.obj.IsStrictlyLE m] [(gamma I J).IsLE m]
    [QuasiIso (gammaι I J)] (f : X.obj ⟶ J) [QuasiIso f] :
    supportedQuasiIso k I (supportedFactor I lo m f) := by
  have := supportedTruncι_qi I (J := J) m
  change QuasiIso (supportedFactor I lo m f).hom
  apply (quasiIso_iff_comp_right _ (supportedTruncι I J m)).mp
  exact (supportedFactor_comp I (X := X) lo m f).symm ▸ (inferInstance : QuasiIso f)

private theorem comparison_full [CharZero k] [Algebra.Smooth k A] :
    (derivedComparison k I).Full := by
  refine ⟨?_⟩
  intro X' Y' f
  let W := supportedQuasiIso k I
  obtain ⟨X, rfl⟩ := (Localization.Construction.objEquiv W).surjective X'
  obtain ⟨Y, rfl⟩ := (Localization.Construction.objEquiv W).surjective Y'
  obtain ⟨J, lo, hi, u, hJ, hY, hK, hu, hΓ, hb⟩ := exists_supported_resolution I Y
  obtain ⟨xlo, xhi, hX⟩ := X.property.2
  let m := max hi xhi
  have hmY : Y.obj.IsStrictlyLE m := Y.obj.isStrictlyLE_of_le hi m (le_max_left ..)
  have hmX : X.obj.IsStrictlyLE m :=
    (X.obj.isStrictlyLE_iff m).mpr fun j hj => hX j (.inr ((le_max_right hi xhi).trans_lt hj))
  have hmΓ : (gamma I J).IsLE m := (gamma I J).isLE_of_le hi m (le_max_left ..)
  let Q : AmbientComplex k A ⥤ DerivedCategory (DModule k A) := DerivedCategory.Q
  change ((derivedComparison k I).obj (W.Q.obj X)) ⟶
    ((derivedComparison k I).obj (W.Q.obj Y)) at f
  let f' : Q.obj X.obj ⟶ Q.obj Y.obj := f.hom
  obtain ⟨g, hg⟩ := exists_chain_map (f' ≫ Q.map u)
  let a := supportedFactor I lo m g
  let b := supportedFactor I lo m u
  have hb' : W b := supportedFactor_qi I lo m u
  let e := Localization.Construction.wIso b hb'
  refine ⟨W.Q.map a ≫ e.inv, ?_⟩
  apply (SupportedBoundedDerived k I).ι.map_injective
  change (compareAmbient I).map (W.Q.map a ≫ e.inv) = f.hom
  rw [(compareAmbient I).map_comp, compareAmbient_map]
  let e' := (compareAmbient I).mapIso e
  have hbe : e'.hom = Q.map b.hom := compareAmbient_map I b
  have hEq : Q.map b.hom ≫ Q.map (supportedTruncι I J m) = Q.map u := by
    exact (Q.map_comp b.hom (supportedTruncι I J m)).symm.trans
      (congrArg Q.map (supportedFactor_comp I (X := Y) lo m u))
  have ha : Q.map a.hom ≫ Q.map (supportedTruncι I J m) = Q.map g := by
    exact (Q.map_comp a.hom (supportedTruncι I J m)).symm.trans
      (congrArg Q.map (supportedFactor_comp I (X := X) lo m g))
  have : IsIso (Q.map u) := inferInstanceAs (IsIso (DerivedCategory.Q.map u))
  let q : Q.obj (supportedTrunc I (J := J) lo m).obj ⟶ Q.obj Y.obj :=
    (compareAmbient I).map e.inv
  have he : q ≫ Q.map b.hom = 𝟙 _ := by
    exact (congrArg ((compareAmbient I).map e.inv ≫ ·) hbe.symm).trans e'.inv_hom_id
  have h : Q.map a.hom ≫ q = f' := by
    apply (cancel_mono (Q.map u)).mp
    calc
      _ = Q.map a.hom ≫ (q ≫ Q.map b.hom) ≫ Q.map (supportedTruncι I J m) := by
        rw [Category.assoc _ _ (Q.map u), ← hEq, Category.assoc]
      _ = Q.map a.hom ≫ Q.map (supportedTruncι I J m) := by rw [he, Category.id_comp]
      _ = _ := ha.trans hg
  exact h

private theorem supported_biprod {M N : DModule k A}
    (hM : Supported k I M) (hN : Supported k I N) : Supported k I (M ⊞ N) := by
  let e := ModuleCat.biprodIsoProd M N
  apply supported_of_mono I e.hom
  rintro a ha ⟨x, y⟩
  obtain ⟨m, hm⟩ := hM a ha x
  obtain ⟨n, hn⟩ := hN a ha y
  refine ⟨m + n, Prod.ext ?_ ?_⟩
  · change multiplicationOperator k A a ^ (m + n) • x = 0
    rw [Nat.add_comm, pow_add, mul_smul, hm, smul_zero]
  · change multiplicationOperator k A a ^ (m + n) • y = 0
    rw [pow_add, mul_smul, hn, smul_zero]

private theorem supported_cylinder (X : BoundedSupported (k := k) I) :
    SupportedBoundedComplex k I X.obj.cylinder := by
  let e₁ (j : ℤ) := HomologicalComplex.homotopyCofiber.XIsoBiprod
    (biprod.lift (𝟙 X.obj) (-𝟙 X.obj)) j (j + 1) (by simp)
  let e₂ (j : ℤ) := (HomologicalComplex.eval (DModule k A) (.up ℤ) j).mapBiprod X.obj X.obj
  refine ⟨fun j => ?_, ?_⟩
  · apply supported_of_mono I (e₁ j).hom
    exact supported_biprod I (X.property.1 (j + 1))
      (by
        let e : (X.obj ⊞ X.obj).X j ≅ X.obj.X j ⊞ X.obj.X j := e₂ j
        have hi : Mono e.hom := inferInstance
        exact @supported_of_mono k A _ _ _ I _ _ e.hom hi
          (supported_biprod I (X.property.1 j) (X.property.1 j)))
  · obtain ⟨l, m, b⟩ := X.property.2
    refine ⟨l - 1, m, fun j hj => ?_⟩
    have h₁ : IsZero (X.obj.X j) := b j (by omega)
    have h₂ : IsZero (X.obj.X (j + 1)) := b (j + 1) (by omega)
    have h₃ := (Iso.isZero_iff (e₂ j)).mpr ((biprod_isZero_iff _ _).mpr ⟨h₁, h₁⟩)
    exact (Iso.isZero_iff (e₁ j)).mpr ((biprod_isZero_iff _ _).mpr ⟨h₂, h₃⟩)

private noncomputable def supportedRoof {X Y : BoundedSupported (k := k) I}
    {J : AmbientComplex k A} (lo m : ℤ) [J.IsStrictlyGE lo] [X.obj.IsStrictlyLE m]
    [Y.obj.IsStrictlyLE m] [(gamma I J).IsLE m] [QuasiIso (gammaι I J)]
    (u : Y.obj ⟶ J) [QuasiIso u] (g : X.obj ⟶ J) :
    (supportedQuasiIso k I).Q.obj X ⟶ (supportedQuasiIso k I).Q.obj Y := by
  let W := supportedQuasiIso k I
  let b := supportedFactor I lo m u
  exact W.Q.map (supportedFactor I lo m g) ≫
    Localization.Construction.wInv b (supportedFactor_qi I lo m u)

private theorem supportedRoof_precomp {X Y Z : BoundedSupported (k := k) I}
    {J : AmbientComplex k A} (lo m : ℤ) [J.IsStrictlyGE lo] [X.obj.IsStrictlyLE m]
    [Y.obj.IsStrictlyLE m] [Z.obj.IsStrictlyLE m] [(gamma I J).IsLE m]
    [QuasiIso (gammaι I J)] (u : Y.obj ⟶ J) [QuasiIso u] (g : Z.obj ⟶ J)
    (f : X ⟶ Z) :
    supportedRoof I lo m u (f.hom ≫ g) =
      (supportedQuasiIso k I).Q.map f ≫ supportedRoof I lo m u g := by
  have h : supportedFactor I lo m (f.hom ≫ g) = f ≫ supportedFactor I lo m g := by
    apply ObjectProperty.hom_ext
    apply (cancel_mono (supportedTruncι I J m)).mp
    change (supportedFactor I lo m (f.hom ≫ g)).hom ≫ _ =
      (f.hom ≫ (supportedFactor I lo m g).hom) ≫ _
    calc
      _ = f.hom ≫ g := supportedFactor_comp I (X := X) lo m (f.hom ≫ g)
      _ = f.hom ≫ ((supportedFactor I lo m g).hom ≫ supportedTruncι I J m) :=
        congrArg (f.hom ≫ ·) (supportedFactor_comp I (X := Z) lo m g).symm
      _ = _ := (Category.assoc _ _ _).symm
  let W := supportedQuasiIso k I
  let e := Localization.Construction.wIso (supportedFactor I lo m u)
    (supportedFactor_qi I lo m u)
  change W.Q.map (supportedFactor I lo m (f.hom ≫ g)) ≫ e.inv =
    W.Q.map f ≫ W.Q.map (supportedFactor I lo m g) ≫ e.inv
  rw [h, W.Q.map_comp, Category.assoc]

private theorem supportedRoof_le {X Y : BoundedSupported (k := k) I}
    {J : AmbientComplex k A} (lo m n : ℤ) (hmn : m ≤ n)
    [J.IsStrictlyGE lo] [X.obj.IsStrictlyLE m] [X.obj.IsStrictlyLE n]
    [Y.obj.IsStrictlyLE m] [Y.obj.IsStrictlyLE n]
    [(gamma I J).IsLE m] [(gamma I J).IsLE n] [QuasiIso (gammaι I J)]
    (u : Y.obj ⟶ J) [QuasiIso u] (g : X.obj ⟶ J) :
    supportedRoof I lo m u g = supportedRoof I lo n u g := by
  let W := supportedQuasiIso k I
  let T := supportedTrunc I (J := J) lo m
  have : T.obj.IsStrictlyLE m := inferInstanceAs
    (CochainComplex.IsStrictlyLE ((gamma I J).truncLE m) m)
  have : T.obj.IsStrictlyLE n := T.obj.isStrictlyLE_of_le m n hmn
  let t : T ⟶ supportedTrunc I (J := J) lo n := supportedFactor I lo n (supportedTruncι I J m)
  have fac {Z : BoundedSupported (k := k) I} [Z.obj.IsStrictlyLE m] [Z.obj.IsStrictlyLE n]
      (h : Z.obj ⟶ J) : supportedFactor I lo m h ≫ t = supportedFactor I lo n h := by
    apply ObjectProperty.hom_ext
    apply (cancel_mono (supportedTruncι I J n)).mp
    change ((supportedFactor I lo m h).hom ≫ t.hom) ≫ _ =
      (supportedFactor I lo n h).hom ≫ _
    calc
      _ = (supportedFactor I lo m h).hom ≫ t.hom ≫ supportedTruncι I J n :=
        Category.assoc _ _ _
      _ = (supportedFactor I lo m h).hom ≫ supportedTruncι I J m :=
        congrArg ((supportedFactor I lo m h).hom ≫ ·)
          (supportedFactor_comp I (X := T) lo n (supportedTruncι I J m))
      _ = h := supportedFactor_comp I (X := Z) lo m h
      _ = _ := (supportedFactor_comp I (X := Z) lo n h).symm
  let em := Localization.Construction.wIso (supportedFactor I lo m u)
    (supportedFactor_qi I lo m u)
  let en := Localization.Construction.wIso (supportedFactor I lo n u)
    (supportedFactor_qi I lo n u)
  change W.Q.map (supportedFactor I lo m g) ≫ em.inv =
    W.Q.map (supportedFactor I lo n g) ≫ en.inv
  apply (cancel_mono en.hom).mp
  have hs : en.hom = em.hom ≫ W.Q.map t := by
    change W.Q.map (supportedFactor I lo n u) = W.Q.map (supportedFactor I lo m u) ≫ W.Q.map t
    rw [← W.Q.map_comp, fac u]
  rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id, hs,
    Iso.inv_hom_id_assoc, ← W.Q.map_comp, fac g]

private theorem supportedRoof_homotopy {X Y : BoundedSupported (k := k) I}
    {J : AmbientComplex k A} (lo m : ℤ) [J.IsStrictlyGE lo] [X.obj.IsStrictlyLE m]
    [Y.obj.IsStrictlyLE m] [(gamma I J).IsLE m] [QuasiIso (gammaι I J)]
    (u : Y.obj ⟶ J) [QuasiIso u] {g g' : X.obj ⟶ J} (h : Homotopy g g') :
    supportedRoof I lo m u g = supportedRoof I lo m u g' := by
  let W := supportedQuasiIso k I
  let Z : BoundedSupported (k := k) I := ⟨X.obj.cylinder, supported_cylinder I X⟩
  obtain ⟨l, b, hb⟩ := Z.property.2
  let n := max m b
  have hmn : m ≤ n := le_max_left .. 
  have : Z.obj.IsStrictlyLE n := (Z.obj.isStrictlyLE_iff n).mpr fun j hj =>
    hb j (.inr ((le_max_right m b).trans_lt hj))
  have := X.obj.isStrictlyLE_of_le m n hmn
  have := Y.obj.isStrictlyLE_of_le m n hmn
  have := (gamma I J).isLE_of_le m n hmn
  let p : Z ⟶ X := ObjectProperty.homMk (HomologicalComplex.cylinder.π X.obj)
  let a : X ⟶ Z := ObjectProperty.homMk (HomologicalComplex.cylinder.ι₀ X.obj)
  let a' : X ⟶ Z := ObjectProperty.homMk (HomologicalComplex.cylinder.ι₁ X.obj)
  have hp : W p := (HomologicalComplex.cylinder.homotopyEquiv X.obj
    (fun j => ⟨j - 1, by simp⟩)).quasiIso_hom
  let ep := Localization.Construction.wIso p hp
  have ha : W.Q.map a = W.Q.map a' := by
    apply (cancel_mono ep.hom).mp
    change W.Q.map a ≫ W.Q.map p = W.Q.map a' ≫ W.Q.map p
    rw [← W.Q.map_comp, ← W.Q.map_comp]
    congr 1
    apply ObjectProperty.hom_ext
    exact (HomologicalComplex.cylinder.ι₀_π X.obj).trans
      (HomologicalComplex.cylinder.ι₁_π X.obj).symm
  let d : Z.obj ⟶ J := HomologicalComplex.cylinder.desc g g' h
  have h₀ : a.hom ≫ d = g := HomologicalComplex.cylinder.ι₀_desc g g' h
  have h₁ : a'.hom ≫ d = g' := HomologicalComplex.cylinder.ι₁_desc g g' h
  rw [supportedRoof_le I lo m n hmn u g, supportedRoof_le I lo m n hmn u g',
    ← h₀, ← h₁, supportedRoof_precomp I lo n u d a, supportedRoof_precomp I lo n u d a', ha]

private theorem exists_supported_bound {X Y : BoundedSupported (k := k) I}
    {J : AmbientComplex k A} (hi : ℤ) [Y.obj.IsStrictlyLE hi] [(gamma I J).IsLE hi] :
    ∃ m : ℤ, X.obj.IsStrictlyLE m ∧ Y.obj.IsStrictlyLE m ∧ (gamma I J).IsLE m := by
  obtain ⟨l, b, hb⟩ := X.property.2
  refine ⟨max hi b, ?_, Y.obj.isStrictlyLE_of_le hi _ (le_max_left ..),
    (gamma I J).isLE_of_le hi _ (le_max_left ..)⟩
  exact (X.obj.isStrictlyLE_iff _).mpr fun j hj =>
    hb j (.inr ((le_max_right hi b).trans_lt hj))

private noncomputable def supportedRoofVia {X Y : BoundedSupported (k := k) I}
    {J : AmbientComplex k A} (lo hi : ℤ) [J.IsStrictlyGE lo] [J.IsKInjective]
    [Y.obj.IsStrictlyLE hi] [(gamma I J).IsLE hi] [QuasiIso (gammaι I J)]
    (u : Y.obj ⟶ J) [QuasiIso u] (f : DerivedCategory.Q.obj X.obj ⟶ DerivedCategory.Q.obj J) :
    (supportedQuasiIso k I).Q.obj X ⟶ (supportedQuasiIso k I).Q.obj Y := by
  let h := exists_supported_bound I (X := X) (Y := Y) (J := J) hi
  letI := h.choose_spec.1
  letI := h.choose_spec.2.1
  letI := h.choose_spec.2.2
  exact supportedRoof I lo h.choose u (exists_chain_map f).choose

private theorem supportedRoofVia_eq {X Y : BoundedSupported (k := k) I}
    {J : AmbientComplex k A} (lo hi m : ℤ) [J.IsStrictlyGE lo] [J.IsKInjective]
    [Y.obj.IsStrictlyLE hi] [(gamma I J).IsLE hi] [QuasiIso (gammaι I J)]
    [X.obj.IsStrictlyLE m] [Y.obj.IsStrictlyLE m] [(gamma I J).IsLE m]
    (u : Y.obj ⟶ J) [QuasiIso u] (g : X.obj ⟶ J) :
    supportedRoofVia I lo hi u (DerivedCategory.Q.map g) = supportedRoof I lo m u g := by
  let h := exists_supported_bound I (X := X) (Y := Y) (J := J) hi
  let d := exists_chain_map (DerivedCategory.Q.map g)
  let l := h.choose
  letI : X.obj.IsStrictlyLE l := h.choose_spec.1
  letI : Y.obj.IsStrictlyLE l := h.choose_spec.2.1
  letI : (gamma I J).IsLE l := h.choose_spec.2.2
  let n := max l m
  have hln : l ≤ n := le_max_left ..
  have hmn : m ≤ n := le_max_right ..
  have := X.obj.isStrictlyLE_of_le l n hln
  have := Y.obj.isStrictlyLE_of_le l n hln
  have := (gamma I J).isLE_of_le l n hln
  obtain ⟨H⟩ := homotopy_of_Q_map_eq d.choose_spec
  change supportedRoof I lo l u d.choose = _
  rw [supportedRoof_le I lo l n hln u d.choose, supportedRoof_le I lo m n hmn u g]
  exact supportedRoof_homotopy I lo n u H

-- Recover a localized morphism by composing in the ambient category with
-- the chosen injective resolution and then lifting to a supported roof.
private theorem comparison_faithful [CharZero k] [Algebra.Smooth k A] :
    (derivedComparison k I).Faithful := by
  refine ⟨?_⟩
  intro X' Y' f g hfg
  let W := supportedQuasiIso k I
  obtain ⟨Y, rfl⟩ := (Localization.Construction.objEquiv W).surjective Y'
  change X' ⟶ W.Q.obj Y at f g
  obtain ⟨J, lo, hi, u, hJ, hY, hK, hu, hΓ, hb⟩ := exists_supported_resolution I Y
  let L : ∀ X : W.Localization, ((compareAmbient I).obj X ⟶ DerivedCategory.Q.obj J) →
      (X ⟶ W.Q.obj Y) := fun X => by
    rcases X with ⟨⟨X⟩⟩
    exact supportedRoofVia I lo hi u
  let P : MorphismProperty W.Localization := fun X Z f =>
    ∀ h : (compareAmbient I).obj Z ⟶ DerivedCategory.Q.obj J,
      L X ((compareAmbient I).map f ≫ h) = f ≫ L Z h
  haveI : P.IsStableUnderComposition := ⟨fun f g hf hg h => by
    rw [(compareAmbient I).map_comp, Category.assoc, hf, hg, Category.assoc]⟩
  have hP : P = ⊤ := Localization.Construction.morphismProperty_eq_top' P (by
    intro U V f h
    obtain ⟨d, hd⟩ := exists_chain_map (X := V.obj) (J := J) h
    obtain ⟨lU, mU, bU⟩ := U.property.2
    obtain ⟨lV, mV, bV⟩ := V.property.2
    let m := max hi (max mU mV)
    have h₀ : hi ≤ m := le_max_left ..
    have h₁ : mU ≤ m := (le_max_left mU mV).trans (le_max_right ..)
    have h₂ : mV ≤ m := (le_max_right mU mV).trans (le_max_right ..)
    have := Y.obj.isStrictlyLE_of_le hi m h₀
    have := (gamma I J).isLE_of_le hi m h₀
    have : U.obj.IsStrictlyLE m :=
      (U.obj.isStrictlyLE_iff m).mpr fun j hj => bU j (.inr (h₁.trans_lt hj))
    have : V.obj.IsStrictlyLE m :=
      (V.obj.isStrictlyLE_iff m).mpr fun j hj => bV j (.inr (h₂.trans_lt hj))
    change L _ ((compareAmbient I).map (W.Q.map f) ≫ h) = _
    rw [compareAmbient_map, ← hd]
    change supportedRoofVia I lo hi u (DerivedCategory.Q.map f.hom ≫ DerivedCategory.Q.map d) =
      W.Q.map f ≫ supportedRoofVia I lo hi u (DerivedCategory.Q.map d)
    rw [← DerivedCategory.Q.map_comp f.hom d]
    change supportedRoofVia I lo hi u (DerivedCategory.Q.map (f.hom ≫ d)) =
      W.Q.map f ≫ supportedRoofVia I lo hi u (DerivedCategory.Q.map d)
    rw [supportedRoofVia_eq I lo hi m, supportedRoofVia_eq I lo hi m]
    exact supportedRoof_precomp I lo m u d f) (by
    intro X Z e he h
    have h' := he ((compareAmbient I).map e.inv ≫ h)
    rw [← Category.assoc, ← (compareAmbient I).map_comp, e.hom_inv_id,
      (compareAmbient I).map_id, Category.id_comp] at h'
    rw [h', Iso.inv_hom_id_assoc])
  have hAll {X Z : W.Localization} (v : X ⟶ Z) : P v := by
    rw [hP]
    trivial
  let v : (compareAmbient I).obj (W.Q.obj Y) ⟶ DerivedCategory.Q.obj J := DerivedCategory.Q.map u
  have hL : L (W.Q.obj Y) v = 𝟙 (W.Q.obj Y) := by
    change supportedRoofVia I lo hi u (DerivedCategory.Q.map u) = _
    rw [supportedRoofVia_eq I lo hi hi]
    unfold supportedRoof
    exact (Localization.Construction.wIso (supportedFactor I lo hi u)
      (supportedFactor_qi I lo hi u)).hom_inv_id
  have hf := hAll f v
  have hg := hAll g v
  have hh : (compareAmbient I).map f = (compareAmbient I).map g :=
    congrArg ((SupportedBoundedDerived k I).ι.map) hfg
  have hf' : L X' ((compareAmbient I).map f ≫ v) = f :=
    hf.trans ((congrArg (f ≫ ·) hL).trans (Category.comp_id f))
  have hg' : L X' ((compareAmbient I).map g ≫ v) = g :=
    hg.trans ((congrArg (g ≫ ·) hL).trans (Category.comp_id g))
  exact hf'.symm.trans
    ((congrArg (fun w => L X' (w ≫ v)) hh).trans hg')

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_338810.main := by
  intro k A _ _ _ _ _ I
  exact ⟨OMA.comparison_faithful I, OMA.comparison_full I, OMA.comparison_essSurj I⟩
