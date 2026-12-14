import OMAStatements.S_mo_87665

/-
Crux. For every natural number d, every involutive additive endomorphism s
of ℤ^d, and every character u : ℤ^d → ℂˣ with conjugate(u(s(m))) = u(m)
for every m ∈ ℤ^d, there exist an additive map n : ℤ^d → ℤ and a family
of characters p_t : ℤ^d → ℂˣ indexed by all t ∈ ℝ such that p_0 = u,
and for every m ∈ ℤ^d, n(s(m)) = n(m), p_1(m) = (-1)^(n(m)),
the map t ↦ p_t(m) is continuous, and for every t ∈ ℝ,
conjugate(p_t(s(m))) = p_t(m).
-/


open scoped BigOperators ComplexConjugate
open Complex

local instance (priority := 2000) intermediateRatAlgebra {K : Type*} [Field K]
    [Algebra ℚ K] (F : IntermediateField ℚ K) : Algebra ℚ F := F.algebra'

namespace TorusWork

private abbrev L (d : ℕ) := Fin d → ℤ

private noncomputable def expHom : Multiplicative ℂ →* ℂ where
  toFun z := Complex.exp z.toAdd
  map_one' := Complex.exp_zero
  map_mul' x y := Complex.exp_add x.toAdd y.toAdd

private theorem liftLog {d : ℕ} (u : Multiplicative (L d) →* ℂ) :
    ∃ l : L d →+ ℂ, ∀ m, Complex.exp (l m) = u (Multiplicative.ofAdd m) := by
  classical
  let b : Fin d → L d := fun i => Pi.single i 1
  let z : Fin d → ℂ := fun i => Complex.log (u (Multiplicative.ofAdd (b i)))
  let l : L d →+ ℂ :=
    { toFun := fun m => ∑ i, m i • z i
      map_zero' := by simp
      map_add' := by intro m n; simp [Pi.add_apply, add_mul, Finset.sum_add_distrib] }
  refine ⟨l, fun m => ?_⟩
  change expHom (Multiplicative.ofAdd (∑ i, m i • z i)) = _
  rw [ofAdd_sum, map_prod]
  have hm : (∑ i, m i • b i) = m := by
    funext j
    simp [b, Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [← hm, ofAdd_sum, map_prod]
  apply Finset.prod_congr rfl
  intro i _
  rw [ofAdd_zsmul, ofAdd_zsmul, map_zpow, map_zpow]
  exact congrArg (fun x : ℂ => x ^ m i) (Complex.exp_log ((IsUnit.map u (Group.isUnit _)).ne_zero))

private theorem equivariantLogPath {d : ℕ} (s : L d →+ L d)
    (hs : Function.Involutive s) (u : Multiplicative (L d) →* ℂ)
    (hu : ∀ m, conj (u (Multiplicative.ofAdd (s m))) = u (Multiplicative.ofAdd m)) :
    ∃ (n : L d →+ ℤ) (p : ℝ → Multiplicative (L d) →* ℂ),
      (∀ m, n (s m) = n m) ∧ p 0 = u ∧
      (∀ m, p 1 (Multiplicative.ofAdd m) = (-1 : ℂ) ^ (n m)) ∧
      (∀ t m, conj (p t (Multiplicative.ofAdd (s m))) = p t (Multiplicative.ofAdd m)) ∧
      (∀ m, Continuous (fun t => p t (Multiplicative.ofAdd m))) := by
  obtain ⟨l, hl⟩ := liftLog u
  let c : ℂ := (Real.pi : ℂ) * I
  have hc : c ≠ 0 := mul_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero) I_ne_zero
  have hcc : conj c = -c := by simp [c, map_mul]
  let sh : L d →+ ℂ := (starRingEnd ℂ).toAddMonoidHom.comp (l.comp s)
  have hsh (m : L d) : sh m = conj (l (s m)) := rfl
  have hex (m : L d) : Complex.exp (sh m) = Complex.exp (l m) := by
    rw [hsh, Complex.exp_conj, hl, hl, hu]
  have hδ (m : L d) : ∃ n : ℤ, l m - sh m = n * (2 * c) := by
    have he : Complex.exp (l m - sh m) = 1 := by
      rw [Complex.exp_sub, hex, div_self (Complex.exp_ne_zero _)]
    obtain ⟨i, hi⟩ := Complex.exp_eq_one_iff.mp he
    exact ⟨i, hi.trans (by dsimp [c]; ring)⟩
  choose k hk using hδ
  have hinj : Function.Injective (fun j : ℤ => (j : ℂ) * (2 * c)) :=
    (mul_left_injective₀ (mul_ne_zero two_ne_zero hc)).comp Int.cast_injective
  let n : L d →+ ℤ :=
    { toFun := k
      map_zero' := hinj (by simp [← hk])
      map_add' := fun x y => hinj (by simp only [← hk, Int.cast_add, add_mul, map_add]; ring) }
  have hn (m : L d) : l m - sh m = (n m : ℂ) * (2 * c) := hk m
  have hns (m : L d) : n (s m) = n m := by
    apply hinj
    have h := congrArg (conj : ℂ → ℂ) (hn m)
    rw [map_sub, hsh, starRingEnd_self_apply, map_mul, map_mul, map_intCast, map_ofNat, hcc] at h
    change (n (s m) : ℂ) * (2 * c) = (n m : ℂ) * (2 * c)
    rw [← hn (s m), ← hn m, hsh (s m), hs m, hsh m]
    linear_combination -h - hn m
  let v (t : ℝ) : L d →+ ℂ :=
    { toFun := fun m => (1 - (t : ℂ)) * l m + (t : ℂ) * ((n m : ℂ) * c)
      map_zero' := by simp
      map_add' := by intro x y; simp only [map_add, Int.cast_add]; ring }
  let p (t : ℝ) : Multiplicative (L d) →* ℂ := expHom.comp (v t).toMultiplicative
  have hp (t : ℝ) (m : L d) : p t (Multiplicative.ofAdd m) = Complex.exp (v t m) := rfl
  refine ⟨n, p, hns, ?_, ?_, ?_, ?_⟩
  · apply MonoidHom.ext
    intro m
    change p 0 (Multiplicative.ofAdd m.toAdd) = u (Multiplicative.ofAdd m.toAdd)
    rw [hp]
    simpa [v] using hl m.toAdd
  · intro m
    rw [hp]
    change Complex.exp ((1 - ((1 : ℝ) : ℂ)) * l m + ((1 : ℝ) : ℂ) * ((n m : ℂ) * c)) = _
    simp only [ofReal_one, sub_self, zero_mul, one_mul, zero_add]
    rw [← zsmul_eq_mul, show Complex.exp ((n m) • c) =
      expHom (Multiplicative.ofAdd ((n m) • c)) from rfl]
    rw [ofAdd_zsmul, map_zpow]
    change Complex.exp c ^ n m = _
    rw [show Complex.exp c = -1 from Complex.exp_pi_mul_I]
  · intro t m
    rw [hp, hp, ← Complex.exp_conj]
    have hv : v t m - conj (v t (s m)) = l m - sh m := by
      change (1 - (t : ℂ)) * l m + (t : ℂ) * ((n m : ℂ) * c) -
        conj ((1 - (t : ℂ)) * l (s m) + (t : ℂ) * ((n (s m) : ℂ) * c)) = _
      simp only [map_add, map_mul, map_sub, map_one, conj_ofReal, map_intCast, hcc, hns, ← hsh]
      linear_combination -(t : ℂ) * hn m
    have he : Complex.exp (v t m - conj (v t (s m))) = 1 := by
      rw [hv, Complex.exp_sub, hex, div_self (Complex.exp_ne_zero _)]
    rw [Complex.exp_sub, div_eq_one_iff_eq (Complex.exp_ne_zero _)] at he
    exact he.symm
  · intro m
    simp only [hp]
    change Continuous (fun t : ℝ =>
      Complex.exp ((1 - (t : ℂ)) * l m + (t : ℂ) * ((n m : ℂ) * c)))
    fun_prop

end TorusWork


open scoped TensorProduct BigOperators ComplexConjugate
open Algebra Coalgebra TensorProduct WithConv

namespace TorusWork

section Split

variable {A K : Type*} [CommRing A] [HopfAlgebra ℚ A] [Field K] [Algebra ℚ K]

private abbrev galTensor (s : K ≃ₐ[ℚ] K) :
    K ⊗[ℚ] A →ₐ[ℚ] K ⊗[ℚ] A :=
  Algebra.TensorProduct.map s.toAlgHom (AlgHom.id ℚ A)

private noncomputable def galDouble (s : K ≃ₐ[ℚ] K) :
    (K ⊗[ℚ] A) ⊗[K] (K ⊗[ℚ] A) →+* (K ⊗[ℚ] A) ⊗[K] (K ⊗[ℚ] A) :=
  Algebra.TensorProduct.mapRingHom s.toRingHom (galTensor s).toRingHom (galTensor s).toRingHom
    (by ext k; simp [Algebra.TensorProduct.algebraMap_apply])
    (by ext k; simp [Algebra.TensorProduct.algebraMap_apply])

private theorem galTensor_groupLike (s : K ≃ₐ[ℚ] K) {x : K ⊗[ℚ] A}
    (hx : IsGroupLikeElem K x) : IsGroupLikeElem K (galTensor s x) := by
  constructor
  · have h (y : K ⊗[ℚ] A) : counit (R := K) (galTensor s y) = s (counit (R := K) y) := by
      induction y with
      | zero => simp
      | tmul k a => simp [Algebra.smul_def]
      | add y z hy hz => simp [hy, hz]
    simp [h, hx]
  · have h (y : K ⊗[ℚ] A) :
        comul (R := K) (galTensor s y) = (galDouble (A := A) s) (comul (R := K) y) := by
      induction y with
      | zero => simp
      | add y z hy hz => simp [hy, hz]
      | tmul k a =>
        simp only [Algebra.TensorProduct.map_tmul, AlgEquiv.coe_toAlgHom, AlgHom.id_apply,
          TensorProduct.comul_tmul, CommSemiring.comul_apply]
        generalize comul (R := ℚ) a = w
        induction w with
        | zero => simp
        | add w v hw hv => simp [tmul_add, hw, hv]
        | tmul b c =>
          simp [galDouble, Algebra.TensorProduct.mapRingHom_tmul,
            TensorProduct.AlgebraTensorModule.tensorTensorTensorComm_tmul]
    rw [h, hx.comul_eq_tmul_self]
    simp [galDouble]

private noncomputable def monomial {d : ℕ}
    (e : (K ⊗[ℚ] A) ≃ₐc[K] AddMonoidAlgebra K (L d)) :
    Multiplicative (L d) →* (K ⊗[ℚ] A) :=
  e.symm.toAlgEquiv.toMonoidHom.comp (AddMonoidAlgebra.of K (L d))

private theorem monomial_injective {d : ℕ}
    (e : (K ⊗[ℚ] A) ≃ₐc[K] AddMonoidAlgebra K (L d)) :
    Function.Injective (monomial e) :=
  e.symm.injective.comp (AddMonoidAlgebra.single_left_injective one_ne_zero)

private theorem galMonomial_exists {d : ℕ}
    (e : (K ⊗[ℚ] A) ≃ₐc[K] AddMonoidAlgebra K (L d)) (s : K ≃ₐ[ℚ] K)
    (m : L d) : ∃ n : L d,
      monomial e (Multiplicative.ofAdd n) = galTensor s (monomial e (Multiplicative.ofAdd m)) := by
  have hm : IsGroupLikeElem K (monomial e (Multiplicative.ofAdd m)) :=
    (AddMonoidAlgebra.isGroupLikeElem_of m).map e.symm
  obtain ⟨n, hn⟩ := AddMonoidAlgebra.isGroupLikeElem_iff_mem_range_of.mp
    ((galTensor_groupLike s hm).map e)
  refine ⟨n.toAdd, ?_⟩
  change e.symm (AddMonoidAlgebra.of K (L d) n) = _
  rw [hn, BialgEquiv.symm_apply_apply]

private noncomputable def latticeAction {d : ℕ}
    (e : (K ⊗[ℚ] A) ≃ₐc[K] AddMonoidAlgebra K (L d)) (s : K ≃ₐ[ℚ] K) :
    L d →+ L d := by
  let f (m : L d) := (galMonomial_exists e s m).choose
  have hf (m : L d) : monomial e (Multiplicative.ofAdd (f m)) =
      galTensor s (monomial e (Multiplicative.ofAdd m)) :=
    (galMonomial_exists e s m).choose_spec
  refine { toFun := f, map_zero' := ?_, map_add' := ?_ }
  · apply monomial_injective e
    change monomial e (Multiplicative.ofAdd (f 0)) = monomial e (Multiplicative.ofAdd 0)
    rw [hf 0]
    simp only [show Multiplicative.ofAdd (0 : L d) = 1 from rfl, map_one]
  · intro x y
    apply monomial_injective e
    change monomial e (Multiplicative.ofAdd (f (x + y))) =
      monomial e (Multiplicative.ofAdd (f x) * Multiplicative.ofAdd (f y))
    rw [hf, map_mul, hf, hf, ← map_mul, ← map_mul]
    rfl

private theorem latticeAction_monomial {d : ℕ}
    (e : (K ⊗[ℚ] A) ≃ₐc[K] AddMonoidAlgebra K (L d)) (s : K ≃ₐ[ℚ] K) (m : L d) :
    monomial e (Multiplicative.ofAdd (latticeAction e s m)) =
      galTensor s (monomial e (Multiplicative.ofAdd m)) :=
  (galMonomial_exists e s m).choose_spec

private theorem galTensor_involutive (s : K ≃ₐ[ℚ] K) (hs : Function.Involutive s) :
    Function.Involutive (galTensor (A := A) s) := by
  have h : (galTensor (A := A) s).comp (galTensor s) = AlgHom.id ℚ _ := by
    apply Algebra.TensorProduct.ext'
    intro k a
    simp only [AlgHom.comp_apply, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
      AlgEquiv.coe_toAlgHom, hs k]
  exact AlgHom.congr_fun h

private theorem latticeAction_involutive {d : ℕ}
    (e : (K ⊗[ℚ] A) ≃ₐc[K] AddMonoidAlgebra K (L d)) (s : K ≃ₐ[ℚ] K)
    (hs : Function.Involutive s) : Function.Involutive (latticeAction e s) := by
  intro m
  apply monomial_injective e
  change monomial e (Multiplicative.ofAdd (latticeAction e s (latticeAction e s m))) =
    monomial e (Multiplicative.ofAdd m)
  rw [latticeAction_monomial, latticeAction_monomial, galTensor_involutive s hs]

end Split
end TorusWork


open scoped TensorProduct BigOperators ComplexConjugate Classical
open Algebra Coalgebra TensorProduct WithConv
open OMA.S_mo_87665

namespace TorusWork

section Norm

variable {A : Type*} [CommRing A] [HopfAlgebra ℚ A]

private noncomputable def pushPoint {F E : Type*} [CommRing F] [CommRing E]
    [Algebra ℚ F] [Algebra ℚ E] (f : F →ₐ[ℚ] E) :
    WithConv (A →ₐ[ℚ] F) →* WithConv (A →ₐ[ℚ] E) where
  toFun p := toConv (f.comp p.ofConv)
  map_one' := by
    apply WithConv.ofConv_injective
    ext a
    change f ((1 : WithConv (A →ₐ[ℚ] F)) a) = (1 : WithConv (A →ₐ[ℚ] E)) a
    simp
  map_mul' p q := WithConv.ofConv_injective (AlgHom.comp_convMul_distrib f p q)

private theorem continuous_push_prod {X : Type*} [TopologicalSpace X]
    [IsCocomm ℚ A] {ι : Type*} (s : Finset ι)
    (f : ι → X → WithConv (A →ₐ[ℚ] ℂ))
    (hf : ∀ i a, Continuous (fun x => f i x a)) (a : A) :
    Continuous (fun x => (∏ i ∈ s, f i x) a) := by
  classical
  induction s using Finset.induction_on generalizing a with
  | empty => simpa using (continuous_const : Continuous (fun _ : X => algebraMap ℚ ℂ (counit (R := ℚ) a)))
  | insert i s hi ih =>
    simp only [Finset.prod_insert hi, AlgHom.convMul_apply]
    generalize comul (R := ℚ) a = w
    induction w with
    | zero => simpa only [map_zero] using continuous_const
    | tmul b c =>
      simp only [Algebra.TensorProduct.lift_tmul]
      exact (hf i b).mul (ih c)
    | add y z hy hz =>
      simp only [map_add]
      exact hy.add hz

private noncomputable def realify (p : A →ₐ[ℚ] ℂ) (hp : ∀ a, conj (p a) = p a) :
    RealPoints A where
  toFun a := (p a).re
  map_zero' := by simp
  map_one' := by simp
  map_add' a b := by simp
  map_mul' a b := by
    have h : ∀ c, (p c).im = 0 := fun c => Complex.conj_eq_iff_im.mp (hp c)
    simp [Complex.mul_re, h]
  commutes' q := by simp

private theorem realify_continuous {X : Type*} [TopologicalSpace X]
    (p : X → A →ₐ[ℚ] ℂ) (hp : ∀ x a, conj (p x a) = p x a)
    (hcont : ∀ a, Continuous (fun x => p x a)) :
    Continuous (fun x => realify (p x) (hp x)) := by
  apply continuous_induced_rng.mpr
  exact continuous_pi fun a => Complex.continuous_re.comp (hcont a)

private theorem component_of_family {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    (p : X → RealPoints A) (hp : Continuous p) (x y : X) :
    ConnectedComponents.mk (p x) = ConnectedComponents.mk (p y) := by
  apply ConnectedComponents.coe_eq_coe'.mpr
  exact (isPreconnected_range hp).subset_connectedComponent
    (Set.mem_range_self y) (Set.mem_range_self x)

private noncomputable def zpowPoint {F : Type*} [Field F] (z : F) (hz : z ≠ 0) :
    Multiplicative ℤ →* F where
  toFun n := z ^ n.toAdd
  map_one' := zpow_zero z
  map_mul' x y := zpow_add₀ hz x.toAdd y.toAdd

private noncomputable def evalLaurent {F E : Type*} [Field F] [Field E]
    [Algebra ℚ F] [Algebra ℚ E] (f : F →ₐ[ℚ] E) (z : E) (hz : z ≠ 0) :
    AddMonoidAlgebra F ℤ →ₐ[ℚ] E :=
  AddMonoidAlgebra.liftNCAlgHom f (zpowPoint z hz) (fun _ _ => .all ..)

private theorem evalLaurent_single {F E : Type*} [Field F] [Field E]
    [Algebra ℚ F] [Algebra ℚ E] (f : F →ₐ[ℚ] E) (z : E) (hz : z ≠ 0) (i : ℤ) (r : F) :
    evalLaurent f z hz (AddMonoidAlgebra.single i r) = f r * z ^ i := by
  rw [evalLaurent, AddMonoidAlgebra.coe_liftNCAlgHom, AddMonoidAlgebra.liftNC_single]
  rfl

private theorem evalLaurent_congr_z {F E : Type*} [Field F] [Field E]
    [Algebra ℚ F] [Algebra ℚ E] (i : F →ₐ[ℚ] E) {z w : E}
    (hz : z ≠ 0) (hw : w ≠ 0) (h : z = w) :
    evalLaurent i z hz = evalLaurent i w hw := by
  subst w
  rfl

private theorem evalLaurent_natural {F E D : Type*} [Field F] [Field E] [Field D]
    [Algebra ℚ F] [Algebra ℚ E] [Algebra ℚ D]
    (f : F →ₐ[ℚ] E) (g : E →ₐ[ℚ] D) (z : E) (hz : z ≠ 0) :
    g.comp (evalLaurent f z hz) = evalLaurent (g.comp f) (g z) ((map_ne_zero g).mpr hz) := by
  apply AlgHom.ext
  intro w
  induction w using AddMonoidAlgebra.induction_on with
  | of i =>
    change g (evalLaurent f z hz (AddMonoidAlgebra.single i 1)) =
      evalLaurent (g.comp f) (g z) _ (AddMonoidAlgebra.single i 1)
    simp only [evalLaurent_single, map_one, one_mul]
    exact map_zpow₀ g z i
  | add x y hx hy => simp only [map_add, hx, hy]
  | smul r x hx =>
    change g (evalLaurent f z hz (r • x)) = evalLaurent (g.comp f) (g z) _ (r • x)
    rw [show r • x = AddMonoidAlgebra.single 0 r * x from by rw [Algebra.smul_def]; rfl]
    change g.comp (evalLaurent f z hz) (_ * _) = _
    simp only [map_mul, hx, AlgHom.comp_apply, evalLaurent_single, zpow_zero, mul_one]

private theorem continuous_evalLaurent {F X : Type*} [Field F] [Algebra ℚ F]
    [TopologicalSpace X] (f : F →ₐ[ℚ] ℂ) (z : X → ℂ) (hz : ∀ t, z t ≠ 0)
    (hc : Continuous z) (w : AddMonoidAlgebra F ℤ) :
    Continuous (fun t => evalLaurent f (z t) (hz t) w) := by
  induction w using AddMonoidAlgebra.induction_on with
  | of i =>
    change Continuous (fun t => evalLaurent f (z t) (hz t) (AddMonoidAlgebra.single i 1))
    simpa only [evalLaurent_single, map_one, one_mul] using hc.zpow₀ i (fun t => Or.inl (hz t))
  | add x y hx hy =>
    simp only [map_add]
    exact hx.add hy
  | smul r x hx =>
    rw [show r • x = AddMonoidAlgebra.single 0 r * x from by rw [Algebra.smul_def]; rfl]
    simp only [map_mul, evalLaurent_single, zpow_zero, mul_one]
    exact continuous_const.mul hx

private noncomputable abbrev conjAlg : ℂ →ₐ[ℚ] ℂ := (starRingEnd ℂ).toRatAlgHom

private theorem archSignApprox {F : Type*} [Field F] [Algebra ℚ F] [NumberField F]
    (f₀ : F →ₐ[ℚ] ℂ) (hf₀ : conjAlg.comp f₀ = f₀) :
    ∃ x : F, ∀ f : F →ₐ[ℚ] ℂ, 0 < (if f = f₀ then -(f x).re else (f x).re) := by
  classical
  open NumberField NumberField.InfinitePlace in
  let v₀ := mk f₀.toRingHom
  have hreal (f : F →ₐ[ℚ] ℂ) : mk f.toRingHom = v₀ ↔ f = f₀ := by
    change mk f.toRingHom = mk f₀.toRingHom ↔ _
    rw [eq_comm (a := mk f.toRingHom), mk_eq_iff]
    have h : ComplexEmbedding.conjugate f₀.toRingHom = f₀.toRingHom :=
      congrArg AlgHom.toRingHom hf₀
    rw [h, or_self]
    exact ⟨fun h' => AlgHom.ext (fun x => RingHom.congr_fun h'.symm x),
      fun h' => congrArg AlgHom.toRingHom h'.symm⟩
  let c (v : InfinitePlace F) : ℝ := if v = v₀ then -1 else 1
  let g (v : InfinitePlace F) (y : WithAbs v.1) : ℝ := (v.embedding (WithAbs.equiv v.1 y)).re
  have hg (v : InfinitePlace F) : Continuous (g v) :=
    Complex.continuous_re.comp v.isometry_embedding.continuous
  let S : Set ((v : InfinitePlace F) → WithAbs v.1) :=
    ⋂ v, (fun x : (w : InfinitePlace F) → WithAbs w.1 => c v * g v (x v)) ⁻¹' Set.Ioi 0
  have hopen : IsOpen S := by
    change IsOpen (⋂ v, (fun x : (v : InfinitePlace F) → WithAbs v.1 => c v * g v (x v)) ⁻¹'
      Set.Ioi (0 : ℝ))
    exact isOpen_iInter_of_finite (fun v =>
      isOpen_Ioi.preimage (continuous_const.mul ((hg v).comp (continuous_apply v))))
  have hs : S.Nonempty := by
    refine ⟨fun v => if v = v₀ then -1 else 1, Set.mem_iInter.mpr (fun v => ?_)⟩
    change 0 < c v * g v (if v = v₀ then -1 else 1)
    by_cases hv : v = v₀ <;> simp [c, g, hv]
  obtain ⟨x, hx⟩ := (denseRange_algebraMap_pi F).exists_mem_open hopen hs
  refine ⟨x, fun f => ?_⟩
  have h := Set.mem_iInter.mp hx (mk f.toRingHom)
  change 0 < c (mk f.toRingHom) * ((mk f.toRingHom).embedding x).re at h
  have he : ((mk f.toRingHom).embedding x).re = (f x).re := by
    rcases embedding_mk_eq f.toRingHom with hh | hh
    · rw [hh]; rfl
    · rw [hh, ComplexEmbedding.conjugate_coe_eq, Complex.conj_re]; rfl
  simpa only [c, hreal f, he, ite_mul, neg_one_mul, one_mul] using h

end Norm
end TorusWork


open scoped TensorProduct BigOperators ComplexConjugate Classical
open Algebra Coalgebra TensorProduct WithConv
open OMA.S_mo_87665

namespace TorusWork

section Bridge

variable {A K : Type*} [CommRing A] [HopfAlgebra ℚ A] [Field K] [Algebra ℚ K]
variable {d : ℕ} (e : (K ⊗[ℚ] A) ≃ₐc[K] AddMonoidAlgebra K (L d))

private theorem splitCocomm (e : (K ⊗[ℚ] A) ≃ₐc[K] AddMonoidAlgebra K (L d)) : IsCocomm ℚ A := by
  let B := K ⊗[ℚ] A
  have hB (x : B) : TensorProduct.comm K B B (comul (R := K) x) = comul (R := K) x := by
    obtain ⟨y, rfl⟩ := e.symm.surjective x
    change TensorProduct.comm K B B (comul (R := K) (e.symm y)) = comul (R := K) (e.symm y)
    rw [← CoalgHomClass.map_comp_comul_apply e.symm]
    have hc (w : AddMonoidAlgebra K (L d) ⊗[K] AddMonoidAlgebra K (L d)) :
        TensorProduct.comm K B B (TensorProduct.map (↑e.symm : AddMonoidAlgebra K (L d) →ₗ[K] B) (↑e.symm : AddMonoidAlgebra K (L d) →ₗ[K] B) w) =
          TensorProduct.map (↑e.symm : AddMonoidAlgebra K (L d) →ₗ[K] B) (↑e.symm : AddMonoidAlgebra K (L d) →ₗ[K] B) (TensorProduct.comm K _ _ w) := by
      induction w with
      | zero => simp
      | tmul y z => simp
      | add y z hy hz => simp [hy, hz]
    change TensorProduct.comm K B B (TensorProduct.map (↑e.symm : AddMonoidAlgebra K (L d) →ₗ[K] B)
      (↑e.symm : AddMonoidAlgebra K (L d) →ₗ[K] B) (comul y)) = _
    rw [hc, Coalgebra.comm_comul]
    congr 1
  let T := TensorProduct.AlgebraTensorModule.tensorTensorTensorComm ℚ K ℚ K K K A A
  let J (z : A ⊗[ℚ] A) : B ⊗[K] B := T (1 ⊗ₜ[ℚ] z)
  have hj : Function.Injective J :=
    T.injective.comp (Algebra.TensorProduct.includeRight_injective
      (A := K ⊗[K] K) (RingHom.injective (algebraMap ℚ (K ⊗[K] K))))
  have hjm (a b : A) : J (a ⊗ₜ[ℚ] b) = (1 ⊗ₜ[ℚ] a) ⊗ₜ[K] (1 ⊗ₜ[ℚ] b) := by
    simp [J, T, Algebra.TensorProduct.one_def]
  have hjc (x : A ⊗[ℚ] A) :
      J (TensorProduct.comm ℚ A A x) = TensorProduct.comm K B B (J x) := by
    induction x with
    | zero => simp [J]
    | tmul a b => simp [hjm]
    | add x y hx hy => simpa only [map_add, J, tmul_add, T] using congrArg₂ (· + ·) hx hy
  constructor
  apply LinearMap.ext
  intro a
  apply hj
  change J (TensorProduct.comm ℚ A A (comul a)) = J (comul a)
  rw [hjc]
  have h : comul (R := K) (1 ⊗ₜ[ℚ] a : B) = J (comul a) := by
    exact TensorProduct.comul_tmul (R := ℚ) (1 : K) a |>.trans (by rw [CommSemiring.comul_apply]; rfl)
  rw [← h]
  exact hB (1 ⊗ₜ[ℚ] a)

private theorem splitHomExt {E : Type*} [CommRing E] [Algebra ℚ E]
    {f g : K ⊗[ℚ] A →ₐ[ℚ] E}
    (hk : ∀ k : K, f (algebraMap K (K ⊗[ℚ] A) k) = g (algebraMap K (K ⊗[ℚ] A) k))
    (hm : ∀ m : L d, f (monomial e (Multiplicative.ofAdd m)) =
      g (monomial e (Multiplicative.ofAdd m))) : f = g := by
  apply AlgHom.ext
  intro x
  obtain ⟨w, rfl⟩ := e.symm.surjective x
  induction w using AddMonoidAlgebra.induction_on with
  | of m => exact hm m
  | add x y hx hy =>
    change f (e.symm (x + y)) = g (e.symm (x + y))
    change f (e.symm x) = g (e.symm x) at hx
    change f (e.symm y) = g (e.symm y) at hy
    simp only [map_add, hx, hy]
  | smul k x hx =>
    change f (e.symm (k • x)) = g (e.symm (k • x))
    change f (e.symm x) = g (e.symm x) at hx
    rw [show e.symm (k • x) = k • e.symm x from map_smul e.symm.toAlgEquiv k x,
      Algebra.smul_def, map_mul, map_mul, hk, hx]

private noncomputable def splitEval (j : K →ₐ[ℚ] ℂ) (u : Multiplicative (L d) →* ℂ) :
    K ⊗[ℚ] A →ₐ[ℚ] ℂ :=
  (AddMonoidAlgebra.liftNCAlgHom j u (fun _ _ => .all ..)).comp
    (e.toAlgEquiv.toAlgHom.restrictScalars ℚ)

private theorem splitEval_monomial (j : K →ₐ[ℚ] ℂ)
    (u : Multiplicative (L d) →* ℂ) (m : L d) :
    splitEval e j u (monomial e (Multiplicative.ofAdd m)) = u (Multiplicative.ofAdd m) := by
  change AddMonoidAlgebra.liftNCAlgHom j u (fun _ _ => .all ..) (e (e.symm (AddMonoidAlgebra.single m 1))) = _
  rw [BialgEquiv.apply_symm_apply, AddMonoidAlgebra.coe_liftNCAlgHom, AddMonoidAlgebra.liftNC_single]
  simp

private theorem splitEval_scalar (j : K →ₐ[ℚ] ℂ)
    (u : Multiplicative (L d) →* ℂ) (k : K) :
    splitEval e j u (algebraMap K (K ⊗[ℚ] A) k) = j k := by
  change AddMonoidAlgebra.liftNCAlgHom j u (fun _ _ => .all ..) (e (algebraMap K _ k)) = _
  rw [show e (algebraMap K _ k) = AddMonoidAlgebra.single 0 k from e.toAlgEquiv.commutes k,
    AddMonoidAlgebra.coe_liftNCAlgHom, AddMonoidAlgebra.liftNC_single]
  simp

private theorem continuous_splitEval {X : Type*} [TopologicalSpace X]
    (j : K →ₐ[ℚ] ℂ) (u : X → Multiplicative (L d) →* ℂ)
    (h : ∀ m : L d, Continuous (fun t => u t (Multiplicative.ofAdd m))) (x : K ⊗[ℚ] A) :
    Continuous (fun t => splitEval e j (u t) x) := by
  obtain ⟨w, rfl⟩ := e.symm.surjective x
  induction w using AddMonoidAlgebra.induction_on with
  | of m =>
    change Continuous (fun t => splitEval e j (u t) (monomial e (Multiplicative.ofAdd m)))
    simp only [splitEval_monomial]
    exact h m
  | add x y hx hy =>
    change Continuous (fun t => splitEval e j (u t) (e.symm (x + y)))
    simp only [map_add]
    exact hx.add hy
  | smul k x hx =>
    change Continuous (fun t => splitEval e j (u t) (e.symm (k • x)))
    simp only [Algebra.smul_def]
    simp only [map_mul, show e.symm (algebraMap K (AddMonoidAlgebra K (L d)) k) =
      algebraMap K (K ⊗[ℚ] A) k from e.symm.toAlgEquiv.commutes k, splitEval_scalar]
    change Continuous (fun t => j k * splitEval e j (u t) (e.symm x))
    exact continuous_const.mul hx

private def fixedScalars (s : K ≃ₐ[ℚ] K) : IntermediateField ℚ K where
  carrier := {x | s x = x}
  zero_mem' := map_zero s
  one_mem' := map_one s
  add_mem' hx hy := by simpa only [Set.mem_ofPred_eq, map_add] using congrArg₂ (· + ·) hx hy
  mul_mem' hx hy := by simpa only [Set.mem_ofPred_eq, map_mul] using congrArg₂ (· * ·) hx hy
  inv_mem' x hx := by simpa only [Set.mem_ofPred_eq, map_inv₀] using congrArg Inv.inv hx
  algebraMap_mem' := fun r => s.commutes r

private noncomputable def cocharK (n : L d →+ ℤ) :
    K ⊗[ℚ] A →ₐc[K] AddMonoidAlgebra K ℤ :=
  (AddMonoidAlgebra.mapDomainBialgHom K n).comp e.toBialgHom

private theorem cocharK_monomial (n : L d →+ ℤ) (m : L d) :
    cocharK e n (monomial e (Multiplicative.ofAdd m)) = AddMonoidAlgebra.single (n m) 1 := by
  change AddMonoidAlgebra.mapDomainBialgHom K n (e (e.symm (AddMonoidAlgebra.single m 1))) = _
  rw [BialgEquiv.apply_symm_apply, AddMonoidAlgebra.mapDomainBialgHom_single]

private noncomputable def laurentMap {F E : Type*} [Field F] [Field E]
    [Algebra ℚ F] [Algebra ℚ E] (f : F →ₐ[ℚ] E) :
    AddMonoidAlgebra F ℤ →ₐ[ℚ] AddMonoidAlgebra E ℤ :=
  (AddMonoidAlgebra.mapRingHom ℤ f.toRingHom).toRatAlgHom

private theorem cocharK_equivariant (s : K ≃ₐ[ℚ] K) (n : L d →+ ℤ)
    (hn : ∀ m, n (latticeAction e s m) = n m) :
    (laurentMap s.toAlgHom).comp ((cocharK e n).toAlgHom.restrictScalars ℚ) =
      ((cocharK e n).toAlgHom.restrictScalars ℚ).comp (galTensor s) := by
  apply splitHomExt e
  · intro k
    simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply]
    change laurentMap s.toAlgHom (cocharK e n (k ⊗ₜ[ℚ] (1 : A))) =
      cocharK e n (galTensor s (k ⊗ₜ[ℚ] (1 : A)))
    rw [show galTensor s (k ⊗ₜ[ℚ] (1 : A)) = s k ⊗ₜ[ℚ] (1 : A) by simp]
    change laurentMap s.toAlgHom (cocharK e n (algebraMap K _ k)) =
      cocharK e n (algebraMap K _ (s k))
    rw [show cocharK e n (algebraMap K _ k) = algebraMap K _ k from (cocharK e n).toAlgHom.commutes k,
      show cocharK e n (algebraMap K _ (s k)) = algebraMap K _ (s k) from
        (cocharK e n).toAlgHom.commutes (s k)]
    change AddMonoidAlgebra.mapRingHom ℤ s.toRingHom (AddMonoidAlgebra.single 0 k) =
      AddMonoidAlgebra.single 0 (s k)
    exact AddMonoidAlgebra.mapRingHom_single _ _ _
  · intro m
    change laurentMap s.toAlgHom (cocharK e n (monomial e (Multiplicative.ofAdd m))) =
      cocharK e n (galTensor s (monomial e (Multiplicative.ofAdd m)))
    rw [← latticeAction_monomial, cocharK_monomial, cocharK_monomial, hn]
    change AddMonoidAlgebra.mapRingHom ℤ s.toRingHom (AddMonoidAlgebra.single (n m) 1) = _
    rw [AddMonoidAlgebra.mapRingHom_single, map_one]

private theorem descendCochar (s : K ≃ₐ[ℚ] K) (n : L d →+ ℤ)
    (hn : ∀ m, n (latticeAction e s m) = n m) :
    ∃ f : A →ₐ[ℚ] AddMonoidAlgebra (fixedScalars s) ℤ,
      (laurentMap (fixedScalars s).val).comp f =
        ((cocharK e n).toAlgHom.restrictScalars ℚ).comp Algebra.TensorProduct.includeRight := by
  let F := fixedScalars s
  let i := laurentMap F.val
  let g : A →ₐ[ℚ] AddMonoidAlgebra K ℤ :=
    ((cocharK e n).toAlgHom.restrictScalars ℚ).comp Algebra.TensorProduct.includeRight
  have hi : Function.Injective i := by
    intro x y h
    apply AddMonoidAlgebra.ext
    ext j
    simpa [i, laurentMap] using congrArg (fun z : AddMonoidAlgebra K ℤ => z.coeff j) h
  have hg (a : A) : g a ∈ i.range := by
    have h (j : ℤ) : s ((g a).coeff j) = (g a).coeff j := by
      have h' := AlgHom.congr_fun (cocharK_equivariant e s n hn) (1 ⊗ₜ[ℚ] a)
      have he : galTensor s (1 ⊗ₜ[ℚ] a) = 1 ⊗ₜ[ℚ] a := by simp
      change laurentMap s.toAlgHom (g a) = cocharK e n (galTensor s (1 ⊗ₜ[ℚ] a)) at h'
      rw [he] at h'
      simpa [laurentMap, g] using congrArg (fun z : AddMonoidAlgebra K ℤ => z.coeff j) h'
    refine ⟨AddMonoidAlgebra.ofCoeff (Finsupp.onFinset (g a).coeff.support
      (fun j => (⟨(g a).coeff j, h j⟩ : F)) ?_), ?_⟩
    · intro j hj
      exact Finsupp.mem_support_iff.mpr (fun hz => hj (Subtype.ext hz))
    · apply AddMonoidAlgebra.ext
      ext j
      simp [i, laurentMap]
  let q := AlgEquiv.ofInjective i hi
  refine ⟨q.symm.toAlgHom.comp (g.codRestrict i.range hg), ?_⟩
  apply AlgHom.ext
  intro a
  exact congrArg Subtype.val (q.apply_symm_apply ⟨g a, hg a⟩)

end Bridge
end TorusWork


open scoped TensorProduct BigOperators ComplexConjugate Classical
open Algebra Coalgebra TensorProduct WithConv
open OMA.S_mo_87665

namespace TorusWork

private noncomputable def postcompEquiv {F E : Type*} [Field F] [Algebra ℚ F]
    [Field E] [Algebra ℚ E] (s : E ≃ₐ[ℚ] E) :
    (F →ₐ[ℚ] E) ≃ (F →ₐ[ℚ] E) where
  toFun f := s.toAlgHom.comp f
  invFun f := s.symm.toAlgHom.comp f
  left_inv f := AlgHom.ext (fun x => s.symm_apply_apply (f x))
  right_inv f := AlgHom.ext (fun x => s.apply_symm_apply (f x))

private noncomputable abbrev conjEquiv : ℂ ≃ₐ[ℚ] ℂ :=
  { conjAlg with
    invFun := conjAlg
    left_inv := starRingEnd_self_apply
    right_inv := starRingEnd_self_apply }

private theorem exists_rational_of_fixed {A K : Type*} [CommRing A] [Algebra ℚ A]
    [Field K] [Algebra ℚ K] [FiniteDimensional ℚ K] [IsGalois ℚ K]
    (p : A →ₐ[ℚ] K) (hp : ∀ s : K ≃ₐ[ℚ] K, s.toAlgHom.comp p = p) :
    ∃ q : A →ₐ[ℚ] ℚ, (Algebra.ofId ℚ K).comp q = p := by
  let i := Algebra.ofId ℚ K
  have hr (a : A) : p a ∈ i.range :=
    (IsGalois.mem_range_algebraMap_iff_fixed (p a)).mpr
      (fun s => AlgHom.congr_fun (hp s) a)
  let e := AlgEquiv.ofInjective i i.injective
  refine ⟨e.symm.toAlgHom.comp (p.codRestrict i.range hr), ?_⟩
  exact AlgHom.ext (fun a => congrArg Subtype.val (e.apply_symm_apply ⟨p a, hr a⟩))

private noncomputable def embeddingEquiv {K : Type*} [Field K] [Algebra ℚ K]
    [FiniteDimensional ℚ K] [IsGalois ℚ K] (j : K →ₐ[ℚ] ℂ) (F : IntermediateField ℚ K) :
    (F →ₐ[ℚ] K) ≃ (F →ₐ[ℚ] ℂ) := by
  letI : Algebra K ℂ := j.toRingHom.toAlgebra
  letI : IsScalarTower ℚ K ℂ := IsScalarTower.of_algebraMap_eq (fun r => (j.commutes r).symm)
  apply Equiv.ofBijective (fun i : F →ₐ[ℚ] K => j.comp i)
  constructor
  · intro a b h
    exact AlgHom.ext (fun x => j.injective (AlgHom.congr_fun h x))
  · intro i
    obtain ⟨v, hv⟩ := IntermediateField.exists_algHom_of_splits
      (L := F) (K := ℂ) (fun x : K => ⟨Algebra.IsIntegral.isIntegral x, IsAlgClosed.splits _⟩) i
    let e := Normal.algHomEquivAut ℚ ℂ K
    refine ⟨(e v).toAlgHom.comp F.val, ?_⟩
    have h : j.comp (e v).toAlgHom = v := e.symm_apply_apply v
    exact (congrArg (fun g : K →ₐ[ℚ] ℂ => g.comp F.val) h).trans hv

private theorem numberFieldOfFinite {F : Type*} [Field F] [a : Algebra ℚ F]
    [FiniteDimensional ℚ F] : NumberField F := by
  have : CharZero F := Algebra.charZero_of_charZero ℚ F
  have h : a = DivisionRing.toRatAlgebra := Subsingleton.elim _ _
  have hf : @FiniteDimensional ℚ F _ _ (DivisionRing.toRatAlgebra.toModule) := by
    rw [← h]
    infer_instance
  exact @NumberField.mk F _ inferInstance hf

private theorem rationalComponentOfLaurent {A K : Type*}
    [CommRing A] [HopfAlgebra ℚ A] [IsCocomm ℚ A]
    [Field K] [Algebra ℚ K] [FiniteDimensional ℚ K] [IsGalois ℚ K]
    (j : K →ₐ[ℚ] ℂ) (F : IntermediateField ℚ K) [NumberField F]
    (f : A →ₐ[ℚ] AddMonoidAlgebra F ℤ)
    (hf : ∀ i : F →ₐ[ℚ] ℂ,
      toConv ((evalLaurent i 1 one_ne_zero).comp f) = (1 : WithConv (A →ₐ[ℚ] ℂ)))
    (hj : conjAlg.comp (j.comp F.val) = j.comp F.val)
    (hp : ∀ a : A, conj (((evalLaurent (j.comp F.val) (-1) (by norm_num)).comp f) a) =
      ((evalLaurent (j.comp F.val) (-1) (by norm_num)).comp f) a) :
    ∃ q : A →ₐ[ℚ] ℚ, ConnectedComponents.mk (toRealPoint q) =
      ConnectedComponents.mk (realify ((evalLaurent (j.comp F.val) (-1) (by norm_num)).comp f) hp) := by
  classical
  let i₀ := j.comp F.val
  obtain ⟨x, hx⟩ := archSignApprox i₀ hj
  have hx' (i : F →ₐ[ℚ] ℂ) : if i = i₀ then (i x).re < 0 else 0 < (i x).re := by
    by_cases h : i = i₀ <;> simpa [h] using hx i
  have hx₀ : x ≠ 0 := by
    intro h
    simpa [h] using hx i₀
  let pk (i : F →ₐ[ℚ] K) : WithConv (A →ₐ[ℚ] K) :=
    toConv ((evalLaurent i (i x) ((map_ne_zero i).mpr hx₀)).comp f)
  let : Fintype (F →ₐ[ℚ] K) := Fintype.ofFinite _
  let : Fintype (F →ₐ[ℚ] ℂ) := Fintype.ofFinite _
  let Pk : WithConv (A →ₐ[ℚ] K) := ∏ i, pk i
  have hk (s : K ≃ₐ[ℚ] K) : s.toAlgHom.comp Pk.ofConv = Pk.ofConv := by
    apply WithConv.toConv_injective
    change pushPoint s.toAlgHom Pk = Pk
    rw [show Pk = ∏ i, pk i from rfl, map_prod]
    apply Fintype.prod_equiv (postcompEquiv s)
    intro i
    change toConv (s.toAlgHom.comp ((evalLaurent i (i x) _).comp f)) = _
    rw [← AlgHom.comp_assoc, evalLaurent_natural]
    rfl
  obtain ⟨q, hq⟩ := exists_rational_of_fixed Pk.ofConv hk
  let I := Set.Icc (0 : ℝ) 1
  let t₀ : I := ⟨0, by simp [I]⟩
  let t₁ : I := ⟨1, by simp [I]⟩
  let sg (i : F →ₐ[ℚ] ℂ) : ℂ := if i = i₀ then -1 else 1
  let z (i : F →ₐ[ℚ] ℂ) (t : I) : ℂ := (1 - (t : ℝ) : ℂ) * i x + (t : ℝ) * sg i
  have hz (i : F →ₐ[ℚ] ℂ) (t : I) : z i t ≠ 0 := by
    intro h
    have hr := congrArg Complex.re h
    have ht₀ : 0 ≤ (t : ℝ) := t.2.1
    have ht₁ : (t : ℝ) ≤ 1 := t.2.2
    by_cases ht : (t : ℝ) = 1
    · by_cases hi : i = i₀ <;> norm_num [z, sg, hi, ht] at hr
    · have ht' : 0 < 1 - (t : ℝ) := sub_pos.mpr (lt_of_le_of_ne ht₁ ht)
      by_cases hi : i = i₀
      · have hneg : (i₀ x).re < 0 := by simpa using hx' i₀
        simp [z, sg, hi, Complex.mul_re] at hr
        nlinarith [mul_neg_of_pos_of_neg ht' hneg]
      · have hpos : 0 < (i x).re := by simpa [hi] using hx' i
        simp [z, sg, hi, Complex.mul_re] at hr
        nlinarith [mul_pos ht' hpos]
  let pc (i : F →ₐ[ℚ] ℂ) (t : I) : WithConv (A →ₐ[ℚ] ℂ) :=
    toConv ((evalLaurent i (z i t) (hz i t)).comp f)
  let P (t : I) : WithConv (A →ₐ[ℚ] ℂ) := ∏ i, pc i t
  have hP (t : I) (a : A) : conj (P t a) = P t a := by
    have h : pushPoint conjAlg (P t) = P t := by
      rw [show P t = ∏ i, pc i t from rfl, map_prod]
      apply Fintype.prod_equiv (postcompEquiv conjEquiv)
      intro i
      have hi : postcompEquiv conjEquiv i = i₀ ↔ i = i₀ := by
        have hfix : postcompEquiv conjEquiv i₀ = i₀ := hj
        exact ⟨fun h => (postcompEquiv conjEquiv).injective (h.trans hfix.symm),
          fun h => by rw [h]; exact hfix⟩
      have hzi : conjAlg (z i t) = z (postcompEquiv conjEquiv i) t := by
        change conj (z i t) = _
        have hsg : conj (sg i) = sg (postcompEquiv conjEquiv i) := by
          simp only [sg, hi]
          by_cases h : i = i₀ <;> simp [h]
        simp only [z, map_add, map_mul, map_sub, map_one, Complex.conj_ofReal, hsg]
        rfl
      change toConv (conjAlg.comp ((evalLaurent i (z i t) _).comp f)) = _
      rw [← AlgHom.comp_assoc, evalLaurent_natural]
      have hcomp : conjAlg.comp i = postcompEquiv conjEquiv i := rfl
      simp only [hcomp]
      unfold pc
      exact congrArg (fun g : AddMonoidAlgebra F ℤ →ₐ[ℚ] ℂ => toConv (g.comp f))
        (evalLaurent_congr_z _ _ _ hzi)
    exact congrArg (fun p : WithConv (A →ₐ[ℚ] ℂ) => p a) h
  have hcont : Continuous (fun t => realify (P t).ofConv (hP t)) := by
    apply realify_continuous
    intro a
    apply continuous_push_prod
    intro i b
    exact continuous_evalLaurent i (z i) (hz i) (by dsimp [z]; fun_prop) (f b)
  refine ⟨q, ?_⟩
  have hstart : realify (P t₀).ofConv (hP t₀) = toRealPoint q := by
    have h : pushPoint j Pk = P t₀ := by
      rw [show Pk = ∏ i, pk i from rfl, show P t₀ = ∏ i, pc i t₀ from rfl, map_prod]
      apply Fintype.prod_equiv (embeddingEquiv j F)
      intro i
      change toConv (j.comp ((evalLaurent i (i x) _).comp f)) = _
      rw [← AlgHom.comp_assoc, evalLaurent_natural]
      have hzi : z (j.comp i) t₀ = j (i x) := by simp [z, t₀]
      simp only [pc, show embeddingEquiv j F i = j.comp i from rfl, hzi]
    apply AlgHom.ext
    intro a
    change (P t₀ a).re = (Algebra.ofId ℚ ℝ) (q a)
    rw [← h]
    change (j (Pk a)).re = _
    rw [← AlgHom.congr_fun hq a]
    simp
  have hend : realify (P t₁).ofConv (hP t₁) =
      realify ((evalLaurent i₀ (-1) (by norm_num)).comp f) hp := by
    have h : P t₁ = pc i₀ t₁ := by
      apply Finset.prod_eq_single i₀
      · intro i _ hi
        have hzi : z i t₁ = 1 := by simp [z, sg, t₁, hi]
        simpa only [pc, hzi] using hf i
      · simp
    have hzi : z i₀ t₁ = -1 := by simp [z, sg, t₁]
    apply AlgHom.ext
    intro a
    change (P t₁ a).re = _
    rw [h]
    simp only [pc, hzi]
    rfl
  simpa only [hstart, hend] using
    component_of_family (fun t => realify (P t).ofConv (hP t)) hcont t₀ t₁

end TorusWork


open scoped TensorProduct BigOperators ComplexConjugate Classical
open Algebra Coalgebra TensorProduct WithConv
open OMA.S_mo_87665

namespace TorusWork

private theorem evalLaurent_map {F E D : Type*} [Field F] [Field E] [Field D]
    [Algebra ℚ F] [Algebra ℚ E] [Algebra ℚ D]
    (i : F →ₐ[ℚ] E) (j : E →ₐ[ℚ] D) (z : D) (hz : z ≠ 0) :
    (evalLaurent j z hz).comp (laurentMap i) = evalLaurent (j.comp i) z hz := by
  suffices h : ((evalLaurent j z hz).comp (laurentMap i)).toRingHom =
      (evalLaurent (j.comp i) z hz).toRingHom from
    AlgHom.ext (fun x => RingHom.congr_fun h x)
  apply AddMonoidAlgebra.ringHom_ext
  · intro a
    change evalLaurent j z hz (AddMonoidAlgebra.mapRingHom ℤ i.toRingHom
      (AddMonoidAlgebra.single 0 a)) = evalLaurent (j.comp i) z hz (AddMonoidAlgebra.single 0 a)
    rw [AddMonoidAlgebra.mapRingHom_single, evalLaurent_single, evalLaurent_single]
    rfl
  · intro m
    change evalLaurent j z hz (AddMonoidAlgebra.mapRingHom ℤ i.toRingHom
      (AddMonoidAlgebra.single m 1)) = evalLaurent (j.comp i) z hz (AddMonoidAlgebra.single m 1)
    simp only [AddMonoidAlgebra.mapRingHom_single, map_one, evalLaurent_single, one_mul]

section

variable {A K : Type*} [CommRing A] [HopfAlgebra ℚ A] [Field K] [Algebra ℚ K]
variable {d : ℕ} (e : (K ⊗[ℚ] A) ≃ₐc[K] AddMonoidAlgebra K (L d))

private theorem cochar_eval_one (n : L d →+ ℤ) :
    (evalLaurent (AlgHom.id ℚ K) 1 one_ne_zero).comp
        ((cocharK e n).toAlgHom.restrictScalars ℚ) =
      (Bialgebra.counitAlgHom K (K ⊗[ℚ] A)).restrictScalars ℚ := by
  apply splitHomExt e
  · intro k
    change evalLaurent (AlgHom.id ℚ K) 1 one_ne_zero
        ((cocharK e n).toAlgHom (algebraMap K _ k)) =
      Bialgebra.counitAlgHom K _ (algebraMap K _ k)
    rw [(cocharK e n).toAlgHom.commutes, (Bialgebra.counitAlgHom K _).commutes]
    change evalLaurent (AlgHom.id ℚ K) 1 one_ne_zero (AddMonoidAlgebra.single 0 k) = k
    rw [evalLaurent_single, zpow_zero, mul_one]
    rfl
  · intro m
    change evalLaurent (AlgHom.id ℚ K) 1 one_ne_zero
      (cocharK e n (monomial e (Multiplicative.ofAdd m))) =
      counit (R := K) (monomial e (Multiplicative.ofAdd m))
    have hm : IsGroupLikeElem K (monomial e (Multiplicative.ofAdd m)) :=
      (AddMonoidAlgebra.isGroupLikeElem_of m).map e.symm
    rw [cocharK_monomial, evalLaurent_single, hm.counit_eq_one]
    simp

private theorem cochar_eval_neg (j : K →ₐ[ℚ] ℂ) (n : L d →+ ℤ)
    (u : Multiplicative (L d) →* ℂ)
    (hu : ∀ m, u (Multiplicative.ofAdd m) = (-1 : ℂ) ^ n m) :
    splitEval e j u = (evalLaurent j (-1) (by norm_num)).comp
      ((cocharK e n).toAlgHom.restrictScalars ℚ) := by
  apply splitHomExt e
  · intro k
    rw [splitEval_scalar]
    change j k = evalLaurent j (-1) _ ((cocharK e n).toAlgHom (algebraMap K _ k))
    rw [(cocharK e n).toAlgHom.commutes]
    change j k = evalLaurent j (-1) _ (AddMonoidAlgebra.single 0 k)
    rw [evalLaurent_single, zpow_zero, mul_one]
  · intro m
    rw [splitEval_monomial, hu]
    change _ = evalLaurent j (-1) _ (cocharK e n (monomial e (Multiplicative.ofAdd m)))
    rw [cocharK_monomial, evalLaurent_single, map_one, one_mul]

private theorem splitEval_equivariant (j : K →ₐ[ℚ] ℂ) (s : K ≃ₐ[ℚ] K)
    (hs : Function.Involutive s) (hj : ∀ k, j (s k) = conj (j k))
    (u : Multiplicative (L d) →* ℂ)
    (hu : ∀ m, conj (u (Multiplicative.ofAdd (latticeAction e s m))) =
      u (Multiplicative.ofAdd m)) :
    conjAlg.comp (splitEval e j u) = (splitEval e j u).comp (galTensor s) := by
  apply splitHomExt e
  · intro k
    change conj (splitEval e j u (algebraMap K _ k)) =
      splitEval e j u (galTensor s (k ⊗ₜ[ℚ] (1 : A)))
    rw [show galTensor s (k ⊗ₜ[ℚ] (1 : A)) = algebraMap K _ (s k) by rfl,
      splitEval_scalar, splitEval_scalar, hj]
  · intro m
    change conj (splitEval e j u (monomial e (Multiplicative.ofAdd m))) =
      splitEval e j u (galTensor s (monomial e (Multiplicative.ofAdd m)))
    rw [← latticeAction_monomial, splitEval_monomial, splitEval_monomial]
    simpa only [latticeAction_involutive e s hs m] using hu (latticeAction e s m)

private theorem laurentDescend_one (s : K ≃ₐ[ℚ] K) (n : L d →+ ℤ)
    (f : A →ₐ[ℚ] AddMonoidAlgebra (fixedScalars s) ℤ)
    (hf : (laurentMap (fixedScalars s).val).comp f =
      ((cocharK e n).toAlgHom.restrictScalars ℚ).comp Algebra.TensorProduct.includeRight) :
    ∀ i : fixedScalars s →ₐ[ℚ] ℂ,
      toConv ((evalLaurent i 1 one_ne_zero).comp f) = (1 : WithConv (A →ₐ[ℚ] ℂ)) := by
  let F := fixedScalars s
  let v := F.val
  have h : (evalLaurent (AlgHom.id ℚ F) 1 one_ne_zero).comp f =
      (Algebra.ofId ℚ F).comp (Bialgebra.counitAlgHom ℚ A) := by
    apply AlgHom.ext
    intro a
    apply v.injective
    have he : v.comp (evalLaurent (AlgHom.id ℚ F) 1 one_ne_zero) =
        (evalLaurent (AlgHom.id ℚ K) 1 one_ne_zero).comp (laurentMap v) := by
      simp only [evalLaurent_natural, evalLaurent_map, map_one, AlgHom.comp_id, AlgHom.id_comp]
    change (v.comp (evalLaurent (AlgHom.id ℚ F) 1 one_ne_zero)) (f a) =
      algebraMap ℚ K ((Bialgebra.counitAlgHom ℚ A) a)
    rw [he]
    have h' := congrArg (fun g : A →ₐ[ℚ] AddMonoidAlgebra K ℤ =>
      (evalLaurent (AlgHom.id ℚ K) 1 one_ne_zero).comp g) hf
    conv at h' =>
      rhs
      rw [← AlgHom.comp_assoc, cochar_eval_one e n,
        Bialgebra.counitAlgHom_comp_includeRight]
    exact AlgHom.congr_fun h' a
  intro i
  have he : i.comp (evalLaurent (AlgHom.id ℚ F) 1 one_ne_zero) =
      evalLaurent i 1 one_ne_zero := by simp only [evalLaurent_natural, map_one, AlgHom.comp_id]
  apply WithConv.ofConv_injective
  apply AlgHom.ext
  intro a
  change evalLaurent i 1 one_ne_zero (f a) = algebraMap ℚ ℂ (counit (R := ℚ) a)
  rw [← AlgHom.congr_fun he]
  change i (((evalLaurent (AlgHom.id ℚ F) 1 one_ne_zero).comp f) a) = _
  rw [h]
  exact i.commutes _

end

end TorusWork

open TorusWork

theorem OMA.solution : type_of% @OMA.S_mo_87665.main := by
  classical
  intro A K _ _ _ _ _ _ _ d e C
  let : IsCocomm ℚ A := splitCocomm e
  let j : K →ₐ[ℚ] ℂ := IsAlgClosed.lift
  let : Algebra K ℂ := j.toRingHom.toAlgebra
  let : IsScalarTower ℚ K ℂ := IsScalarTower.of_algebraMap_eq (fun r => (j.commutes r).symm)
  let E := Normal.algHomEquivAut ℚ ℂ K
  let s : K ≃ₐ[ℚ] K := E (conjAlg.comp j)
  have hs (k : K) : j (s k) = conj (j k) := AlgHom.congr_fun (E.symm_apply_apply (conjAlg.comp j)) k
  have hss : Function.Involutive s := fun k => j.injective (by
    change j (s (s k)) = j k
    rw [hs, hs, starRingEnd_self_apply])
  let F := fixedScalars s
  have : NumberField F := numberFieldOfFinite
  have hj : conjAlg.comp (j.comp F.val) = j.comp F.val := by
    apply AlgHom.ext
    intro x
    change conj (j x.val) = j x.val
    rw [← hs, show s x.val = x.val from x.2]
  obtain ⟨p, rfl⟩ := ConnectedComponents.surjective_coe C
  let pC := Complex.ofRealHom.toRatAlgHom.comp p
  let t := Algebra.TensorProduct.lift j pC (fun _ _ => .all ..)
  have ht : conjAlg.comp t = t.comp (galTensor s) := by
    apply Algebra.TensorProduct.ext'
    intro k a
    change conj (t (k ⊗ₜ[ℚ] a)) = t (galTensor s (k ⊗ₜ[ℚ] a))
    simp [t, pC, hs, map_mul]
  let u := t.toMonoidHom.comp (monomial e)
  have hu (m : L d) :
      conj (u (Multiplicative.ofAdd (latticeAction e s m))) = u (Multiplicative.ofAdd m) := by
    change conj (t (monomial e (Multiplicative.ofAdd (latticeAction e s m)))) = _
    rw [latticeAction_monomial]
    exact (AlgHom.congr_fun ht _).trans (congrArg t (galTensor_involutive s hss _))
  obtain ⟨n, path, hn, h₀, h₁, he, hc⟩ := equivariantLogPath
    (latticeAction e s) (latticeAction_involutive e s hss) u hu
  let pc (r : ℝ) := (splitEval e j (path r)).comp (Algebra.TensorProduct.includeRight : A →ₐ[ℚ] _)
  have hpc (r : ℝ) (a : A) : conj (pc r a) = pc r a := by
    have h := AlgHom.congr_fun (splitEval_equivariant e j s hss hs (path r) (he r)) (1 ⊗ₜ[ℚ] a)
    have hs1 : galTensor s (1 ⊗ₜ[ℚ] a) = 1 ⊗ₜ[ℚ] a := by simp
    change conj (pc r a) = splitEval e j (path r) (galTensor s (1 ⊗ₜ[ℚ] a)) at h
    rw [hs1] at h
    exact h
  have hcont : Continuous (fun r => realify (pc r) (hpc r)) := by
    apply realify_continuous
    exact fun a => continuous_splitEval e j path hc (1 ⊗ₜ[ℚ] a)
  have hstart : realify (pc 0) (hpc 0) = p := by
    have h : splitEval e j u = t := by
      apply splitHomExt e
      · intro k
        rw [splitEval_scalar]
        change j k = t (k ⊗ₜ[ℚ] 1)
        simp [t]
      · intro m
        rw [splitEval_monomial]
        rfl
    apply AlgHom.ext
    intro a
    change (splitEval e j (path 0) (1 ⊗ₜ[ℚ] a)).re = p a
    rw [h₀, h]
    simp [t, pC]
  obtain ⟨f, hf⟩ := descendCochar e s n hn
  have hend : pc 1 = (evalLaurent (j.comp F.val) (-1) (by norm_num)).comp f := by
    dsimp [pc]
    rw [cochar_eval_neg e j n (path 1) h₁, AlgHom.comp_assoc, ← hf,
      ← AlgHom.comp_assoc, evalLaurent_map]
  have hp (a : A) : conj (((evalLaurent (j.comp F.val) (-1) (by norm_num)).comp f) a) =
      ((evalLaurent (j.comp F.val) (-1) (by norm_num)).comp f) a := by
    rw [← hend]
    exact hpc 1 a
  obtain ⟨q, hq⟩ := rationalComponentOfLaurent j F f (laurentDescend_one e s n f hf) hj hp
  have heq : realify (pc 1) (hpc 1) =
      realify ((evalLaurent (j.comp F.val) (-1) (by norm_num)).comp f) hp := by
    apply AlgHom.ext
    intro a
    exact congrArg Complex.re (AlgHom.congr_fun hend a)
  refine ⟨q, hq.trans ?_⟩
  simpa only [hstart, heq] using
    component_of_family (fun r => realify (pc r) (hpc r)) hcont 1 0
