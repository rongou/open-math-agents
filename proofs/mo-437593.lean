import OMAStatements.S_mo_437593
open OMA.S_mo_437593
open Filter Topology
open scoped TensorProduct
noncomputable section
namespace MO437593
noncomputable def germ {n : ℕ} (f : (Fin n → ℂ) → ℂ) (h : AnalyticAt ℂ f 0) :
    ↥(holomorphicGerms n) := ⟨Germ.ofFun f, f, h, rfl⟩

lemma coord_analytic {n : ℕ} (i : Fin n) (x : Fin n → ℂ) :
    AnalyticAt ℂ (fun z : Fin n → ℂ => z i) x :=
  (ContinuousLinearMap.proj i : (Fin n → ℂ) →L[ℂ] ℂ).analyticAt x

noncomputable def coord {n : ℕ} (i : Fin n) : ↥(holomorphicGerms n) :=
  germ (fun z => z i) (coord_analytic i 0)

noncomputable def expg {n : ℕ} (i : Fin n) : ↥(holomorphicGerms n) :=
  germ (fun z => Complex.exp (z i)) (coord_analytic i 0).cexp

lemma analytic_divided_exp : AnalyticAt ℂ (dslope Complex.exp 0) 0 := by
  rw [Complex.analyticAt_iff_eventually_differentiableAt]
  exact Eventually.of_forall fun z => ((Complex.differentiableOn_dslope (by simp : Set.univ ∈ 𝓝 (0 : ℂ))).2 Complex.differentiable_exp.differentiableOn).differentiableAt (by simp)

noncomputable def atOrigin (n : ℕ) : ↥(holomorphicGerms n) →+* ℂ where
  toFun g := g.val.liftOn (fun f => f 0) (fun _ _ h => h.self_of_nhds)
  map_zero' := rfl
  map_one' := rfl
  map_add' := by
    rintro ⟨_, f, hf, rfl⟩ ⟨_, g, hg, rfl⟩
    rfl
  map_mul' := by
    rintro ⟨_, f, hf, rfl⟩ ⟨_, g, hg, rfl⟩
    rfl

abbrev A := ↥(holomorphicGerms 1)
abbrev R := A ⊗[ℂ] A
abbrev S := ↥(holomorphicGerms (1 + 1))

noncomputable def delta (a : A) : R := a ⊗ₜ[ℂ] 1 - 1 ⊗ₜ[ℂ] a

lemma map_delta (f : (Fin 1 → ℂ) → ℂ) (h : AnalyticAt ℂ f 0) :
    tensorToGerms 1 1 (delta (germ f h)) =
      pullback (ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (Fin.castAdd 1 i)) (germ f h) -
      pullback (ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (Fin.natAdd 1 i)) (germ f h) := by
  simp [delta, tensorToGerms, Algebra.TensorProduct.lift_tmul]

noncomputable def expQuot : S :=
  germ (fun z => dslope Complex.exp 0 (z 0 - z 1) * Complex.exp (z 1))
    ((analytic_divided_exp.comp_of_eq ((coord_analytic 0 0).sub (coord_analytic 1 0)) (by simp)).mul
      (coord_analytic 1 0).cexp)

lemma map_delta_coord : tensorToGerms 1 1 (delta (coord 0)) =
    germ (fun z => z 0 - z 1) ((coord_analytic 0 0).sub (coord_analytic 1 0)) := by
  rw [coord, map_delta]
  rfl

lemma map_delta_exp : tensorToGerms 1 1 (delta (expg 0)) =
    germ (fun z => Complex.exp (z 0) - Complex.exp (z 1))
      ((coord_analytic 0 0).cexp.sub (coord_analytic 1 0).cexp) := by
  rw [expg, map_delta]
  rfl

lemma exp_div : tensorToGerms 1 1 (delta (expg 0)) =
    tensorToGerms 1 1 (delta (coord 0)) * expQuot := by
  rw [map_delta_coord, map_delta_exp]
  apply Subtype.ext
  apply Germ.coe_eq.mpr
  filter_upwards [] with z
  change Complex.exp (z 0) - Complex.exp (z 1) =
    (z 0 - z 1) * (dslope Complex.exp 0 (z 0 - z 1) * Complex.exp (z 1))
  by_cases h : z 0 = z 1
  · simp [h]
  rw [dslope_of_ne _ (sub_ne_zero.mpr h)]
  simp [slope_def_field, Complex.exp_zero, Complex.exp_sub, div_eq_mul_inv]
  field_simp [sub_ne_zero.mpr h, Complex.exp_ne_zero]
  <;> ring
open Polynomial

def line : ℂ →L[ℂ] (Fin 1 → ℂ) :=
  ContinuousLinearMap.pi fun _ => ContinuousLinearMap.id ℂ ℂ

lemma line_tendsto : Tendsto line (𝓝 0) (𝓝 0) := by
  simpa only [map_zero] using line.continuous.tendsto 0

lemma line_coord (z : Fin 1 → ℂ) : line (z 0) = z := by
  ext i
  fin_cases i
  rfl

instance : IsDomain A := by
  letI : Nontrivial A := ⟨⟨0, 1, fun h => zero_ne_one (congrArg (atOrigin 1) h)⟩⟩
  suffices NoZeroDivisors A from NoZeroDivisors.to_isDomain A
  constructor
  rintro ⟨_, f, hf, rfl⟩ ⟨_, g, hg, rfl⟩ h
  have hp : ∀ᶠ z : Fin 1 → ℂ in 𝓝 0, f z * g z = 0 :=
    Germ.coe_eq.mp (congrArg Subtype.val h)
  have fA : AnalyticAt ℂ (f ∘ line) 0 :=
    hf.comp_of_eq (line.analyticAt 0) line.map_zero
  have gA : AnalyticAt ℂ (g ∘ line) 0 :=
    hg.comp_of_eq (line.analyticAt 0) line.map_zero
  have liftZero (k : (Fin 1 → ℂ) → ℂ)
      (hk : ∀ᶠ z in 𝓝 (0 : ℂ), k (line z) = 0) :
      ∀ᶠ z in 𝓝 (0 : Fin 1 → ℂ), k z = 0 := by
    have ht : Tendsto (fun z : Fin 1 → ℂ => z 0) (𝓝 0) (𝓝 0) :=
      (continuous_apply 0).tendsto 0
    filter_upwards [ht.eventually hk] with z hz
    simpa only [line_coord] using hz
  rcases fA.eventually_eq_zero_or_eventually_ne_zero with h | h
  · exact Or.inl (Subtype.ext (Germ.coe_eq.mpr (liftZero f h)))
  rcases gA.eventually_eq_zero_or_eventually_ne_zero with h' | h'
  · exact Or.inr (Subtype.ext (Germ.coe_eq.mpr (liftZero g h')))
  exfalso
  have hz := (line_tendsto.eventually hp).filter_mono
    (nhdsWithin_le_nhds : 𝓝[≠] (0 : ℂ) ≤ 𝓝 0)
  have hh : ∀ᶠ z : ℂ in 𝓝[≠] 0, False := by
    filter_upwards [h, h', hz] with z h₁ h₂ h₃
    exact (mul_ne_zero h₁ h₂) h₃
  obtain ⟨_, hh'⟩ := Filter.Eventually.exists hh
  exact hh'

lemma polynomial_exp_injective (p : Polynomial (Polynomial ℂ))
    (h : ∀ z : ℂ, p.eval₂ (evalRingHom z) (Complex.exp z) = 0) : p = 0 := by
  have hr (z : ℂ) : p.IsRoot (C (Complex.exp z)) := by
    change p.eval (C (Complex.exp z)) = 0
    by_contra hn
    have hf := Polynomial.finite_setOfPred_isRoot hn
    let a : ℂ := 2 * (Real.pi : ℂ) * Complex.I
    have ha : a ≠ 0 := by
      exact mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero
    have hi : Function.Injective (fun n : ℤ => z + (n : ℂ) * a) := by
      intro i j hij
      exact_mod_cast (mul_right_cancel₀ ha (add_left_cancel hij))
    have hi' := Set.infinite_range_of_injective hi
    apply hi'.not_finite
    apply hf.subset
    rintro w ⟨n, rfl⟩
    change (p.eval (C (Complex.exp z))).eval (z + (n : ℂ) * a) = 0
    change evalRingHom (z + (n : ℂ) * a) (p.eval (C (Complex.exp z))) = 0
    rw [← Polynomial.eval₂_at_apply (evalRingHom _)]
    change p.eval₂ (evalRingHom _) (eval (z + (n : ℂ) * a) (C (Complex.exp z))) = 0
    rw [eval_C, ← h (z + (n : ℂ) * a), Complex.exp_add]
    simp [a, Complex.exp_int_mul_two_pi_mul_I]
  by_contra hp
  have hf := Polynomial.finite_setOfPred_isRoot hp
  have hi : Function.Injective (fun x : ℝ => (C (Complex.exp (x : ℂ)) : Polynomial ℂ)) := by
    intro x y he
    apply Real.exp_injective
    have he' := Polynomial.C_injective he
    rw [← Complex.ofReal_exp, ← Complex.ofReal_exp] at he'
    exact Complex.ofReal_injective he'
  apply (Set.infinite_range_of_injective hi).not_finite
  exact hf.subset (by rintro _ ⟨x, rfl⟩; exact hr x)

def evalCoord : Polynomial ℂ →+* A :=
  Polynomial.eval₂RingHom (algebraMap ℂ A) (coord 0)

def polyExp : Polynomial (Polynomial ℂ) →+* A :=
  Polynomial.eval₂RingHom evalCoord (expg 0)

lemma polyExp_apply (p : Polynomial (Polynomial ℂ)) :
    (polyExp p).val = Germ.ofFun (fun w : Fin 1 → ℂ =>
      p.eval₂ (evalRingHom (w 0)) (Complex.exp (w 0))) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add]
    change (polyExp p).val + (polyExp q).val = _
    rw [hp, hq]
    apply congrArg Germ.ofFun
    funext w
    exact (Polynomial.eval₂_add _ _).symm
  | monomial n p =>
    change (Polynomial.eval₂ evalCoord (expg 0) (monomial n p)).val = _
    rw [eval₂_monomial]
    change ((evalCoord p).val * (Germ.ofFun (fun w : Fin 1 → ℂ => Complex.exp (w 0))) ^ n) = _
    have h (p : Polynomial ℂ) : (evalCoord p).val =
        Germ.ofFun (fun w : Fin 1 → ℂ => p.eval (w 0)) := by
      induction p using Polynomial.induction_on' with
      | add p q hp hq =>
        rw [map_add]
        change (evalCoord p).val + (evalCoord q).val = _
        rw [hp, hq]
        apply congrArg Germ.ofFun
        funext w
        exact Polynomial.eval_add.symm
      | monomial j c =>
        change (Polynomial.eval₂ (algebraMap ℂ A) (coord 0) (monomial j c)).val = _
        rw [eval₂_monomial]
        change Germ.ofFun (fun _ : Fin 1 → ℂ => c) *
          (Germ.ofFun (fun w : Fin 1 → ℂ => w 0)) ^ j = _
        change (Germ.coeRingHom _) (fun _ : Fin 1 → ℂ => c) *
          ((Germ.coeRingHom _) (fun w : Fin 1 → ℂ => w 0)) ^ j = _
        rw [← map_pow (Germ.coeRingHom _), ← map_mul (Germ.coeRingHom _)]
        apply congrArg Germ.ofFun
        funext w
        simp
    rw [h]
    change (Germ.coeRingHom _) (fun w : Fin 1 → ℂ => p.eval (w 0)) *
      ((Germ.coeRingHom _) (fun w : Fin 1 → ℂ => Complex.exp (w 0))) ^ n = _
    rw [← map_pow (Germ.coeRingHom _), ← map_mul (Germ.coeRingHom _)]
    apply congrArg Germ.ofFun
    funext w
    simp

lemma polyExp_injective : Function.Injective polyExp := by
  apply (injective_iff_map_eq_zero _).2
  intro p hp
  apply polynomial_exp_injective
  have h := Germ.coe_eq.mp ((polyExp_apply p).symm.trans (congrArg Subtype.val hp))
  have hz : (fun z : ℂ => p.eval₂ (evalRingHom z) (Complex.exp z)) =ᶠ[𝓝 0] 0 :=
    line_tendsto.eventually h
  have han (z : ℂ) : AnalyticAt ℂ (fun z : ℂ => p.eval₂ (evalRingHom z) (Complex.exp z)) z := by
    clear hp h hz
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      convert hp.add hq using 1
      funext w
      exact eval₂_add _ _
    | monomial n p =>
      have hp : AnalyticAt ℂ (fun w : ℂ => p.eval w) z := by
        induction p using Polynomial.induction_on' with
        | add p q hp hq =>
          convert hp.add hq using 1
          funext w
          exact eval_add
        | monomial j c =>
          convert (analyticAt_const (v := c)).mul ((analyticAt_id (𝕜 := ℂ) (z := z)).pow j) using 1 <;> try rfl
          funext w
          simp [Pi.mul_apply, Pi.pow_apply]
      convert hp.mul ((analyticAt_id (𝕜 := ℂ) (z := z)).cexp.pow n) using 1 <;> try rfl
      funext w
      simp only [eval₂_monomial, Pi.mul_apply, Pi.pow_apply, Function.comp_apply, id_eq]
      rfl
  have he := (show AnalyticOnNhd ℂ _ Set.univ from fun z _ => han z).eqOn_of_preconnected_of_eventuallyEq
    (analyticOnNhd_const (v := (0 : ℂ))) isPreconnected_univ (Set.mem_univ 0) hz
  exact fun z => he (Set.mem_univ z)
lemma regular_delta {F K : Type} [Field F] [Field K] [Algebra F K] (e : K)
    (he : Transcendental F e) (z : K ⊗[F] K)
    (hz : (e ⊗ₜ[F] 1 - 1 ⊗ₜ[F] e) * z = 0) : z = 0 := by
  classical
  by_contra hn
  let b := Module.Basis.ofVectorSpace F K
  let E := TensorProduct.equivFinsuppOfBasisLeft (N := K) b
  have hex : ∃ i, E z i ≠ 0 := by
    by_contra! h
    apply hn
    apply E.injective
    ext i
    simpa using h i
  obtain ⟨i, hi⟩ := hex
  let T : (K ⊗[F] K) →ₗ[F] K := (Finsupp.lapply i).comp E.toLinearMap
  have hT (a b' : K) : T (a ⊗ₜ[F] b') = b.repr a i • b' := by
    simp [T, E, TensorProduct.equivFinsuppOfBasisLeft_apply_tmul]
  have hright (a : K) (w : K ⊗[F] K) : T ((1 ⊗ₜ[F] a) * w) = a * T w := by
    induction w using TensorProduct.induction_on with
    | zero => simp
    | tmul x y =>
      simp [Algebra.TensorProduct.tmul_mul_tmul, hT, Algebra.smul_def, mul_left_comm]
    | add x y hx hy => simp [mul_add, hx, hy]
  have hpower (n : ℕ) : ((e ^ n) ⊗ₜ[F] 1) * z = (1 ⊗ₜ[F] (e ^ n)) * z := by
    have hh := sub_eq_zero.mp (by simpa only [sub_mul] using hz)
    induction n with
    | zero => simp
    | succ n ih =>
      calc
        _ = (e ⊗ₜ[F] 1) * (((e ^ n) ⊗ₜ[F] 1) * z) := by
          rw [← mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, one_mul, pow_succ']
        _ = (1 ⊗ₜ[F] (e ^ n)) * ((e ⊗ₜ[F] 1) * z) := by rw [ih, mul_left_comm]
        _ = (1 ⊗ₜ[F] (e ^ (n + 1))) * z := by
          rw [hh, ← mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, one_mul, pow_succ]
  obtain ⟨s, hs⟩ := TensorProduct.exists_finset z
  let V := Submodule.span F (Prod.snd '' (↑s : Set (K × K)))
  letI : FiniteDimensional F V := FiniteDimensional.span_of_finite F (s.finite_toSet.image _)
  have hm (n : ℕ) : e ^ n * T z ∈ V := by
    rw [← hright, ← hpower, hs, Finset.mul_sum, map_sum]
    apply Submodule.sum_mem
    intro j hj
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, hT]
    exact V.smul_mem _ (Submodule.subset_span ⟨j, hj, rfl⟩)
  have hli : LinearIndependent F (fun n : ℕ => e ^ n) := by
    have hl := (Polynomial.basisMonomials F).linearIndependent.map'
      (Polynomial.aeval e).toLinearMap (LinearMap.ker_eq_bot.mpr (transcendental_iff_injective.mp he))
    convert hl using 1 <;> try rfl
    funext n
    simp [Function.comp_def, Polynomial.aeval_def, Polynomial.eval₂_monomial]
  have hi' : T z ≠ 0 := hi
  have hli' : LinearIndependent F (fun n : ℕ => (⟨e ^ n * T z, hm n⟩ : V)) := by
    apply LinearIndependent.of_comp V.subtype
    exact hli.map' (LinearMap.mulRight F (T z)) (LinearMap.ker_eq_bot.mpr
      (fun a b hab => mul_right_cancel₀ hi' hab))
  exact Finite.false (hli'.finite)
lemma flat_relation {B C : Type} [CommRing B] [CommRing C]
    (f : B →+* C) (hf : f.Flat) (g : C →+* ℂ) (u v : B) (q : C)
    (hq : f v = f u * q)
    (hr : ∀ a b : B, a * u + b * v = 0 → g (f b) = 0) : False := by
  letI : Algebra B C := f.toAlgebra
  letI : Module.Flat B C := RingHom.flat_algebraMap_iff.mp hf
  let L : B × B →ₗ[B] B :=
    (LinearMap.mulRight B u).comp (LinearMap.fst B B B) +
      (LinearMap.mulRight B v).comp (LinearMap.snd B B B)
  have he : Function.Exact L.ker.subtype L := LinearMap.exact_subtype_ker_map L
  let z : C ⊗[B] (B × B) := q ⊗ₜ[B] (-1, 0) + 1 ⊗ₜ[B] (0, 1)
  have hz : L.lTensor C z = 0 := by
    apply (TensorProduct.rid B C).injective
    simp [z, L, Algebra.smul_def, RingHom.algebraMap_toAlgebra, hq, mul_comm q]
  obtain ⟨w, hw⟩ := (Module.Flat.lTensor_exact C he z).mp hz
  let T : C ⊗[B] (B × B) →ₗ[B] C :=
    (TensorProduct.rid B C).toLinearMap.comp ((LinearMap.snd B B B).lTensor C)
  have hw0 : g (T (L.ker.subtype.lTensor C w)) = 0 := by
    clear hw
    induction w using TensorProduct.induction_on with
    | zero => simp
    | tmul c k =>
      have hk : k.val.1 * u + k.val.2 * v = 0 := k.property
      have hh := hr _ _ hk
      simp [T, Algebra.smul_def, RingHom.algebraMap_toAlgebra, hh]
    | add x y hx hy => simp [hx, hy]
  rw [hw] at hw0
  simpa [T, z] using hw0
lemma evalCoord_injective : Function.Injective evalCoord := by
  intro p q hp
  have hh : polyExp (Polynomial.C p) = polyExp (Polynomial.C q) := by
    simpa [polyExp, Polynomial.eval₂RingHom] using hp
  exact Polynomial.C_injective (polyExp_injective hh)

abbrev K := FractionRing A
abbrev F := FractionRing (Polynomial ℂ)

def fromP : Polynomial ℂ →+* K := (algebraMap A K).comp evalCoord

lemma fromP_injective : Function.Injective fromP :=
  (IsFractionRing.injective A K).comp evalCoord_injective

instance : Algebra F K := (IsFractionRing.lift fromP_injective : F →+* K).toAlgebra

lemma fractionMap (p : Polynomial ℂ) :
    algebraMap F K (algebraMap (Polynomial ℂ) F p) = fromP p :=
  IsFractionRing.lift_algebraMap fromP_injective p

instance : IsScalarTower ℂ F K := by
  apply IsScalarTower.of_algebraMap_eq'
  ext c
  change algebraMap ℂ K c = algebraMap F K (algebraMap (Polynomial ℂ) F (Polynomial.C c))
  rw [fractionMap]
  change algebraMap ℂ K c = algebraMap A K (evalCoord (Polynomial.C c))
  rw [show evalCoord (Polynomial.C c) = algebraMap ℂ A c from
    Polynomial.eval₂_C _ _, ← IsScalarTower.algebraMap_apply]

def incl : A →ₐ[ℂ] K := IsScalarTower.toAlgHom ℂ A K

lemma transcendental_exp : Transcendental F (incl (expg 0)) := by
  classical
  apply transcendental_iff_injective.mpr
  apply (injective_iff_map_eq_zero _).2
  intro p hp
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples
    (nonZeroDivisors (Polynomial ℂ)) p.support p.coeff
  have hex (i : ℕ) : ∃ c : Polynomial ℂ,
      algebraMap (Polynomial ℂ) F c = (d : Polynomial ℂ) • p.coeff i := by
    by_cases hi : i ∈ p.support
    · exact hd i hi
    · exact ⟨0, by simp [notMem_support_iff.mp hi]⟩
  choose c hc using hex
  let q : Polynomial (Polynomial ℂ) := ∑ i ∈ p.support, monomial i (c i)
  have hmap : q.map (algebraMap (Polynomial ℂ) F) = (d : Polynomial ℂ) • p := by
    ext i
    rw [coeff_map, coeff_smul]
    by_cases hi : i ∈ p.support
    · simp [q, finsetSum_coeff, coeff_monomial, hi, hc]
    · simp [q, finsetSum_coeff, coeff_monomial, hi, notMem_support_iff.mp hi]
  have hsmul : (d : Polynomial ℂ) • p =
      Polynomial.C (algebraMap (Polynomial ℂ) F d.val) * p := by
    ext i
    rw [coeff_smul, coeff_C_mul, Algebra.smul_def]
  have hq : aeval (incl (expg 0)) (q.map (algebraMap (Polynomial ℂ) F)) = 0 := by
    rw [hmap, hsmul]
    rw [map_mul, hp, mul_zero]
  rw [aeval_def, eval₂_map] at hq
  have hcomp : (algebraMap F K).comp (algebraMap (Polynomial ℂ) F) = fromP :=
    RingHom.ext fractionMap
  rw [hcomp] at hq
  have hzero : (algebraMap A K) (polyExp q) = 0 := by
    change (algebraMap A K) (eval₂ evalCoord (expg 0) q) = 0
    rw [Polynomial.hom_eval₂]
    exact hq
  have hq0 : q = 0 := polyExp_injective ((IsFractionRing.injective A K) (by simpa only [map_zero] using hzero))
  rw [hq0, Polynomial.map_zero] at hmap
  have hdn : algebraMap (Polynomial ℂ) F (d : Polynomial ℂ) ≠ 0 :=
    by simpa only [map_zero] using
      (IsFractionRing.injective (Polynomial ℂ) F).ne (nonZeroDivisors.ne_zero d.property)
  have hm : (Polynomial.C (algebraMap (Polynomial ℂ) F (d : Polynomial ℂ))) * p = 0 := hsmul.symm.trans hmap.symm
  exact (mul_eq_zero.mp hm).resolve_left (fun h => hdn (Polynomial.C_injective (h.trans Polynomial.C_0.symm)))

def toTensor : R →ₐ[ℂ] (K ⊗[F] K) :=
  Algebra.TensorProduct.lift
    ((Algebra.TensorProduct.includeLeft : K →ₐ[ℂ] K ⊗[F] K).comp incl)
    ((Algebra.TensorProduct.includeRight : K →ₐ[F] K ⊗[F] K).restrictScalars ℂ |>.comp incl)
    (fun _ _ => Commute.all _ _)

lemma toTensor_tmul (a b : A) : toTensor (a ⊗ₜ[ℂ] b) = incl a ⊗ₜ[F] incl b := by
  rw [toTensor, Algebra.TensorProduct.lift_tmul]
  change (incl a ⊗ₜ[F] 1) * (1 ⊗ₜ[F] incl b) = _
  simp [Algebra.TensorProduct.tmul_mul_tmul]

lemma toTensor_delta (a : A) : toTensor (delta a) = incl a ⊗ₜ[F] 1 - 1 ⊗ₜ[F] incl a := by
  simp [delta, toTensor_tmul]

lemma toTensor_coord : toTensor (delta (coord 0)) = 0 := by
  rw [toTensor_delta, sub_eq_zero]
  have h : algebraMap F K (algebraMap (Polynomial ℂ) F X) = incl (coord 0) := by
    rw [fractionMap]
    change algebraMap A K (eval₂ (algebraMap ℂ A) (coord 0) X) = _
    rw [eval₂_X]
    rfl
  rw [← h]
  simpa only [Algebra.smul_def, mul_one] using
    TensorProduct.smul_tmul (R := F) (algebraMap (Polynomial ℂ) F X) (1 : K) (1 : K)

def diag : R →ₐ[ℂ] A :=
  Algebra.TensorProduct.lift (AlgHom.id ℂ A) (AlgHom.id ℂ A) (fun _ _ => Commute.all _ _)

lemma diag_zero (r : R) (h : toTensor r = 0) : diag r = 0 := by
  let mulK : K ⊗[F] K →ₐ[F] K :=
    Algebra.TensorProduct.lift (AlgHom.id F K) (AlgHom.id F K) (fun _ _ => Commute.all _ _)
  have he : (mulK.restrictScalars ℂ).comp toTensor = incl.comp diag := by
    apply Algebra.TensorProduct.ext'
    intro a b
    change mulK (toTensor (a ⊗ₜ[ℂ] b)) = incl (diag (a ⊗ₜ[ℂ] b))
    simp [toTensor_tmul, mulK, diag, Algebra.TensorProduct.lift_tmul]
  apply IsFractionRing.injective A K
  rw [map_zero]
  change incl (diag r) = 0
  change (incl.comp diag) r = 0
  rw [← he]
  change mulK (toTensor r) = 0
  rw [h, map_zero]

def originAlg (n : ℕ) : ↥(holomorphicGerms n) →ₐ[ℂ] ℂ :=
  { atOrigin n with commutes' := fun _ => rfl }

lemma origin_tensor : (originAlg (1+1)).comp (tensorToGerms 1 1) = (originAlg 1).comp diag := by
  apply Algebra.TensorProduct.ext'
  rintro ⟨_, a, ha, rfl⟩ ⟨_, b, hb, rfl⟩
  simp only [AlgHom.comp_apply, diag, tensorToGerms, Algebra.TensorProduct.lift_tmul, AlgHom.id_apply, map_mul]
  rfl
end MO437593

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_437593.main) := by
  intro h
  open MO437593 in
  apply flat_relation (tensorToGerms 1 1).toRingHom (h 1 1) (atOrigin (1+1))
    (delta (coord 0)) (delta (expg 0)) expQuot exp_div
  intro a b hab
  have hh := congrArg MO437593.toTensor hab
  rw [map_add, map_mul, map_mul, MO437593.toTensor_coord, mul_zero, zero_add, map_zero] at hh
  have hb : MO437593.toTensor b = 0 := by
    rw [MO437593.toTensor_delta, mul_comm] at hh
    exact MO437593.regular_delta _ MO437593.transcendental_exp _ hh
  have hd := MO437593.diag_zero b hb
  have ho := DFunLike.congr_fun MO437593.origin_tensor b
  change MO437593.atOrigin (1+1) (tensorToGerms 1 1 b) = MO437593.atOrigin 1 (MO437593.diag b) at ho
  exact ho.trans (by rw [hd, map_zero])
