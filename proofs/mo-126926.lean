import OMAStatements.S_mo_126926

/-
Crux. For every natural number ell with ell.Prime, all additive commutative
groups A and B, and every surjective additive homomorphism f : A →+ B with
finite kernel, rationalTateMap ell f is a bijection from RationalTateModule ell A
to RationalTateModule ell B.
-/

open OMA.S_mo_126926 MeasureTheory
open scoped Classical TensorProduct Padic

section
variable (ell : ℕ) [Fact ell.Prime]
variable {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]

private theorem rationalTateMap_tmul (f : A →+ B) (a : ℚ_[ell]) (t : TateModule ell A) :
    rationalTateMap ell f (a ⊗ₜ t) = a ⊗ₜ f.comp t := rfl

private theorem rationalTateMap_comp (f : A →+ B) (g : B →+ C) :
    rationalTateMap ell (g.comp f) = (rationalTateMap ell g).comp (rationalTateMap ell f) := by
  apply TensorProduct.AlgebraTensorModule.ext
  intro a t
  rfl

private theorem rationalTateMap_nsmul (n : ℕ) :
    rationalTateMap ell (nsmulAddMonoidHom (α := A) n) =
      (n : ℚ_[ell]) • (LinearMap.id : RationalTateModule ell A →ₗ[ℚ_[ell]] _) := by
  apply TensorProduct.AlgebraTensorModule.ext
  intro a t
  rw [rationalTateMap_tmul]
  have ht : (nsmulAddMonoidHom (α := A) n).comp t = n • t := by
    apply AddMonoidHom.ext
    intro z
    rfl
  rw [ht]
  change a ⊗ₜ[ℤ_[ell]] (n • t) = (n : ℚ_[ell]) • (a ⊗ₜ[ℤ_[ell]] t)
  rw [Nat.cast_smul_eq_nsmul ℚ_[ell]]
  exact map_nsmul (TensorProduct.mk ℤ_[ell] ℚ_[ell] (TateModule ell A) a) n t

private theorem rationalTateMap_bijective (f : A →+ B) (hf : Function.Surjective f)
    [Finite f.ker] : Function.Bijective (rationalTateMap ell f) := by
  let n := Nat.card f.ker
  have hn : (n : ℚ_[ell]) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt Nat.card_pos)
  have hker : f.ker ≤ (nsmulAddMonoidHom (α := A) n).ker := by
    intro x hx
    change n • x = 0
    exact congrArg (fun y : f.ker => (y : A)) (card_nsmul_eq_zero' (x := ⟨x, hx⟩))
  -- Multiplication by the kernel order descends through f.
  let g : B →+ A := f.liftOfSurjective hf ⟨_, hker⟩
  have hgf : g.comp f = nsmulAddMonoidHom n := by
    exact f.liftOfRightInverse_comp _ _ _
  have hfg : f.comp g = nsmulAddMonoidHom n := by
    apply AddMonoidHom.ext
    intro b
    obtain ⟨a, rfl⟩ := hf b
    have ha : g (f a) = n • a := DFunLike.congr_fun hgf a
    change f (g (f a)) = n • f a
    rw [ha, map_nsmul]
  have hleft (x : RationalTateModule ell A) :
      rationalTateMap ell g (rationalTateMap ell f x) = (n : ℚ_[ell]) • x := by
    rw [← LinearMap.comp_apply, ← rationalTateMap_comp, hgf, rationalTateMap_nsmul]
    rfl
  have hright (y : RationalTateModule ell B) :
      rationalTateMap ell f (rationalTateMap ell g y) = (n : ℚ_[ell]) • y := by
    rw [← LinearMap.comp_apply, ← rationalTateMap_comp, hfg, rationalTateMap_nsmul]
    rfl
  -- The kernel order acts invertibly on both rational Tate modules.
  constructor
  · intro x y hxy
    apply smul_right_injective (RationalTateModule ell A) hn
    change (n : ℚ_[ell]) • x = (n : ℚ_[ell]) • y
    rw [← hleft x, ← hleft y, hxy]
  · intro y
    exact ⟨rationalTateMap ell g ((n : ℚ_[ell])⁻¹ • y), by
      rw [hright, smul_inv_smul₀ hn]⟩

end

private theorem fixedCodimension_congr
    {k V W G : Type*} [Field k] [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    (a : G → V →ₗ[k] V) (b : G → W →ₗ[k] W) (S : Set G)
    (e : V ≃ₗ[k] W) (he : ∀ (g : G) (x : V), e (a g x) = b g (e x)) :
    fixedCodimension a S = fixedCodimension b S := by
  unfold fixedCodimension
  refine (Submodule.Quotient.equiv _ _ e ?_).finrank_eq
  rw [Submodule.map_equiv_eq_comap_symm]
  ext y
  obtain ⟨x, rfl⟩ := e.surjective y
  simp only [Submodule.mem_comap, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
    Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero]
  exact forall_congr' fun g => by rw [← he g x, e.injective.eq_iff]

universe u

private theorem conductorExponent_eq_of_isogeny {K : Type u} [Field K] [NumberField K]
    {E E' : WeierstrassCurve K} (h : Isogeny E E')
    (p : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K)) :
    conductorExponent E p = conductorExponent E' p := by
  let F := p.adicCompletion K
  let L := AlgebraicClosure F
  obtain ⟨f, hf, hker, hcomm, -⟩ := h.points L
  letI : Finite f.ker := hker
  have hcodim (ell : ℕ) [Fact ell.Prime] (S : Set (L ≃ₐ[F] L)) :
      fixedCodimension
        (fun g : L ≃ₐ[F] L => rationalTateMap ell (pointAction E (g.restrictScalars K))) S =
      fixedCodimension
        (fun g : L ≃ₐ[F] L => rationalTateMap ell (pointAction E' (g.restrictScalars K))) S := by
    refine fixedCodimension_congr _ _ _ (LinearEquiv.ofBijective _ (rationalTateMap_bijective ell f hf)) ?_
    intro g x
    change rationalTateMap ell f (rationalTateMap ell (pointAction E (g.restrictScalars K)) x) =
      rationalTateMap ell (pointAction E' (g.restrictScalars K)) (rationalTateMap ell f x)
    rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← rationalTateMap_comp, ← rationalTateMap_comp]
    have hpoints : f.comp (pointAction E (g.restrictScalars K)) =
        (pointAction E' (g.restrictScalars K)).comp f :=
      AddMonoidHom.ext (hcomm (g.restrictScalars K))
    rw [hpoints]
  let R := p.adicCompletionIntegers K
  let ell := if ringChar (IsLocalRing.ResidueField R) = 2 then 3 else 2
  letI : Fact ell.Prime := ⟨by
    dsimp [ell]
    split
    · exact Nat.prime_three
    · exact Nat.prime_two⟩
  let codim (E₀ : WeierstrassCurve K) (w : ℝ) :=
    fixedCodimension
      (fun g : L ≃ₐ[F] L => rationalTateMap ell (pointAction E₀ (g.restrictScalars K)))
      (upperRamification R (F := F) w)
  have hlocal : codim E = codim E' := funext fun w => hcodim ell _
  exact congrArg (fun c : ℝ → ℕ => ⌊(c 0 : ℝ) + ∫ w in Set.Ioi 0, (c w : ℝ)⌋₊) hlocal

theorem OMA.solution : type_of% @OMA.S_mo_126926.main := by
  intro K _ _ E E' _ _ h
  unfold OMA.S_mo_126926.conductor
  congr 1
  funext p
  rw [conductorExponent_eq_of_isogeny h p]
