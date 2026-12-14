import OMAStatements.S_mo_509040

/-
Crux. For every algebraically closed field F of characteristic zero, every
algebraically independent family t : ℤ → F over ℚ such that F is algebraic over
ℚ(t_i : i ∈ ℤ), and every field automorphism σ of F such that
σ(t_i) = t_(i+1) for every i ∈ ℤ, the projective semilinear permutation g of
the projective line given by [x:y] ↦ [t_0 * σ(x) + σ(y) : σ(x)] satisfies
g^n(p) ≠ p for every positive integer n and every projective point p.
-/

open OMA.S_mo_509040
open scoped Pointwise IntermediateField.algebraAdjoinAdjoin

noncomputable section

private def step {F : Type*} [Field F] (t : F) : (F × F) ≃ₗ[F] (F × F) where
  toFun p := (t * p.1 + p.2, p.1)
  invFun p := (p.2, p.1 - t * p.2)
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp
  map_add' x y := by ext <;> simp [mul_add] <;> ring
  map_smul' c x := by ext <;> simp [smul_eq_mul] <;> ring

private def chain {F : Type*} [Field F] (t : ℕ → F) (l : ℕ) :
    ℕ → (F × F) ≃ₗ[F] (F × F)
  | 0 => LinearEquiv.refl F _
  | n + 1 => (chain t (l + 1) n).trans (step (t l))

private theorem chain_split {F : Type*} [Field F] (t : ℕ → F)
    (l a b : ℕ) (p : F × F) :
    chain t l (a + b) p = chain t l a (chain t (l + a) b p) := by
  induction a generalizing l with
  | zero => simp [chain]
  | succ a ih =>
    rw [Nat.succ_add]
    simp only [chain, LinearEquiv.trans_apply]
    rw [ih]
    rw [show l + 1 + a = l + (a + 1) by omega]

private def InField {F : Type*} [Field F] (E : Subfield F) (p : F × F) : Prop :=
  p.1 ∈ E ∧ p.2 ∈ E

private theorem chain_mem {F : Type*} [Field F] (t : ℕ → F) (E : Subfield F)
    (l n : ℕ) (h : ∀ i, l ≤ i → i < l + n → t i ∈ E) {p : F × F}
    (hp : InField E p) : InField E (chain t l n p) := by
  induction n generalizing l with
  | zero => exact hp
  | succ n ih =>
    have h' := ih (l + 1) (fun i hi hj => h i (by omega) (by omega))
    have hl := h l le_rfl (by omega)
    exact ⟨E.add_mem (E.mul_mem hl h'.1) h'.2, h'.1⟩

private theorem chain_inv_mem {F : Type*} [Field F] (t : ℕ → F) (E : Subfield F)
    (l n : ℕ) (h : ∀ i, l ≤ i → i < l + n → t i ∈ E) {p : F × F}
    (hp : InField E p) : InField E ((chain t l n).symm p) := by
  induction n generalizing l p with
  | zero => exact hp
  | succ n ih =>
    have hl := h l le_rfl (by omega)
    exact ih (l + 1) (fun i hi hj => h i (by omega) (by omega))
      ⟨hp.2, E.sub_mem hp.1 (E.mul_mem hl hp.2)⟩

private theorem two_steps {F : Type*} [Field F] {E D : Subfield F}
    (hED : E ≤ D) {a b c : F} (ha : a ∉ D) (hb : b ∉ E) (hbD : b ∈ D)
    {x y : F × F} (hx : InField E x) (hy : InField E y) (hn : x ≠ 0) :
    step a (step b x) ≠ c • y := by
  intro he
  have hz : b * x.1 + x.2 ≠ 0 := by
    intro hz
    by_cases h : x.1 = 0
    · have h₂ : x.2 = 0 := by simpa [h] using hz
      exact hn (Prod.ext h h₂)
    · apply hb
      have hh : b = -x.2 / x.1 := by
        apply (eq_div_iff h).2
        linear_combination hz
      rw [hh]
      exact E.div_mem (E.neg_mem hx.2) hx.1
  have h₁ : a * (b * x.1 + x.2) + x.1 = c * y.1 := congrArg Prod.fst he
  have h₂ : b * x.1 + x.2 = c * y.2 := congrArg Prod.snd he
  have hy₂ : y.2 ≠ 0 := by
    intro h
    apply hz
    simpa [h] using h₂
  have ha' : a = y.1 / y.2 - x.1 / (b * x.1 + x.2) := by
    have hc : c ≠ 0 := by
      intro h
      apply hz
      simpa [h] using h₂
    calc
      a = (a * (b * x.1 + x.2) + x.1) / (b * x.1 + x.2) -
          x.1 / (b * x.1 + x.2) := by
        rw [← sub_div, add_sub_cancel_right, mul_div_cancel_right₀ _ hz]
      _ = _ := by rw [h₁, h₂, mul_div_mul_left _ _ hc]
  apply ha
  rw [ha']
  exact D.sub_mem (D.div_mem (hED hy.1) (hED hy.2))
    (D.div_mem (hED hx.1) (D.add_mem (D.mul_mem hbD (hED hx.1)) (hED hx.2)))

private def variablesField {F : Type*} [Field F] [CharZero F]
    (t : ℤ → F) (s : Set ℤ) : IntermediateField ℚ F :=
  IntermediateField.adjoin ℚ (t '' s)

private theorem variable_mem {F : Type*} [Field F] [CharZero F]
    {t : ℤ → F} {s : Set ℤ} {i : ℤ} (hi : i ∈ s) : t i ∈ variablesField t s :=
  IntermediateField.subset_adjoin ℚ _ ⟨i, hi, rfl⟩

private theorem variables_mono {F : Type*} [Field F] [CharZero F]
    (t : ℤ → F) {s r : Set ℤ} (h : s ⊆ r) : variablesField t s ≤ variablesField t r :=
  IntermediateField.adjoin.mono ℚ _ _ (Set.image_mono h)

private def interval (B : ℕ) : Set ℤ := Set.Icc (-(B : ℤ)) (B : ℤ)

private theorem interval_mono : Monotone interval := by
  intro a b hab i hi
  obtain ⟨hl, hr⟩ := hi
  exact ⟨by omega, by omega⟩

private theorem algebraic_support {F : Type*} [Field F] [CharZero F] (t : ℤ → F)
    (x : F) (hx : IsAlgebraic (IntermediateField.adjoin ℚ (Set.range t)) x) :
    ∃ B : ℕ, IsAlgebraic (variablesField t (interval B)) x := by
  classical
  let A := IntermediateField.adjoin ℚ (Set.range t)
  let Aₙ := fun n => variablesField t (interval n)
  have hm : Monotone Aₙ := fun _ _ h => variables_mono t (interval_mono h)
  have hun : Set.range t = ⋃ n, t '' interval n := by
    ext y
    simp only [Set.mem_range, Set.mem_iUnion, Set.mem_image]
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨i.natAbs, i, ⟨by omega, by omega⟩, rfl⟩
    · rintro ⟨_, i, _, rfl⟩
      exact ⟨i, rfl⟩
  have hsup : A = ⨆ n, Aₙ n := by
    change IntermediateField.adjoin ℚ (Set.range t) = _
    rw [hun, IntermediateField.adjoin_iUnion]
    rfl
  have hcoeff (a : A) : ∃ n, (a : F) ∈ Aₙ n := by
    have h := a.property
    change (a : F) ∈ A at h
    have h' : (a : F) ∈ (⨆ n, Aₙ n : IntermediateField ℚ F) :=
      (show ∀ y : F, y ∈ A → y ∈ (⨆ n, Aₙ n : IntermediateField ℚ F) by rw [hsup]; exact fun _ h => h) _ h
    change (a : F) ∈ ((⨆ n, Aₙ n : IntermediateField ℚ F) : Set F) at h'
    rwa [IntermediateField.coe_iSup_of_directed hm.directed_le, Set.mem_iUnion] at h'
  obtain ⟨p, hp, hpx⟩ := hx
  let b : ℕ → ℕ := fun i => (hcoeff (p.coeff i)).choose
  let B := p.support.sup b
  let f : Aₙ B →+* A := (IntermediateField.inclusion
    (show Aₙ B ≤ A from hsup ▸ le_iSup Aₙ B)).toRingHom
  have hl : p ∈ Polynomial.lifts f := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro i
    by_cases hi : i ∈ p.support
    · have hBi : b i ≤ B := Finset.le_sup (f := b) hi
      exact ⟨⟨_, hm hBi (hcoeff (p.coeff i)).choose_spec⟩, Subtype.ext rfl⟩
    · exact ⟨0, by simp [Polynomial.notMem_support_iff.mp hi]⟩
  obtain ⟨q, hq⟩ := (Polynomial.mem_lifts p).mp hl
  refine ⟨B, q, fun h => hp (by simp [← hq, h]), ?_⟩
  rw [Polynomial.aeval_eq_aeval_map (φ := f) rfl, hq]
  exact hpx

private theorem algebraic_transport {F : Type*} [Field F] [CharZero F]
    {t : ℤ → F} {s r : Set ℤ} (σ : F ≃+* F)
    (h : ∀ i ∈ s, σ (t i) ∈ variablesField t r)
    {x : F} (hx : IsAlgebraic (variablesField t s) x) :
    IsAlgebraic (variablesField t r) (σ x) := by
  let σ' := σ.toRatAlgEquiv.toAlgHom
  have hf : variablesField t s ≤ (variablesField t r).comap σ' := by
    apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨i, hi, rfl⟩
    exact h i hi
  let f : variablesField t s →+* variablesField t r :=
    (σ.toRingHom.comp (algebraMap (variablesField t s) F)).codRestrict _
      (fun a => hf a.property)
  exact hx.ringHom_of_comp_eq f σ.toRingHom
    (fun a b h => Subtype.ext (σ.injective (congrArg Subtype.val h))) rfl

private def relativeField {F : Type*} [Field F] [CharZero F]
    (t : ℤ → F) (s : Set ℤ) : Subfield F :=
  (algebraicClosure (variablesField t s) F).toSubfield

private theorem relative_mono {F : Type*} [Field F] [CharZero F] (t : ℤ → F)
    {s r : Set ℤ} (h : s ⊆ r) : relativeField t s ≤ relativeField t r := by
  intro x hx
  apply mem_algebraicClosure_iff.mpr
  exact (mem_algebraicClosure_iff.mp hx).tower_top_of_subalgebra_le (variables_mono t h)

private theorem relative_mem {F : Type*} [Field F] [CharZero F]
    {t : ℤ → F} {s : Set ℤ} {i : ℤ} (hi : i ∈ s) : t i ∈ relativeField t s :=
  mem_algebraicClosure_iff.mpr (isAlgebraic_algebraMap (⟨_, variable_mem hi⟩ : variablesField t s))

private theorem relative_notMem {F : Type*} [Field F] [CharZero F]
    {t : ℤ → F} (ht : AlgebraicIndependent ℚ t)
    {s : Set ℤ} {i : ℤ} (hi : i ∉ s) : t i ∉ relativeField t s := by
  intro h
  have h' : IsAlgebraic (IntermediateField.adjoin ℚ (t '' s)) (t i) :=
    mem_algebraicClosure_iff.mp h
  exact ht.transcendental_adjoin hi (h'.restrictScalars (Algebra.adjoin ℚ (t '' s)))

private def projectivePerm {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (σ : F ≃+* F) (f : V →ₛₗ[σ.toRingHom] V) (hf : Function.Bijective f) :
    Equiv.Perm (Projectivization F V) := by
  letI : RingHomInvPair σ.toRingHom σ.symm.toRingHom := RingHomInvPair.of_ringEquiv σ
  refine Equiv.ofBijective (Projectivization.map f hf.injective) ⟨
    Projectivization.map_injective (τ := σ.symm.toRingHom) f hf.injective, ?_⟩
  intro p
  obtain ⟨v, hv⟩ := hf.surjective p.rep
  have hv' : v ≠ 0 := by
    intro h
    rw [h, map_zero] at hv
    exact p.rep_nonzero hv.symm
  refine ⟨Projectivization.mk F v hv', ?_⟩
  rw [Projectivization.map_mk]
  calc
    _ = Projectivization.mk F p.rep p.rep_nonzero :=
      (Projectivization.mk_eq_mk_iff' F _ _ _ _).2 ⟨1, by simpa only [one_smul] using hv.symm⟩
    _ = p := p.mk_rep

private theorem iterate_ne_zero {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    {σ : F ≃+* F} {f : V →ₛₗ[σ.toRingHom] V} (hf : Function.Injective f)
    (n : ℕ) {v : V} (hv : v ≠ 0) : f^[n] v ≠ 0 := by
  intro h
  exact hv ((hf.iterate n) (h.trans (Function.iterate_fixed (map_zero f) n).symm))

private theorem projectivePerm_iterate {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (σ : F ≃+* F) (f : V →ₛₗ[σ.toRingHom] V) (hf : Function.Bijective f)
    (n : ℕ) (v : V) (hv : v ≠ 0) :
    (projectivePerm σ f hf ^ n) (Projectivization.mk F v hv) =
      Projectivization.mk F (f^[n] v) (iterate_ne_zero hf.injective n hv) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih]
    simp only [Function.iterate_succ_apply']
    exact Projectivization.map_mk f hf.injective _ _

private def shiftCoords {F : Type*} [Field F] (σ : F ≃+* F) :
    (Fin 2 → F) →ₛₗ[σ.toRingHom] (Fin 2 → F) where
  toFun p i := σ (p i)
  map_add' p q := by ext i; exact map_add σ (p i) (q i)
  map_smul' a p := by ext i; exact map_mul σ a (p i)

private theorem shiftCoords_bijective {F : Type*} [Field F] (σ : F ≃+* F) :
    Function.Bijective (shiftCoords σ) :=
  ⟨fun p q h => funext fun i => σ.injective (congrFun h i),
    fun p => ⟨fun i => σ.symm (p i), funext fun i => σ.apply_symm_apply (p i)⟩⟩

private def coordinates (F : Type*) [Field F] : (Fin 2 → F) ≃ₗ[F] F × F :=
  LinearEquiv.finTwoArrow F F

private def twistStep {F : Type*} [Field F] (a : F) (σ : F ≃+* F) :
    (Fin 2 → F) →ₛₗ[σ.toRingHom] (Fin 2 → F) :=
  ((coordinates F).trans ((step a).trans (coordinates F).symm)).toLinearMap.comp (shiftCoords σ)

private theorem twistStep_bijective {F : Type*} [Field F] (a : F) (σ : F ≃+* F) :
    Function.Bijective (twistStep a σ) :=
  ((coordinates F).trans ((step a).trans (coordinates F).symm)).bijective.comp
    (shiftCoords_bijective σ)

private def shiftPair {F : Type*} [Field F] (σ : F ≃+* F) (p : F × F) : F × F :=
  (σ p.1, σ p.2)

private theorem shift_chain {F : Type*} [Field F] (σ : F ≃+* F) (t : ℤ → F)
    (ht : ∀ i, σ (t i) = t (i + 1)) (l n : ℕ) (p : F × F) :
    shiftPair σ (chain (fun i => t i) l n p) =
      chain (fun i => t i) (l + 1) n (shiftPair σ p) := by
  induction n generalizing l with
  | zero => rfl
  | succ n ih =>
    simp only [chain, LinearEquiv.trans_apply]
    have hs (x : F × F) : shiftPair σ (step (t l) x) =
        step (t (l + 1)) (shiftPair σ x) := by
      apply Prod.ext
      · change σ (t l * x.1 + x.2) = t (l + 1) * σ x.1 + σ x.2
        rw [map_add, map_mul, ht]
      · rfl
    rw [hs, ih]
    norm_cast

private theorem twist_iterate {F : Type*} [Field F] (σ : F ≃+* F) (t : ℤ → F)
    (ht : ∀ i, σ (t i) = t (i + 1)) (n : ℕ) (p : Fin 2 → F) :
    coordinates F ((twistStep (t 0) σ)^[n] p) =
      chain (fun i => t i) 0 n (shiftPair (σ ^ n) (coordinates F p)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    have hs (x : Fin 2 → F) :
        coordinates F (twistStep (t 0) σ x) =
          step (t 0) (shiftPair σ (coordinates F x)) := by
      exact (coordinates F).apply_symm_apply _
    rw [hs, ih, shift_chain σ t ht]
    simp only [chain, LinearEquiv.trans_apply, pow_succ']
    rfl

private theorem shift_variable_pow {F : Type*} [Field F] (σ : F ≃+* F) (t : ℤ → F)
    (ht : ∀ i, σ (t i) = t (i + 1)) (n : ℕ) (i : ℤ) :
    (σ ^ n) (t i) = t (i + n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', RingAut.mul_apply, ih, ht]
    push_cast
    rw [add_assoc]

private theorem twist_no_period {F : Type*} [Field F] [CharZero F] (σ : F ≃+* F) (t : ℤ → F)
    (ht : ∀ i, σ (t i) = t (i + 1)) (hind : AlgebraicIndependent ℚ t)
    (halg : Algebra.IsAlgebraic (IntermediateField.adjoin ℚ (Set.range t)) F)
    (n : ℕ) (hn : 0 < n) (p : ProjectivePoints F 1) :
    (projectivePerm σ (twistStep (t 0) σ) (twistStep_bijective _ _) ^ n) p ≠ p := by
  intro he
  let g := projectivePerm σ (twistStep (t 0) σ) (twistStep_bijective _ _)
  let v := coordinates F p.rep
  obtain ⟨B₁, hB₁⟩ := algebraic_support t v.1 (halg.isAlgebraic _)
  obtain ⟨B₂, hB₂⟩ := algebraic_support t v.2 (halg.isAlgebraic _)
  let j := max B₁ B₂ + 1
  let N := n * (2 * j + 2)
  have hN : 2 * j + 2 ≤ N := Nat.le_mul_of_pos_left _ hn
  let S : Set ℤ := {i | i ≠ j ∧ i ≠ (j : ℤ) + 1}
  let R : Set ℤ := {i | i ≠ j}
  let E := relativeField t S
  let D := relativeField t R
  have hED : E ≤ D := relative_mono t (fun _ h => h.1)
  have hsupport (B : ℕ) (hB : B < j) : interval B ⊆ S := by
    intro i hi
    obtain ⟨hl, hr⟩ := hi
    exact ⟨by omega, by omega⟩
  have hv : InField E v := ⟨
    relative_mono t (hsupport B₁ (by dsimp [j]; omega)) (mem_algebraicClosure_iff.mpr hB₁),
    relative_mono t (hsupport B₂ (by dsimp [j]; omega)) (mem_algebraicClosure_iff.mpr hB₂)⟩
  let w := shiftPair (σ ^ N) v
  have hshift (B : ℕ) (hB : B < j) (x : F)
      (hx : IsAlgebraic (variablesField t (interval B)) x) : (σ ^ N) x ∈ E := by
    apply mem_algebraicClosure_iff.mpr
    apply algebraic_transport (σ ^ N) _ hx
    intro i hi
    rw [shift_variable_pow σ t ht]
    apply variable_mem
    obtain ⟨hl, hr⟩ := hi
    exact ⟨by omega, by omega⟩
  have hw : InField E w :=
    ⟨hshift B₁ (by dsimp [j]; omega) _ hB₁, hshift B₂ (by dsimp [j]; omega) _ hB₂⟩
  have hw₀ : w ≠ 0 := by
    intro hz
    apply p.rep_nonzero
    apply (coordinates F).injective
    rw [map_zero]
    apply Prod.ext
    · apply (σ ^ N).injective
      change w.1 = (σ ^ N) 0
      rw [map_zero]
      exact congrArg Prod.fst hz
    · apply (σ ^ N).injective
      change w.2 = (σ ^ N) 0
      rw [map_zero]
      exact congrArg Prod.snd hz
  have hpN : (g ^ N) p = p := (show Function.IsPeriodicPt g n p from he).mul_const _
  have hpN' : (g ^ N) (Projectivization.mk F p.rep p.rep_nonzero) =
      Projectivization.mk F p.rep p.rep_nonzero := by
    simpa only [Projectivization.mk_rep] using hpN
  change (projectivePerm σ (twistStep (t 0) σ) (twistStep_bijective _ _) ^ N) _ = _ at hpN'
  rw [projectivePerm_iterate] at hpN'
  obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' F _ _ _ _).mp hpN'
  have hchain : chain (fun i => t i) 0 N w = c • v := by
    have h := congrArg (coordinates F) hc
    simpa only [twist_iterate σ t ht, map_smul, v, w] using h.symm
  let tail := N - (j + 2)
  let u := chain (fun i => t i) (j + 2) tail w
  let z := (chain (fun i => t i) 0 j).symm v
  have hu : InField E u := chain_mem _ E _ _ (fun _ hi _ =>
    relative_mem (show _ ∈ S from ⟨by omega, by omega⟩)) hw
  have hz : InField E z := chain_inv_mem _ E _ _ (fun _ _ hi =>
    relative_mem (show _ ∈ S from ⟨by omega, by omega⟩)) hv
  have hu₀ : u ≠ 0 := by
    intro h
    apply hw₀
    exact (chain (fun i => t i) (j + 2) tail).injective (h.trans (map_zero _).symm)
  have hh : step (t j) (step (t ((j : ℤ) + 1)) u) = c • z := by
    have hsplit : N = j + (2 + tail) := by dsimp [tail]; omega
    rw [hsplit, chain_split, Nat.zero_add, chain_split (a := 2)] at hchain
    have h := congrArg (chain (fun i => t i) 0 j).symm hchain
    simpa [u, z, chain, Nat.cast_add] using h
  exact two_steps hED (relative_notMem hind (s := R) (by simp [R]))
    (relative_notMem hind (s := S) (by simp [S]))
    (relative_mem (s := R) (by simp [R])) hu hz hu₀ hh

private def semiComp {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (σ τ : F ≃+* F) (f : V →ₛₗ[σ.toRingHom] V) (e : V →ₛₗ[τ.toRingHom] V) :
    V →ₛₗ[(σ * τ).toRingHom] V := by
  letI : RingHomCompTriple τ.toRingHom σ.toRingHom (σ * τ).toRingHom := ⟨rfl⟩
  exact f.comp e

private theorem projectivePerm_mul {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (σ τ : F ≃+* F) (f : V →ₛₗ[σ.toRingHom] V) (e : V →ₛₗ[τ.toRingHom] V)
    (hf : Function.Bijective f) (he : Function.Bijective e) :
    projectivePerm (σ * τ) (semiComp σ τ f e) (hf.comp he) =
      projectivePerm σ f hf * projectivePerm τ e he := by
  ext p
  induction p using Projectivization.ind with
  | h v hv => rfl

private def semiEquiv {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (σ : F ≃+* F) (f : V →ₛₗ[σ.toRingHom] V) (hf : Function.Bijective f) :
    @LinearEquiv F F _ _ σ.toRingHom σ.symm.toRingHom
      (RingHomInvPair.of_ringEquiv σ) (RingHomInvPair.of_ringEquiv σ.symm) V V _ _ _ _ := by
  letI h : RingHomInvPair σ.toRingHom σ.symm.toRingHom := RingHomInvPair.of_ringEquiv σ
  letI h' : RingHomInvPair σ.symm.toRingHom σ.toRingHom := RingHomInvPair.of_ringEquiv σ.symm
  exact LinearEquiv.ofBijective f hf

private def semiInv {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (σ : F ≃+* F) (f : V →ₛₗ[σ.toRingHom] V) (hf : Function.Bijective f) :
    V →ₛₗ[σ.symm.toRingHom] V := by
  letI h : RingHomInvPair σ.toRingHom σ.symm.toRingHom := RingHomInvPair.of_ringEquiv σ
  letI h' : RingHomInvPair σ.symm.toRingHom σ.toRingHom := RingHomInvPair.of_ringEquiv σ.symm
  exact (semiEquiv σ f hf).symm.toLinearMap

private theorem semiInv_bijective {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (σ : F ≃+* F) (f : V →ₛₗ[σ.toRingHom] V) (hf : Function.Bijective f) :
    Function.Bijective (semiInv σ f hf) := by
  letI h : RingHomInvPair σ.toRingHom σ.symm.toRingHom := RingHomInvPair.of_ringEquiv σ
  letI h' : RingHomInvPair σ.symm.toRingHom σ.toRingHom := RingHomInvPair.of_ringEquiv σ.symm
  exact (semiEquiv σ f hf).symm.bijective

private theorem projectivePerm_inv {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (σ : F ≃+* F) (f : V →ₛₗ[σ.toRingHom] V) (hf : Function.Bijective f) :
    projectivePerm σ.symm (semiInv σ f hf) (semiInv_bijective σ f hf) =
      (projectivePerm σ f hf)⁻¹ := by
  letI h : RingHomInvPair σ.toRingHom σ.symm.toRingHom := RingHomInvPair.of_ringEquiv σ
  letI h' : RingHomInvPair σ.symm.toRingHom σ.toRingHom := RingHomInvPair.of_ringEquiv σ.symm
  apply eq_inv_of_mul_eq_one_left
  rw [← projectivePerm_mul]
  ext p
  induction p using Projectivization.ind with
  | h v hv =>
    change Projectivization.mk F (semiInv σ f hf (f v)) _ = Projectivization.mk F v hv
    have he : semiInv σ f hf (f v) = v := (semiEquiv σ f hf).symm_apply_apply v
    exact (Projectivization.mk_eq_mk_iff' F _ _ _ _).2 ⟨1, by rw [one_smul, he]⟩

private def semiGroup (F : Type*) [Field F] :
    Subgroup (Equiv.Perm (ProjectivePoints F 1)) where
  carrier := {g | IsProjectiveSemilinear g}
  one_mem' := ⟨1, LinearMap.id, Function.bijective_id, fun p => by
    induction p using Projectivization.ind with
    | h v hv => rfl⟩
  mul_mem' := by
    rintro a b ⟨σ, f, hf, ha⟩ ⟨τ, e, he, hb⟩
    have ha' : a = projectivePerm σ f hf := Equiv.ext ha
    have hb' : b = projectivePerm τ e he := Equiv.ext hb
    refine ⟨σ * τ, semiComp σ τ f e, hf.comp he, fun p => ?_⟩
    rw [ha', hb', ← projectivePerm_mul]
    rfl
  inv_mem' := by
    rintro a ⟨σ, f, hf, ha⟩
    have ha' : a = projectivePerm σ f hf := Equiv.ext ha
    refine ⟨σ.symm, semiInv σ f hf, semiInv_bijective σ f hf, fun p => ?_⟩
    rw [ha', ← projectivePerm_inv]
    rfl

private theorem unbounded_of_shift {F : Type*} [Field F] [CharZero F]
    (σ : F ≃+* F) (t : ℤ → F) (ht : ∀ i, σ (t i) = t (i + 1))
    (hind : AlgebraicIndependent ℚ t)
    (halg : Algebra.IsAlgebraic (IntermediateField.adjoin ℚ (Set.range t)) F) (C : ℕ) :
    ¬ FreeSubgroupsBounded F 1 C := by
  let g := projectivePerm σ (twistStep (t 0) σ) (twistStep_bijective _ _)
  have hper (n : ℕ) (hn : 0 < n) (p : ProjectivePoints F 1) : (g ^ n) p ≠ p :=
    twist_no_period σ t ht hind halg n hn p
  have hg : g ∈ semiGroup F := ⟨σ, twistStep (t 0) σ, twistStep_bijective _ _, fun _ => rfl⟩
  let G := Subgroup.zpowers g
  have hG : G ≤ semiGroup F := Subgroup.zpowers_le.mpr hg
  have hfree (h : G) (p : ProjectivePoints F 1) (hp : h.val p = p) : h = 1 := by
    obtain ⟨i, hi⟩ := h.property
    change g ^ i = h.val at hi
    rw [← hi] at hp
    apply Subtype.ext
    rw [← hi]
    cases i with
    | ofNat n =>
      rw [Int.ofNat_eq_natCast, zpow_natCast] at hp ⊢
      cases n with
      | zero => exact pow_zero g
      | succ n => exact (hper _ (Nat.succ_pos n) p hp).elim
    | negSucc n =>
      rw [zpow_negSucc] at hp
      exact (hper _ (Nat.succ_pos n) p
        ((congrArg (fun x => (g ^ (n + 1)) x) hp).symm.trans (by simp))).elim
  intro h
  have hfin : ¬ IsOfFinOrder g := by
    rw [isOfFinOrder_iff_pow_eq_one]
    rintro ⟨n, hn, he⟩
    let p := Projectivization.mk F (1 : Fin 2 → F) one_ne_zero
    exact hper n hn p (by rw [he]; rfl)
  letI : Infinite G := (infinite_zpowers.mpr hfin).to_subtype
  exact ((Cardinal.natCast_lt_aleph0 (n := C)).le.trans (Cardinal.aleph0_le_mk G)).not_gt
    (h G (fun h => hG h.property) hfree)

universe u v

private abbrev ShiftPolynomial := MvPolynomial (ULift.{v} ℤ) ℚ
private abbrev ShiftFraction := FractionRing (ShiftPolynomial.{v})
private abbrev ShiftField := AlgebraicClosure (ShiftFraction.{v})

private theorem shiftField_unbounded : ¬ FreeSubgroupsBounded (ShiftField.{v}) 1 3 := by
  let A := ShiftPolynomial.{v}
  let B := ShiftFraction.{v}
  let F := ShiftField.{v}
  let s : ℤ ≃ ULift.{v} ℤ := Equiv.ulift.symm
  let t : ℤ → F := fun i => algebraMap A F (MvPolynomial.X (s i))
  let e : A ≃+* A :=
    (MvPolynomial.renameEquiv ℚ ((s.symm.trans (Equiv.addRight (1 : ℤ))).trans s)).toRingEquiv
  let σ₀ : B ≃+* B := IsFractionRing.ringEquivOfRingEquiv e
  let σ : F ≃+* F := IsAlgClosure.equivOfEquiv F F σ₀
  have hσ (i : ℤ) : σ (t i) = t (i + 1) := by
    change σ (algebraMap A F (MvPolynomial.X (s i))) = _
    simp only [IsScalarTower.algebraMap_apply A B F, σ, σ₀,
      IsAlgClosure.equivOfEquiv_algebraMap, IsFractionRing.ringEquivOfRingEquiv_algebraMap]
    apply congrArg (algebraMap B F)
    apply congrArg (algebraMap A B)
    change MvPolynomial.rename _ (MvPolynomial.X (s i)) = MvPolynomial.X (s (i + 1))
    rw [MvPolynomial.rename_X]
    rfl
  let f : B →ₐ[ℚ] F := IsScalarTower.toAlgHom ℚ B F
  let q : A →ₐ[ℚ] F := IsScalarTower.toAlgHom ℚ A F
  have hind : AlgebraicIndependent ℚ t := by
    exact ((MvPolynomial.algebraicIndependent_X (ULift.{v} ℤ) ℚ).map'
      (f := q) ((algebraMap B F).injective.comp (IsFractionRing.injective A B))).comp s s.injective
  have he : q = (MvPolynomial.aeval t).comp (MvPolynomial.renameEquiv ℚ s.symm).toAlgHom := by
    apply MvPolynomial.algHom_ext
    intro i
    simpa [t] using (show q (MvPolynomial.X i) = algebraMap A F (MvPolynomial.X i) from rfl)
  have hr : q.range = Algebra.adjoin ℚ (Set.range t) := by
    have ht : (MvPolynomial.renameEquiv ℚ s.symm).toAlgHom.range = ⊤ :=
      (AlgHom.range_eq_top _).2 (MvPolynomial.renameEquiv ℚ s.symm).surjective
    rw [he, AlgHom.range_comp, ht, Algebra.map_top, Algebra.adjoin_range_eq_range_aeval]
  have hfield : f.fieldRange = IntermediateField.adjoin ℚ (Set.range t) :=
    IsFractionRing.algHom_fieldRange_eq_of_comp_eq_of_range_eq (g := q) (f := f)
      (IsScalarTower.algebraMap_eq A B F).symm hr
  have halg : Algebra.IsAlgebraic (IntermediateField.adjoin ℚ (Set.range t)) F := by
    rw [← hfield]
    constructor
    intro x
    exact (Algebra.IsAlgebraic.isAlgebraic (R := B) x).ringHom_of_comp_eq
      (AlgEquiv.ofInjectiveField f).toRingHom (RingHom.id F)
      (AlgEquiv.ofInjectiveField f).injective rfl
  exact unbounded_of_shift σ t hσ hind halg 3

private theorem algebraic_aut_period {F : Type*} [Field F] [CharZero F]
    [Algebra.IsAlgebraic ℚ F] (σ : F ≃+* F) (x : F) :
    ∃ n > 0, (σ ^ n) x = x := by
  let P := minpoly ℚ x
  have hP := minpoly.ne_zero (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) x).isIntegral
  let S := P.rootSet F
  letI : Finite S := (P.rootSet_finite F).to_subtype
  have hs : Set.MapsTo σ S S := by
    intro y hy
    rw [Polynomial.mem_rootSet_of_ne hP] at hy ⊢
    change Polynomial.aeval (σ.toRatAlgEquiv y) P = 0
    rw [Polynomial.aeval_algHom_apply, hy, map_zero]
  let y : S := ⟨x, (Polynomial.mem_rootSet_of_ne hP).2 (minpoly.aeval ℚ x)⟩
  have h := Function.Injective.mem_periodicPts
    (f := hs.restrict σ S S) (fun a b hab => Subtype.ext (σ.injective (congrArg Subtype.val hab))) y
  obtain ⟨n, hn, he⟩ := Function.mem_periodicPts.mp h
  refine ⟨n, hn, ?_⟩
  rw [RingAut.coe_pow, ← Set.MapsTo.coe_iterate_restrict hs y n]
  exact congrArg Subtype.val he

private theorem algebraic_aut_common_period {F : Type*} [Field F] [CharZero F]
    [Algebra.IsAlgebraic ℚ F] {ι : Type*} [Fintype ι] (σ : F ≃+* F) (x : ι → F) :
    ∃ n > 0, ∀ i, (σ ^ n) (x i) = x i := by
  classical
  have h (s : Finset ι) : ∃ n > 0, ∀ i ∈ s, (σ ^ n) (x i) = x i := by
    induction s using Finset.induction_on with
    | empty => exact ⟨1, Nat.one_pos, by simp⟩
    | insert i s _ ih =>
      obtain ⟨m, hm, he⟩ := ih
      obtain ⟨n, hn, hi⟩ := algebraic_aut_period σ (x i)
      refine ⟨m * n, Nat.mul_pos hm hn, ?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · rw [mul_comm, pow_mul, RingAut.coe_pow]
        exact Function.iterate_fixed hi m
      · rw [pow_mul, RingAut.coe_pow]
        exact Function.iterate_fixed (he _ hj) n
  obtain ⟨n, hn, he⟩ := h Finset.univ
  exact ⟨n, hn, fun i => he i (Finset.mem_univ _)⟩

private def axis {F : Type*} [Field F] (i : Fin 2) : Fin 2 → F := Pi.single i 1

private theorem axis_ne_zero {F : Type*} [Field F] (i : Fin 2) : (axis i : Fin 2 → F) ≠ 0 := by
  intro h
  have := congrFun h i
  simp [axis] at this

private theorem vector_expand {F : Type*} [Field F] (p : Fin 2 → F) :
    p = p 0 • axis 0 + p 1 • axis 1 := by
  ext i
  fin_cases i <;> simp [axis]

private theorem semi_add_iterate {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (σ : F ≃+* F) (f : V →ₛₗ[σ.toRingHom] V) (n : ℕ) (x y : V) :
    f^[n] (x + y) = f^[n] x + f^[n] y := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply', ih, map_add]

private theorem semi_smul_iterate {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (σ : F ≃+* F) (f : V →ₛₗ[σ.toRingHom] V) (n : ℕ) (a : F) (x : V) :
    f^[n] (a • x) = (σ ^ n) a • f^[n] x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [Function.iterate_succ_apply', ih, map_smulₛₗ, pow_succ', RingAut.mul_apply]
    rfl

private theorem shiftCoords_iterate {F : Type*} [Field F] (σ : F ≃+* F)
    (n : ℕ) (p : Fin 2 → F) (i : Fin 2) :
    (shiftCoords σ)^[n] p i = (σ ^ n) (p i) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', pow_succ', RingAut.mul_apply]
    change σ ((shiftCoords σ)^[n] p i) = _
    rw [ih]

private theorem projective_period_of_algebraic {F : Type*} [Field F] [CharZero F]
    [IsAlgClosed F] [Algebra.IsAlgebraic ℚ F] (σ : F ≃+* F)
    (f : (Fin 2 → F) →ₛₗ[σ.toRingHom] (Fin 2 → F)) (hf : Function.Bijective f) :
    ∃ n > 0, ∃ p : ProjectivePoints F 1, (projectivePerm σ f hf ^ n) p = p := by
  let V := Fin 2 → F
  obtain ⟨N, hN, hcoef⟩ := algebraic_aut_common_period σ
    (fun i : Fin 2 × Fin 2 => f (axis i.1) i.2)
  let τ := σ ^ N
  let ψ := shiftCoords τ
  let ψ' := shiftCoords τ.symm
  have hcomm : Function.Commute f ψ := by
    intro p
    have h (j : Fin 2) : ψ (f (axis j)) = f (axis j) := funext fun i => hcoef (j, i)
    have haxis (j : Fin 2) : ψ (axis j) = axis j := by
      ext i
      change τ ((axis j : Fin 2 → F) i) = (axis j : Fin 2 → F) i
      by_cases e : i = j <;> simp [axis, e]
    conv_lhs => rw [vector_expand p]
    conv_rhs => rw [vector_expand p]
    simp only [map_add, map_smulₛₗ, h, haxis]
    have hστ (a : F) : σ (τ a) = τ (σ a) :=
      DFunLike.congr_fun ((Commute.refl σ).pow_right N).eq a
    change σ (τ (p 0)) • f (axis 0) + σ (τ (p 1)) • f (axis 1) =
      τ (σ (p 0)) • f (axis 0) + τ (σ (p 1)) • f (axis 1)
    rw [hστ, hστ]
  let A : Module.End F V :=
    { toFun := fun p => f^[N] (ψ' p)
      map_add' := fun p q => by rw [map_add, semi_add_iterate σ f]
      map_smul' := fun a p => by
        rw [map_smulₛₗ, semi_smul_iterate σ f]
        change τ (τ.symm a) • _ = a • _
        rw [RingEquiv.apply_symm_apply] }
  have hψψ' (p : V) : ψ' (ψ p) = p := funext fun i => τ.symm_apply_apply (p i)
  have hψ'ψ (p : V) : ψ (ψ' p) = p := funext fun i => τ.apply_symm_apply (p i)
  have hA : Function.Commute A ψ := by
    intro p
    change f^[N] (ψ' (ψ p)) = ψ (f^[N] (ψ' p))
    rw [hψψ', ← (hcomm.iterate_left N).eq, hψ'ψ]
  have hcomp : (f : V → V)^[N] = (A : V → V) ∘ ψ := by
    funext p
    change f^[N] p = f^[N] (ψ' (ψ p))
    rw [hψψ']
  obtain ⟨c, hc⟩ := A.exists_eigenvalue
  obtain ⟨p, hp⟩ := hc.exists_hasEigenvector
  obtain ⟨M, hM, hpM⟩ := algebraic_aut_common_period τ p
  have hfix : ψ^[M] p = p := funext fun i => (shiftCoords_iterate τ M p i).trans (hpM i)
  have he : f^[N * M] p = c ^ M • p := by
    rw [Function.iterate_mul, hcomp, hA.comp_iterate, Function.comp_apply, hfix]
    simpa only [Module.End.pow_apply] using hp.pow_apply M
  refine ⟨N * M, Nat.mul_pos hN hM, Projectivization.mk F p hp.2, ?_⟩
  rw [projectivePerm_iterate]
  exact (Projectivization.mk_eq_mk_iff' F _ _ _ _).2 ⟨c ^ M, he.symm⟩

private theorem aut_prime_fixes_root {F : Type*} [Field F] [CharZero F]
    {τ : F ≃+* F} {p : ℕ} (hp : Nat.Prime p) (hτ : orderOf τ = p)
    {ζ : F} (hζ : IsPrimitiveRoot ζ p) : τ ζ = ζ := by
  letI : Fact (Nat.Prime p) := ⟨hp⟩
  letI : Fact (1 < p) := ⟨hp.one_lt⟩
  letI : NeZero p := ⟨hp.ne_zero⟩
  let f : (F ≃+* F) →* (ZMod p)ˣ :=
    (hζ.autToPow ℚ).comp
      { toFun := RingEquiv.toRatAlgEquiv, map_one' := rfl, map_mul' := fun _ _ => rfl }
  have h₁ : orderOf (f τ) ∣ p := by
    apply orderOf_dvd_of_pow_eq_one
    have he : τ ^ p = 1 := hτ ▸ pow_orderOf_eq_one τ
    rw [← map_pow, he, map_one]
  have h₂ : orderOf (f τ) ∣ p - 1 := by
    rw [← ZMod.card_units p]
    exact orderOf_dvd_card
  have h₃ : f τ = 1 := by
    apply orderOf_eq_one_iff.mp
    have h := Nat.dvd_sub h₁ h₂
    have hp₀ := hp.pos
    rw [show p - (p - 1) = 1 by omega] at h
    exact Nat.dvd_one.mp h
  have h := hζ.autToPow_spec ℚ τ.toRatAlgEquiv
  change ζ ^ ((f τ : (ZMod p)ˣ) : ZMod p).val = τ ζ at h
  simpa [h₃, ZMod.val_one p] using h.symm

private theorem aut_prime_eigenvector {F : Type*} [Field F]
    {τ : F ≃+* F} {p : ℕ} (hp : Nat.Prime p) (hτ : orderOf τ = p)
    {ζ : F} (hζ : IsPrimitiveRoot ζ p) (hfix : τ ζ = ζ) :
    ∃ a : F, a ≠ 0 ∧ ∀ n : ℕ, (τ ^ n) a = ζ ^ n * a := by
  let H := Subgroup.zpowers τ
  have htpos : 0 < orderOf τ := by rw [hτ]; exact hp.pos
  have htfin := orderOf_pos_iff.mp htpos
  letI : Finite H := (finite_zpowers.mpr htfin).to_subtype
  let B := FixedPoints.subfield H F
  have hζB : ζ ∈ B := by
    intro h
    obtain ⟨n, hn⟩ := (htfin.mem_powers_iff_mem_zpowers.mpr h.property)
    change h.val ζ = ζ
    rw [← hn, RingAut.coe_pow]
    exact Function.iterate_fixed hfix n
  let z : B := ⟨ζ, hζB⟩
  let q : H := ⟨τ, Subgroup.mem_zpowers τ⟩
  let e := FixedPoints.toAlgAutMulEquiv H F
  let T := e q
  have hT : orderOf T = p := by
    rw [show T = e q from rfl, MulEquiv.orderOf_eq, ← Subgroup.orderOf_coe, hτ]
  have hroot : (minpoly B T.toLinearMap).IsRoot z := by
    rw [minpoly_algEquiv_toLinearMap _ (orderOf_pos_iff.mp (by rw [hT]; exact hp.pos)), hT]
    have hz : z ^ p = 1 := Subtype.ext hζ.pow_eq_one
    simpa [Polynomial.IsRoot, sub_eq_zero] using hz
  obtain ⟨a, ha⟩ := (Module.End.hasEigenvalue_of_isRoot hroot).exists_hasEigenvector
  refine ⟨a, ha.2, fun n => ?_⟩
  have hn := ha.pow_apply n
  rw [← AlgEquiv.pow_toLinearMap, ← map_pow] at hn
  change ((q ^ n : H) : F ≃+* F) a = ζ ^ n * a at hn
  simpa only [Subgroup.coe_pow] using hn

private theorem aut_prime_cannot_fix_i {F : Type*} [Field F] [CharZero F] [IsAlgClosed F]
    {τ : F ≃+* F} {p : ℕ} (hp : Nat.Prime p) (hτ : orderOf τ = p)
    {i : F} (hi : i ^ 2 = -1) (hti : τ i = i) : False := by
  classical
  letI : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot F p
  have hfix := aut_prime_fixes_root hp hτ hζ
  obtain ⟨a, ha, hae⟩ := aut_prime_eigenvector hp hτ hζ hfix
  obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq a hp.pos
  let N := ∏ j ∈ Finset.range p, (τ ^ j) b
  have hτp : τ ^ p = 1 := hτ ▸ pow_orderOf_eq_one τ
  have hN : τ N = N := by
    change τ (∏ j ∈ Finset.range p, (τ ^ j) b) = _
    rw [map_prod]
    simp_rw [← RingAut.mul_apply, ← pow_succ']
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne_zero
    dsimp [N]
    rw [Finset.prod_range_succ' (fun j => (τ ^ j) b), Finset.prod_range_succ,
      hτp, pow_zero]
  have hnp : N ^ p = ζ ^ (∑ j ∈ Finset.range p, j) * a ^ p := by
    simp only [N, ← Finset.prod_pow, ← map_pow, hb, hae, Finset.prod_mul_distrib,
      Finset.prod_const, Finset.card_range]
    exact congrArg (fun z : F => z * a ^ p)
      (Finset.prod_pow_eq_pow_sum (Finset.range p) id ζ)
  let c := N / a
  have hc : c ^ p = ζ ^ (∑ j ∈ Finset.range p, j) := by
    rw [show c = N / a from rfl, div_pow, hnp, mul_div_cancel_right₀ _ (pow_ne_zero _ ha)]
  have hnc : N ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ h =>
      ha (by
        have hb₀ := (τ ^ j).injective (h.trans (map_zero _).symm)
        rw [← hb, hb₀, zero_pow hp.ne_zero])
  have hcf : τ c = c := by
    rcases hp.eq_two_or_odd' with h2 | ⟨k, hk⟩
    · have hζ' := (h2 ▸ hζ : IsPrimitiveRoot ζ 2).eq_neg_one_of_two_right
      have hc' : c ^ 2 = i ^ 2 := by
        simpa [h2, hζ', hi, Finset.sum_range_succ] using hc
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hc' with h | h
      · rw [h, hti]
      · rw [h, map_neg, hti]
    · have hpow : ζ ^ (∑ j ∈ Finset.range p, j) = 1 := by
        rw [Finset.sum_range_id, show p - 1 = 2 * k by omega,
          show p * (2 * k) = (p * k) * 2 by ring,
          Nat.mul_div_cancel _ Nat.zero_lt_two, pow_mul, hζ.pow_eq_one, one_pow]
      obtain ⟨j, _, hj⟩ := hζ.eq_pow_of_pow_eq_one (hc.trans hpow)
      rw [← hj, map_pow, hfix]
  have hca : c * a = N := div_mul_cancel₀ _ ha
  have hTa : τ a = a := by
    have h := congrArg τ hca
    rw [map_mul, hcf, hN, ← hca] at h
    exact mul_left_cancel₀ (div_ne_zero hnc ha) h
  have h := hae 1
  simp only [pow_one, hTa] at h
  apply hζ.ne_one hp.one_lt
  exact mul_right_cancel₀ ha (h.symm.trans (one_mul a).symm)

private theorem fin_order_fixes_i {F : Type*} [Field F] [CharZero F] [IsAlgClosed F]
    {σ : F ≃+* F} (hσ : IsOfFinOrder σ) {i : F} (hi : i ^ 2 = -1) (he : σ i = i) :
    σ = 1 := by
  by_contra hn
  obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd (mt orderOf_eq_one_iff.mp hn)
  apply aut_prime_cannot_fix_i hp (orderOf_pow_orderOf_div hσ.orderOf_pos.ne' hd) hi
  rw [RingAut.coe_pow]
  exact Function.iterate_fixed he _

private theorem scalar_twist_of_identity {F : Type*} [Field F] (σ : F ≃+* F)
    (f : (Fin 2 → F) →ₛₗ[σ.toRingHom] (Fin 2 → F)) (hf : Function.Bijective f)
    (hg : projectivePerm σ f hf = 1) : σ = 1 := by
  have line (v : Fin 2 → F) (hv : v ≠ 0) : ∃ c : F, f v = c • v := by
    have h := DFunLike.congr_fun hg (Projectivization.mk F v hv)
    change Projectivization.mk F (f v) _ = Projectivization.mk F v hv at h
    obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' F _ _ _ _).mp h
    exact ⟨c, hc.symm⟩
  obtain ⟨c, hc⟩ := line (axis 0) (axis_ne_zero 0)
  obtain ⟨d, hd⟩ := line (axis 1) (axis_ne_zero 1)
  have hnc : c ≠ 0 := by
    intro hz
    apply axis_ne_zero (F := F) 0
    apply hf.injective
    rw [hc, hz, zero_smul, map_zero]
  let v (a : F) : Fin 2 → F := a • axis 0 + axis 1
  have hv (a : F) : v a ≠ 0 := by
    intro h
    have h' := congrFun h 1
    simp [v, axis] at h'
  have heval (a : F) : σ a * c = d * a := by
    obtain ⟨r, hr⟩ := line (v a) (hv a)
    have hh : σ a • (c • axis 0) + d • axis 1 = r • v a := by
      rw [← hc, ← hd, ← hr]
      change σ.toRingHom a • f (axis 0) + f (axis 1) = f (a • axis 0 + axis 1)
      rw [map_add, map_smulₛₗ]
    have h₁ := congrFun hh 1
    have h₀ := congrFun hh 0
    simp [v, axis] at h₁ h₀
    exact h₀.trans (congrArg (fun x => x * a) h₁.symm)
  have hcd : c = d := by simpa using heval 1
  ext a
  change σ a = a
  apply mul_right_cancel₀ hnc
  simpa [← hcd, mul_comm c a] using heval a

private def semiPow {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (σ : F ≃+* F) (f : V →ₛₗ[σ.toRingHom] V) (n : ℕ) :
    V →ₛₗ[(σ ^ n).toRingHom] V where
  toFun := f^[n]
  map_add' := semi_add_iterate σ f n
  map_smul' := semi_smul_iterate σ f n

private theorem twist_fin_order_of_perm {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (σ : F ≃+* F) (f : V →ₛₗ[σ.toRingHom] V) (hf : Function.Bijective f) (n : ℕ) :
    projectivePerm (σ ^ n) (semiPow σ f n) (hf.iterate n) = projectivePerm σ f hf ^ n := by
  ext p
  induction p using Projectivization.ind with
  | h x hx =>
    rw [projectivePerm_iterate]
    rfl

private theorem projective_linear_fixed_point {F : Type*} [Field F] [IsAlgClosed F]
    (σ : F ≃+* F) (f : (Fin 2 → F) →ₛₗ[σ.toRingHom] (Fin 2 → F)) (hf : Function.Bijective f)
    (hσ : σ = 1) : ∃ p : ProjectivePoints F 1, projectivePerm σ f hf p = p := by
  subst σ
  let A : Module.End F (Fin 2 → F) := f
  obtain ⟨c, hc⟩ := A.exists_eigenvalue
  obtain ⟨v, hv⟩ := hc.exists_hasEigenvector
  use Projectivization.mk F v hv.2
  change Projectivization.mk F (f v) _ = _
  exact (Projectivization.mk_eq_mk_iff' F _ _ _ _).2
    ⟨c, (Module.End.mem_eigenspace_iff.mp hv.1).symm⟩

private theorem algebraic_free_bound {F : Type u} [Field F] [CharZero F]
    [IsAlgClosed F] [Algebra.IsAlgebraic ℚ F] : FreeSubgroupsBounded F 1 3 := by
  classical
  intro G hsemi hfree
  have finOrder (g : G) (σ : F ≃+* F)
      (f : (Fin 2 → F) →ₛₗ[σ.toRingHom] (Fin 2 → F)) (hf : Function.Bijective f)
      (hg : g.val = projectivePerm σ f hf) : IsOfFinOrder σ := by
    obtain ⟨n, hn, p, hp⟩ := projective_period_of_algebraic σ f hf
    have hgn : g ^ n = 1 := hfree _ p (by change (g.val ^ n) p = p; rwa [hg])
    apply isOfFinOrder_iff_pow_eq_one.mpr
    refine ⟨n, hn, scalar_twist_of_identity (σ ^ n) (semiPow σ f n) (hf.iterate n) ?_⟩
    rw [twist_fin_order_of_perm σ f hf n, ← hg]
    exact congrArg Subtype.val hgn
  choose σ f hf hr using hsemi
  have hg (g : G) : g.val = projectivePerm (σ g) (f g) (hf g) := Equiv.ext (hr g)
  obtain ⟨i, hi⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : F) zero_lt_two
  have hinj : Function.Injective (fun g : G => σ g i) := by
    intro a b hab
    change σ a i = σ b i at hab
    let τ := (σ b).symm * σ a
    let L := semiComp (σ b).symm (σ a) (semiInv (σ b) (f b) (hf b)) (f a)
    have hL : Function.Bijective L :=
      (semiInv_bijective (σ b) (f b) (hf b)).comp (hf a)
    let q := b⁻¹ * a
    have hq : q.val = projectivePerm τ L hL := by
      change b.val⁻¹ * a.val = _
      rw [projectivePerm_mul _ _ _ _ (semiInv_bijective (σ b) (f b) (hf b)) (hf a)]
      rw [projectivePerm_inv, ← hg, ← hg]
    have hτi : τ i = i := by
      change (σ b).symm (σ a i) = i
      rw [hab, RingEquiv.symm_apply_apply]
    have hτ := fin_order_fixes_i (finOrder q τ L hL hq) hi hτi
    obtain ⟨p, hp⟩ := projective_linear_fixed_point τ L hL hτ
    have hq₁ := hfree q p (by rwa [hq])
    exact (inv_mul_eq_one.mp hq₁).symm
  have hor (g : G) : σ g i = i ∨ σ g i = -i := by
    apply sq_eq_sq_iff_eq_or_eq_neg.mp
    rw [← map_pow, hi, map_neg, map_one]
  let toBool (g : G) : ULift.{u} Bool := ⟨decide (σ g i = i)⟩
  have ht : Function.Injective toBool := by
    intro a b h
    apply hinj
    have hb := congrArg ULift.down h
    by_cases e : σ a i = i
    · have e' : σ b i = i := by simpa [toBool, e, eq_comm] using hb
      exact e.trans e'.symm
    · have e' : σ b i ≠ i := by simpa [toBool, e, eq_comm] using hb
      exact ((hor a).resolve_left e).trans ((hor b).resolve_left e').symm
  apply (Cardinal.mk_le_of_injective ht).trans_lt
  norm_num [Cardinal.mk_bool]


theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_509040.main) := by
  intro h
  let R := ULift ℚ
  letI : CharZero R := by
    constructor
    intro a b hab
    exact Nat.cast_injective (R := ℚ) (show (a : ℚ) = (b : ℚ) from congrArg ULift.down hab)
  let k := AlgebraicClosure R
  refine shiftField_unbounded (h 1 3 Nat.one_pos k ShiftField ?_)
  letI : Algebra.IsAlgebraic ℚ R := ⟨fun ⟨x⟩ => isAlgebraic_algebraMap x⟩
  letI : Algebra.IsAlgebraic ℚ k := ⟨fun x =>
    (Algebra.IsAlgebraic.isAlgebraic (R := R) x).restrictScalars ℚ⟩
  exact algebraic_free_bound
