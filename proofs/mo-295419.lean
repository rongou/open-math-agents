import OMAStatements.S_mo_295419
import Mathlib.LinearAlgebra.Basis.VectorSpace

open OMA.S_mo_295419
open scoped TensorProduct

universe u

private lemma isExtZero_of_directSummand {R I X X' : Type u} [Ring R]
    [AddCommGroup I] [Module R I] [AddCommGroup X] [Module R X]
    [AddCommGroup X'] [Module R X']
    (hds : isDirectSummand R X X') (hX' : isExtZero R I X') :
    isExtZero R I X := by
  obtain ⟨s, r, hrs⟩ := hds
  intro Y Z _ _ _ _ f g hf hg hfg α
  let Z' : Submodule R (Z × X') :=
    LinearMap.ker (g.comp (LinearMap.fst R Z X') - r.comp (LinearMap.snd R Z X'))
  let f' : Y →ₗ[R] Z' :=
    { toFun := fun y =>
        ⟨(f y, 0), by
          change g (f y) - r 0 = 0
          have hy : f y ∈ LinearMap.ker g := by rw [← hfg]; exact ⟨y, rfl⟩
          simp [LinearMap.mem_ker.mp hy]⟩
      map_add' := fun y₁ y₂ => by ext <;> simp
      map_smul' := fun c y => by ext <;> simp }
  let g' : Z' →ₗ[R] X' := (LinearMap.snd R Z X').comp Z'.subtype
  have hf' : Function.Injective f' := by
    intro y₁ y₂ h
    exact hf (congr_arg (fun p : Z' => p.1.1) h)
  have hg' : Function.Surjective g' := by
    intro x'
    obtain ⟨z, hz⟩ := hg (r x')
    exact ⟨⟨(z, x'), by change g z - r x' = 0; simp [hz]⟩, rfl⟩
  have hfg' : LinearMap.range f' = LinearMap.ker g' := by
    ext ⟨⟨z, x'⟩, hmem⟩
    constructor
    · rintro ⟨y, hy⟩
      exact (congr_arg (fun p : Z' => p.1.2) hy).symm
    · intro hx'
      change x' = 0 at hx'
      have hzker : z ∈ LinearMap.ker g := by
        change g z - r x' = 0 at hmem
        rw [hx', map_zero, sub_zero] at hmem
        exact hmem
      rw [← hfg] at hzker
      obtain ⟨y, hy⟩ := hzker
      refine ⟨y, ?_⟩
      ext
      · exact hy
      · exact hx'.symm
  obtain ⟨β', hβ'⟩ := hX' Y Z' f' g' hf' hg' hfg' α
  let σ : Z →ₗ[R] Z' :=
    { toFun := fun z =>
        ⟨(z, s (g z)), by
          change g z - r (s (g z)) = 0
          have h := LinearMap.congr_fun hrs (g z)
          simp only [LinearMap.comp_apply, LinearMap.id_apply] at h
          rw [h, sub_self]⟩
      map_add' := fun z₁ z₂ => by ext <;> simp
      map_smul' := fun c z => by ext <;> simp }
  refine ⟨β'.comp σ, ?_⟩
  ext y
  have hgf : g (f y) = 0 := by
    have hy : f y ∈ LinearMap.ker g := by rw [← hfg]; exact ⟨y, rfl⟩
    exact LinearMap.mem_ker.mp hy
  have hσf : σ (f y) = f' y := by
    ext
    · rfl
    · simp [σ, f', hgf]
  calc (β'.comp σ) (f y) = β' (σ (f y)) := rfl
    _ = β' (f' y) := by rw [hσf]
    _ = α y := LinearMap.congr_fun hβ' y

private lemma isExtZero_of_ext {R I X₁ X₂ X₃ : Type u} [Ring R]
    [AddCommGroup I] [Module R I]
    [AddCommGroup X₁] [Module R X₁] [AddCommGroup X₂] [Module R X₂]
    [AddCommGroup X₃] [Module R X₃]
    (i : X₁ →ₗ[R] X₂) (p : X₂ →ₗ[R] X₃)
    (hi : Function.Injective i) (hp : Function.Surjective p) (hip : LinearMap.range i = LinearMap.ker p)
    (hX₁ : isExtZero R I X₁) (hX₃ : isExtZero R I X₃) :
    isExtZero R I X₂ := by
  intro Y Z _ _ _ _ f g hf hg hfg α
  let W : Submodule R Z := LinearMap.ker (p.comp g)
  let fW : Y →ₗ[R] W :=
    { toFun := fun y =>
        ⟨f y, by
          have hy : f y ∈ LinearMap.ker g := by rw [← hfg]; exact ⟨y, rfl⟩
          simp [W, LinearMap.mem_ker.mp hy]⟩
      map_add' := fun y₁ y₂ => by ext; simp
      map_smul' := fun c y => by ext; simp }
  have hfW : Function.Injective fW := by
    intro y₁ y₂ h
    exact hf (congr_arg Subtype.val h)
  have hW_ex : ∀ w : W, ∃ x₁ : X₁, i x₁ = g w.1 := by
    intro w
    have hw : g w.1 ∈ LinearMap.ker p := w.2
    rw [← hip] at hw
    exact hw
  let gW : W →ₗ[R] X₁ :=
    { toFun := fun w => Classical.choose (hW_ex w)
      map_add' := fun w₁ w₂ => by
        apply hi
        rw [map_add, Classical.choose_spec (hW_ex (w₁ + w₂)),
          Classical.choose_spec (hW_ex w₁), Classical.choose_spec (hW_ex w₂),
          Submodule.coe_add, map_add]
      map_smul' := fun c w => by
        apply hi
        rw [map_smul, Classical.choose_spec (hW_ex (c • w)),
          Classical.choose_spec (hW_ex w), Submodule.coe_smul, map_smul]
        rfl }
  have hgW_spec : ∀ w : W, i (gW w) = g w.1 := fun w => Classical.choose_spec (hW_ex w)
  have hgW : Function.Surjective gW := by
    intro x₁
    obtain ⟨z, hz⟩ := hg (i x₁)
    have hzW : z ∈ W := by
      change p (g z) = 0
      rw [hz]
      have : i x₁ ∈ LinearMap.ker p := by rw [← hip]; exact ⟨x₁, rfl⟩
      exact LinearMap.mem_ker.mp this
    refine ⟨⟨z, hzW⟩, ?_⟩
    apply hi
    rw [hgW_spec ⟨z, hzW⟩, hz]
  have hfgW : LinearMap.range fW = LinearMap.ker gW := by
    ext w
    constructor
    · rintro ⟨y, rfl⟩
      change gW (fW y) = 0
      apply hi
      rw [hgW_spec, map_zero]
      have hy : f y ∈ LinearMap.ker g := by rw [← hfg]; exact ⟨y, rfl⟩
      exact LinearMap.mem_ker.mp hy
    · intro hw
      have hgw : g w.1 = 0 := by
        rw [← hgW_spec w, LinearMap.mem_ker.mp hw, map_zero]
      have hwmem : w.1 ∈ LinearMap.ker g := hgw
      rw [← hfg] at hwmem
      obtain ⟨y, hy⟩ := hwmem
      exact ⟨y, Subtype.ext hy⟩
  obtain ⟨βW, hβW⟩ := hX₁ Y W fW gW hfW hgW hfgW α
  have hpg : Function.Surjective (p.comp g) := hp.comp hg
  have hsub : LinearMap.range W.subtype = LinearMap.ker (p.comp g) := by
    simp [W]
  obtain ⟨β, hβ⟩ := hX₃ W Z W.subtype (p.comp g) Subtype.val_injective hpg hsub βW
  refine ⟨β, ?_⟩
  ext y
  calc β (f y) = β (W.subtype (fW y)) := rfl
    _ = βW (fW y) := LinearMap.congr_fun hβ (fW y)
    _ = α y := LinearMap.congr_fun hβW y

private lemma isExtZero_of_subsingleton {R I X : Type u} [Ring R]
    [AddCommGroup I] [Module R I] [AddCommGroup X] [Module R X]
    [Subsingleton X] :
    isExtZero R I X := by
  intro Y Z _ _ _ _ f g hf _ hfg α
  have hsurj : Function.Surjective f := by
    intro z
    have hz : z ∈ LinearMap.ker g := by
      change g z = 0
      exact Subsingleton.elim _ _
    rw [← hfg] at hz
    exact hz
  let e : Y ≃ₗ[R] Z := LinearEquiv.ofBijective f ⟨hf, hsurj⟩
  refine ⟨α.comp e.symm.toLinearMap, ?_⟩
  ext y
  change α (e.symm (e y)) = α y
  rw [e.symm_apply_apply]

private lemma isExtZero_of_filtration {R I X : Type u} [Ring R]
    [AddCommGroup I] [Module R I] [AddCommGroup X] [Module R X]
    (m : ℕ) (F : Fin (m + 1) → Submodule R X)
    (h0 : F 0 = ⊥) (hm : F ⟨m, Nat.lt_succ_self m⟩ = ⊤) (hmono : Monotone F)
    (hstep : ∀ r : Fin m,
      isExtZero R I (F r.succ ⧸ (F r.castSucc).comap (F r.succ).subtype)) :
    isExtZero R I X := by
  have hind : ∀ (k : ℕ) (hk : k ≤ m), isExtZero R I (F ⟨k, Nat.lt_succ_of_le hk⟩) := by
    intro k
    induction k with
    | zero =>
      intro _
      have : Subsingleton (F ⟨0, Nat.zero_lt_succ m⟩) := by
        refine ⟨fun a b => ?_⟩
        apply Subtype.ext
        have ha : a.1 ∈ (⊥ : Submodule R X) := h0 ▸ a.2
        have hb : b.1 ∈ (⊥ : Submodule R X) := h0 ▸ b.2
        rw [Submodule.mem_bot] at ha hb
        rw [ha, hb]
      exact isExtZero_of_subsingleton
    | succ k ih =>
      intro hk
      let r : Fin m := ⟨k, hk⟩
      have hle : F r.castSucc ≤ F r.succ := hmono (Fin.castSucc_le_succ r)
      let inc : F r.castSucc →ₗ[R] F r.succ := Submodule.inclusion hle
      let q := (F r.castSucc).comap (F r.succ).subtype
      have hinc_inj : Function.Injective inc := Submodule.inclusion_injective hle
      have hrange : LinearMap.range inc = LinearMap.ker q.mkQ := by
        rw [Submodule.ker_mkQ]
        ext ⟨x, hx⟩
        constructor
        · rintro ⟨⟨y, hy⟩, h⟩
          have hyx : y = x := congr_arg Subtype.val h
          change x ∈ F r.castSucc
          rw [← hyx]
          exact hy
        · intro hx'
          exact ⟨⟨x, hx'⟩, rfl⟩
      exact isExtZero_of_ext inc q.mkQ hinc_inj (Submodule.mkQ_surjective q) hrange
        (ih (Nat.le_of_succ_le hk)) (hstep r)
  have htop : isExtZero R I (F ⟨m, Nat.lt_succ_self m⟩) := hind m (le_refl m)
  refine isExtZero_of_directSummand ?_ htop
  refine ⟨{ toFun := fun x => ⟨x, hm.symm ▸ Submodule.mem_top⟩
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl },
          (F ⟨m, Nat.lt_succ_self m⟩).subtype, ?_⟩
  ext x
  rfl

private lemma isExtZero_of_surj_ext {R I P X : Type u} [Ring R]
    [AddCommGroup I] [Module R I]
    [AddCommGroup P] [Module R P] [AddCommGroup X] [Module R X]
    (π : P →ₗ[R] X) (hπ : Function.Surjective π)
    (hP : isExtZero R I P)
    (hker : ∀ γ : LinearMap.ker π →ₗ[R] I, ∃ η : P →ₗ[R] I, η.comp (LinearMap.ker π).subtype = γ) :
    isExtZero R I X := by
  intro Y Z _ _ _ _ f g hf hg hfg α
  let Z' : Submodule R (Z × P) :=
    LinearMap.ker (g.comp (LinearMap.fst R Z P) - π.comp (LinearMap.snd R Z P))
  let f' : Y →ₗ[R] Z' :=
    { toFun := fun y =>
        ⟨(f y, 0), by
          change g (f y) - π 0 = 0
          have hy : f y ∈ LinearMap.ker g := by rw [← hfg]; exact ⟨y, rfl⟩
          simp [LinearMap.mem_ker.mp hy]⟩
      map_add' := fun y₁ y₂ => by ext <;> simp
      map_smul' := fun c y => by ext <;> simp }
  let g' : Z' →ₗ[R] P := (LinearMap.snd R Z P).comp Z'.subtype
  have hf' : Function.Injective f' := by
    intro y₁ y₂ h
    exact hf (congr_arg (fun q : Z' => q.1.1) h)
  have hg' : Function.Surjective g' := by
    intro p
    obtain ⟨z, hz⟩ := hg (π p)
    exact ⟨⟨(z, p), by change g z - π p = 0; simp [hz]⟩, rfl⟩
  have hfg' : LinearMap.range f' = LinearMap.ker g' := by
    ext ⟨⟨z, p⟩, hmem⟩
    constructor
    · rintro ⟨y, hy⟩
      exact (congr_arg (fun q : Z' => q.1.2) hy).symm
    · intro hp
      change p = 0 at hp
      have hzker : z ∈ LinearMap.ker g := by
        change g z - π p = 0 at hmem
        rw [hp, map_zero, sub_zero] at hmem
        exact hmem
      rw [← hfg] at hzker
      obtain ⟨y, hy⟩ := hzker
      refine ⟨y, ?_⟩
      ext
      · exact hy
      · exact hp.symm
  obtain ⟨β', hβ'⟩ := hP Y Z' f' g' hf' hg' hfg' α
  let κ : LinearMap.ker π →ₗ[R] Z' :=
    { toFun := fun p => ⟨(0, p.1), by change g 0 - π p.1 = 0; simp [LinearMap.mem_ker.mp p.2]⟩
      map_add' := fun p₁ p₂ => by ext <;> simp
      map_smul' := fun c p => by ext <;> simp }
  obtain ⟨η, hη⟩ := hker (β'.comp κ)
  let δ : Z' →ₗ[R] I := β' - η.comp g'
  have hδ_indep : ∀ (z : Z) (p₁ p₂ : P) (h₁ : (z, p₁) ∈ Z') (h₂ : (z, p₂) ∈ Z'),
      δ ⟨(z, p₁), h₁⟩ = δ ⟨(z, p₂), h₂⟩ := by
    intro z p₁ p₂ h₁ h₂
    have hdiff : p₁ - p₂ ∈ LinearMap.ker π := by
      change g z - π p₁ = 0 at h₁
      change g z - π p₂ = 0 at h₂
      change π (p₁ - p₂) = 0
      rw [map_sub]
      rw [sub_eq_zero] at h₁ h₂
      rw [← h₁, ← h₂, sub_self]
    have hsub : (⟨(z, p₁), h₁⟩ : Z') - ⟨(z, p₂), h₂⟩ = κ ⟨p₁ - p₂, hdiff⟩ := by
      ext
      · simp [κ]
      · simp [κ]
    apply sub_eq_zero.mp
    rw [← map_sub, hsub]
    change β' (κ ⟨p₁ - p₂, hdiff⟩) - η (p₁ - p₂) = 0
    have h1 := LinearMap.congr_fun hη ⟨p₁ - p₂, hdiff⟩
    simp only [LinearMap.comp_apply, Submodule.coe_subtype] at h1
    rw [h1, sub_self]
  let liftZ : Z → Z' := fun z =>
    ⟨(z, Classical.choose (hπ (g z))), by
      change g z - π (Classical.choose (hπ (g z))) = 0
      rw [Classical.choose_spec (hπ (g z)), sub_self]⟩
  let β : Z →ₗ[R] I :=
    { toFun := fun z => δ (liftZ z)
      map_add' := fun z₁ z₂ => by
        rw [← map_add]
        exact hδ_indep (z₁ + z₂) _ _ (liftZ (z₁ + z₂)).2 (liftZ z₁ + liftZ z₂).2
      map_smul' := fun c z => by
        rw [← map_smul]
        exact hδ_indep (c • z) _ _ (liftZ (c • z)).2 (c • liftZ z).2 }
  refine ⟨β, ?_⟩
  ext y
  change δ (liftZ (f y)) = α y
  rw [hδ_indep (f y) _ 0 (liftZ (f y)).2 (f' y).2]
  change β' (f' y) - η 0 = α y
  rw [map_zero, sub_zero]
  exact LinearMap.congr_fun hβ' y

private lemma isExtZero_finsupp {R I S : Type u} [Ring R]
    [AddCommGroup I] [Module R I] :
    isExtZero R I (S →₀ R) := by
  intro Y Z _ _ _ _ f g hf hg hfg α
  let σ : (S →₀ R) →ₗ[R] Z :=
    Finsupp.linearCombination R (fun s => Classical.choose (hg (Finsupp.single s 1)))
  have hgσ : g.comp σ = LinearMap.id := by
    ext s
    simp [σ, Classical.choose_spec (hg (Finsupp.single s 1))]
  have hker : ∀ z : Z, ∃ y : Y, f y = z - σ (g z) := by
    intro z
    have hmem : z - σ (g z) ∈ LinearMap.ker g := by
      change g (z - σ (g z)) = 0
      rw [map_sub]
      have h := LinearMap.congr_fun hgσ (g z)
      simp only [LinearMap.comp_apply, LinearMap.id_apply] at h
      rw [h, sub_self]
    rw [← hfg] at hmem
    exact hmem
  let ρ : Z →ₗ[R] Y :=
    { toFun := fun z => Classical.choose (hker z)
      map_add' := fun z₁ z₂ => by
        apply hf
        rw [Classical.choose_spec (hker (z₁ + z₂)), map_add f,
          Classical.choose_spec (hker z₁), Classical.choose_spec (hker z₂),
          map_add g, map_add σ]
        abel
      map_smul' := fun c z => by
        apply hf
        rw [Classical.choose_spec (hker (c • z))]
        change c • z - σ (g (c • z)) = f (c • Classical.choose (hker z))
        rw [map_smul f, Classical.choose_spec (hker z), map_smul g, map_smul σ, smul_sub] }
  refine ⟨α.comp ρ, ?_⟩
  ext y
  change α (ρ (f y)) = α y
  congr 1
  apply hf
  change f (Classical.choose (hker (f y))) = f y
  rw [Classical.choose_spec (hker (f y))]
  have hgf : g (f y) = 0 := by
    have hy : f y ∈ LinearMap.ker g := by rw [← hfg]; exact ⟨y, rfl⟩
    exact LinearMap.mem_ker.mp hy
  rw [hgf, map_zero, sub_zero]

private lemma isExtZero_pureTensor_aux {k A B I M N : Type u} [Field k]
    [Ring A] [Ring B] [Algebra k A] [Algebra k B]
    [AddCommGroup I] [Module (A ⊗[k] B) I]
    [AddCommGroup M] [Module A M] [Module k M] [IsScalarTower k A M]
    [AddCommGroup N] [Module B N] [Module k N] [IsScalarTower k B N]
    [Module (A ⊗[k] B) (M ⊗[k] N)]
    (hact : ∀ (a : A) (b : B) (m : M) (n : N), (a ⊗ₜ[k] b) • (m ⊗ₜ[k] n) = (a • m) ⊗ₜ[k] (b • n))
    (hI : @isInjectiveMod B _ I _
      (Module.compHom I (Algebra.TensorProduct.includeRight (R := k) (A := A) (B := B)).toRingHom))
    (hHom : isHomAInjective k A B I N) :
    isExtZero (A ⊗[k] B) I (M ⊗[k] N) := by
  let mkABMod : Unit → ∀ {P Q : Type u} [AddCommGroup P] [Module A P] [Module k P] [IsScalarTower k A P]
      [AddCommGroup Q] [Module B Q] [Module k Q] [IsScalarTower k B Q],
      Module (A ⊗[k] B) (P ⊗[k] Q) := by
    intro _ P Q _ _ _ _ _ _ _ _
    let act : B → ((P ⊗[k] Q) →ₗ[k] (P ⊗[k] Q)) :=
      fun b => TensorProduct.map (LinearMap.id : P →ₗ[k] P) (Algebra.lsmul k k Q b)
    let _ : Module B (P ⊗[k] Q) :=
      { smul := fun b t => act b t
        one_smul := fun t => by
          induction t using TensorProduct.induction_on with
          | zero => exact (act 1).map_zero
          | tmul p q =>
            change p ⊗ₜ[k] ((1 : B) • q) = p ⊗ₜ[k] q
            rw [one_smul]
          | add t₁ t₂ h₁ h₂ =>
            change act 1 (t₁ + t₂) = t₁ + t₂
            rw [(act 1).map_add]
            exact congrArg₂ (· + ·) h₁ h₂
        mul_smul := fun b₁ b₂ t => by
          induction t using TensorProduct.induction_on with
          | zero =>
            change act (b₁ * b₂) 0 = act b₁ (act b₂ 0)
            rw [(act (b₁ * b₂)).map_zero, (act b₂).map_zero, (act b₁).map_zero]
          | tmul p q =>
            change p ⊗ₜ[k] ((b₁ * b₂) • q) = p ⊗ₜ[k] (b₁ • (b₂ • q))
            rw [mul_smul]
          | add t₁ t₂ h₁ h₂ =>
            change act (b₁ * b₂) (t₁ + t₂) = act b₁ (act b₂ (t₁ + t₂))
            rw [(act (b₁ * b₂)).map_add, (act b₂).map_add, (act b₁).map_add]
            exact congrArg₂ (· + ·) h₁ h₂
        smul_zero := fun b => (act b).map_zero
        smul_add := fun b t₁ t₂ => (act b).map_add t₁ t₂
        add_smul := fun b₁ b₂ t => by
          induction t using TensorProduct.induction_on with
          | zero =>
            change act (b₁ + b₂) 0 = act b₁ 0 + act b₂ 0
            rw [(act (b₁ + b₂)).map_zero, (act b₁).map_zero, (act b₂).map_zero, add_zero]
          | tmul p q =>
            change p ⊗ₜ[k] ((b₁ + b₂) • q) = p ⊗ₜ[k] (b₁ • q) + p ⊗ₜ[k] (b₂ • q)
            rw [add_smul, TensorProduct.tmul_add]
          | add t₁ t₂ h₁ h₂ =>
            change act (b₁ + b₂) (t₁ + t₂) = act b₁ (t₁ + t₂) + act b₂ (t₁ + t₂)
            rw [(act (b₁ + b₂)).map_add, (act b₁).map_add, (act b₂).map_add]
            change act (b₁ + b₂) t₁ + act (b₁ + b₂) t₂ = _
            rw [show act (b₁ + b₂) t₁ = act b₁ t₁ + act b₂ t₁ from h₁,
              show act (b₁ + b₂) t₂ = act b₁ t₂ + act b₂ t₂ from h₂]
            abel
        zero_smul := fun t => by
          induction t using TensorProduct.induction_on with
          | zero => exact (act 0).map_zero
          | tmul p q =>
            change p ⊗ₜ[k] ((0 : B) • q) = 0
            simp
          | add t₁ t₂ h₁ h₂ =>
            change act 0 (t₁ + t₂) = 0
            rw [(act 0).map_add, show act 0 t₁ = 0 from h₁, show act 0 t₂ = 0 from h₂, add_zero] }
    have _ : IsScalarTower k B (P ⊗[k] Q) := by
      refine ⟨fun c b t => ?_⟩
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul p q =>
        change p ⊗ₜ[k] ((c • b) • q) = c • (p ⊗ₜ[k] (b • q))
        rw [smul_assoc, TensorProduct.tmul_smul]
      | add t₁ t₂ h₁ h₂ =>
        simp only [smul_add] at h₁ h₂ ⊢
        rw [h₁, h₂]
    have _ : SMulCommClass A B (P ⊗[k] Q) := by
      refine ⟨fun a b t => ?_⟩
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul p q => rfl
      | add t₁ t₂ h₁ h₂ =>
        simp only [smul_add] at h₁ h₂ ⊢
        rw [h₁, h₂]
    exact TensorProduct.Algebra.module
  let _ : Module B I :=
    Module.compHom I (Algebra.TensorProduct.includeRight (R := k) (A := A) (B := B)).toRingHom
  let _ : Module k I := Module.compHom I (algebraMap k (A ⊗[k] B))
  have hkI : ∀ (c : k) (v : I), c • v = (algebraMap k (A ⊗[k] B) c) • v := fun _ _ => rfl
  let F₁ := M →₀ A
  let F₂ := N →₀ B
  let _ : Module (A ⊗[k] B) (F₁ ⊗[k] F₂) := mkABMod ()
  let _ : Module (A ⊗[k] B) (F₁ ⊗[k] N) := mkABMod ()
  -- Step 1a: F₁ ⊗[k] F₂ is a direct summand of (M × N) →₀ (A ⊗[k] B)
  have hF1F2 : isExtZero (A ⊗[k] B) I (F₁ ⊗[k] F₂) := by
    let rMap : ((M × N) →₀ (A ⊗[k] B)) →ₗ[A ⊗[k] B] (F₁ ⊗[k] F₂) :=
      Finsupp.linearCombination (A ⊗[k] B)
        (fun p : M × N => (Finsupp.single p.1 (1 : A)) ⊗ₜ[k] (Finsupp.single p.2 (1 : B)))
    let sMapK : (F₁ ⊗[k] F₂) →ₗ[k] ((M × N) →₀ (A ⊗[k] B)) :=
      TensorProduct.lift
        (LinearMap.mk₂ k
          (fun (x : F₁) (y : F₂) =>
            x.sum fun m a => y.sum fun n b => Finsupp.single (m, n) (a ⊗ₜ[k] b))
          (fun x₁ x₂ y => by
            classical
            rw [Finsupp.sum_add_index']
            · intro m; simp
            · intro m a₁ a₂
              simp only [Finsupp.sum]
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun n _ => ?_
              rw [TensorProduct.add_tmul, Finsupp.single_add])
          (fun c x y => by
            classical
            rw [Finsupp.sum_smul_index' (by intro m; simp), Finsupp.smul_sum]
            refine Finset.sum_congr rfl fun m _ => ?_
            dsimp only
            rw [Finsupp.smul_sum]
            refine Finset.sum_congr rfl fun n _ => ?_
            dsimp only
            rw [Finsupp.smul_single, TensorProduct.smul_tmul'])
          (fun x y₁ y₂ => by
            classical
            rw [Finsupp.sum, Finsupp.sum, Finsupp.sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun m _ => ?_
            rw [Finsupp.sum_add_index']
            · intro n; simp
            · intro n b₁ b₂
              rw [TensorProduct.tmul_add, Finsupp.single_add])
          (fun c x y => by
            classical
            rw [Finsupp.smul_sum]
            refine Finset.sum_congr rfl fun m _ => ?_
            dsimp only
            rw [Finsupp.sum_smul_index' (by intro n; simp), Finsupp.smul_sum]
            refine Finset.sum_congr rfl fun n _ => ?_
            dsimp only
            rw [TensorProduct.tmul_smul, Finsupp.smul_single]))
    have hsMap_smul : ∀ (ab : A ⊗[k] B) (t : F₁ ⊗[k] F₂), sMapK (ab • t) = ab • sMapK t := by
      intro ab t
      induction ab using TensorProduct.induction_on with
      | zero => simp
      | tmul a b =>
        induction t using TensorProduct.induction_on with
        | zero => simp
        | tmul x y =>
          change sMapK ((a • x) ⊗ₜ[k] (b • y)) = (a ⊗ₜ[k] b) • sMapK (x ⊗ₜ[k] y)
          classical
          simp only [sMapK, TensorProduct.lift.tmul, LinearMap.mk₂_apply]
          rw [Finsupp.sum_smul_index' (by intro m; simp), Finsupp.smul_sum]
          refine Finset.sum_congr rfl fun m _ => ?_
          dsimp only
          rw [Finsupp.sum_smul_index' (by intro n; simp), Finsupp.smul_sum]
          refine Finset.sum_congr rfl fun n _ => ?_
          dsimp only
          rw [Finsupp.smul_single, smul_eq_mul, smul_eq_mul, smul_eq_mul,
            Algebra.TensorProduct.tmul_mul_tmul]
        | add t₁ t₂ h₁ h₂ => simp [smul_add, map_add, h₁, h₂]
      | add ab₁ ab₂ h₁ h₂ => simp [add_smul, map_add, h₁, h₂]
    let sMap : (F₁ ⊗[k] F₂) →ₗ[A ⊗[k] B] ((M × N) →₀ (A ⊗[k] B)) :=
      { toFun := sMapK
        map_add' := sMapK.map_add
        map_smul' := hsMap_smul }
    have hrs : rMap.comp sMap = LinearMap.id := by
      apply LinearMap.ext
      intro t
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul x y =>
        change rMap (sMapK (x ⊗ₜ[k] y)) = x ⊗ₜ[k] y
        simp only [sMapK, TensorProduct.lift.tmul, LinearMap.mk₂_apply]
        classical
        conv_rhs => rw [← Finsupp.sum_single x, ← Finsupp.sum_single y]
        simp only [Finsupp.sum, map_sum, TensorProduct.sum_tmul]
        simp_rw [TensorProduct.tmul_sum]
        refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
        simp only [rMap, Finsupp.linearCombination_single]
        change (x m • Finsupp.single m (1 : A)) ⊗ₜ[k] (y n • Finsupp.single n (1 : B)) = _
        simp [Finsupp.smul_single]
      | add t₁ t₂ h₁ h₂ =>
        simp only [LinearMap.comp_apply, LinearMap.id_apply, map_add] at h₁ h₂ ⊢
        rw [h₁, h₂]
    exact isExtZero_of_directSummand ⟨sMap, rMap, hrs⟩ isExtZero_finsupp
  -- Step 1b: F₁ ⊗[k] N is I-acyclic via π₂ : F₂ → N and hI
  let π₂ : F₂ →ₗ[B] N := Finsupp.linearCombination B id
  have hπ₂ : Function.Surjective π₂ := fun n => ⟨Finsupp.single n 1, by dsimp [π₂]; rw [Finsupp.linearCombination_single, one_smul]; rfl⟩
  let p2K : (F₁ ⊗[k] F₂) →ₗ[k] (F₁ ⊗[k] N) :=
    TensorProduct.map LinearMap.id (π₂.restrictScalars k)
  have hp2_smul : ∀ (ab : A ⊗[k] B) (t : F₁ ⊗[k] F₂), p2K (ab • t) = ab • p2K t := by
    intro ab t
    induction ab using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul x y =>
        change (a • x) ⊗ₜ[k] π₂ (b • y) = (a • x) ⊗ₜ[k] (b • π₂ y)
        rw [map_smul]
      | add t₁ t₂ h₁ h₂ => simp [smul_add, map_add, h₁, h₂]
    | add ab₁ ab₂ h₁ h₂ => simp [add_smul, map_add, h₁, h₂]
  let p2 : (F₁ ⊗[k] F₂) →ₗ[A ⊗[k] B] (F₁ ⊗[k] N) :=
    { toFun := p2K, map_add' := p2K.map_add, map_smul' := hp2_smul }
  have hp2_surj : Function.Surjective p2 := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => exact ⟨0, map_zero _⟩
    | tmul x n =>
      obtain ⟨y, hy⟩ := hπ₂ n
      exact ⟨x ⊗ₜ[k] y, by change x ⊗ₜ[k] π₂ y = x ⊗ₜ[k] n; rw [hy]⟩
    | add t₁ t₂ h₁ h₂ =>
      obtain ⟨u₁, hu₁⟩ := h₁
      obtain ⟨u₂, hu₂⟩ := h₂
      exact ⟨u₁ + u₂, by rw [map_add, hu₁, hu₂]⟩
  have hF1N : isExtZero (A ⊗[k] B) I (F₁ ⊗[k] N) := by
    refine isExtZero_of_surj_ext p2 hp2_surj hF1F2 ?_
    intro γ
    let K₂ : Submodule B F₂ := LinearMap.ker π₂
    have hγm : ∀ m : M, ∃ ηm : F₂ →ₗ[B] I,
        ∀ y : K₂, ηm y.1 = γ ⟨Finsupp.single m (1 : A) ⊗ₜ[k] y.1, by
          change Finsupp.single m (1 : A) ⊗ₜ[k] π₂ y.1 = 0
          rw [LinearMap.mem_ker.mp y.2, TensorProduct.tmul_zero]⟩ := by
      intro m
      let γm : K₂ →ₗ[B] I :=
        { toFun := fun y => γ ⟨Finsupp.single m (1 : A) ⊗ₜ[k] y.1, by
            change Finsupp.single m (1 : A) ⊗ₜ[k] π₂ y.1 = 0
            rw [LinearMap.mem_ker.mp y.2, TensorProduct.tmul_zero]⟩
          map_add' := fun y₁ y₂ => by
            rw [← map_add]
            congr 1
            apply Subtype.ext
            exact TensorProduct.tmul_add _ _ _
          map_smul' := fun b y => by
            have hsm : ((1 : A) ⊗ₜ[k] b) •
                (⟨Finsupp.single m (1 : A) ⊗ₜ[k] y.1, by
                  change Finsupp.single m (1 : A) ⊗ₜ[k] π₂ y.1 = 0
                  rw [LinearMap.mem_ker.mp y.2, TensorProduct.tmul_zero]⟩ : LinearMap.ker p2) =
                ⟨Finsupp.single m (1 : A) ⊗ₜ[k] (b • y.1), by
                  change Finsupp.single m (1 : A) ⊗ₜ[k] π₂ (b • y.1) = 0
                  rw [map_smul, LinearMap.mem_ker.mp y.2, smul_zero, TensorProduct.tmul_zero]⟩ := by
              apply Subtype.ext
              change ((1 : A) • Finsupp.single m (1 : A)) ⊗ₜ[k] (b • y.1) = _
              rw [one_smul]
            have := map_smul γ ((1 : A) ⊗ₜ[k] b) ⟨Finsupp.single m (1 : A) ⊗ₜ[k] y.1, by
              change Finsupp.single m (1 : A) ⊗ₜ[k] π₂ y.1 = 0
              rw [LinearMap.mem_ker.mp y.2, TensorProduct.tmul_zero]⟩
            rw [hsm] at this
            exact this }
      obtain ⟨ηm, hηm⟩ := hI K₂ F₂ K₂.subtype Subtype.val_injective γm
      exact ⟨ηm, fun y => LinearMap.congr_fun hηm y⟩
    let ηm : M → (F₂ →ₗ[B] I) := fun m => Classical.choose (hγm m)
    have hηm_spec : ∀ (m : M) (y : K₂), ηm m y.1 = γ ⟨Finsupp.single m (1 : A) ⊗ₜ[k] y.1, by
        change Finsupp.single m (1 : A) ⊗ₜ[k] π₂ y.1 = 0
        rw [LinearMap.mem_ker.mp y.2, TensorProduct.tmul_zero]⟩ :=
      fun m => Classical.choose_spec (hγm m)
    let ηK : (F₁ ⊗[k] F₂) →ₗ[k] I :=
      TensorProduct.lift
        (LinearMap.mk₂ k
          (fun (x : F₁) (y : F₂) => x.sum fun m a => (a ⊗ₜ[k] (1 : B)) • ηm m y)
          (fun x₁ x₂ y => by
            classical
            rw [Finsupp.sum_add_index']
            · intro m; simp
            · intro m a₁ a₂; rw [TensorProduct.add_tmul, add_smul])
          (fun c x y => by
            classical
            rw [Finsupp.sum_smul_index' (by intro m; simp)]
            simp only [Finsupp.sum]
            rw [Finset.smul_sum]
            refine Finset.sum_congr rfl fun m _ => ?_
            rw [hkI, smul_smul, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
              TensorProduct.smul_tmul'])
          (fun x y₁ y₂ => by
            classical
            simp only [Finsupp.sum]
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun m _ => ?_
            rw [map_add, smul_add])
          (fun c x y => by
            classical
            simp only [Finsupp.sum]
            rw [Finset.smul_sum]
            refine Finset.sum_congr rfl fun m _ => ?_
            have hcy : c • y = (algebraMap k B c) • y := (algebraMap_smul B c y).symm
            rw [hcy, map_smul, hkI, smul_smul]
            change (x m ⊗ₜ[k] (1 : B)) • (((1 : A) ⊗ₜ[k] algebraMap k B c) • ηm m y) =
              (algebraMap k (A ⊗[k] B) c * (x m ⊗ₜ[k] (1 : B))) • ηm m y
            rw [smul_smul]
            congr 1
            rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul,
              Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_smul,
              Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]))
    have hη_smul : ∀ (ab : A ⊗[k] B) (t : F₁ ⊗[k] F₂), ηK (ab • t) = ab • ηK t := by
      intro ab t
      induction ab using TensorProduct.induction_on with
      | zero => simp
      | tmul a b =>
        induction t using TensorProduct.induction_on with
        | zero => simp
        | tmul x y =>
          change ηK ((a • x) ⊗ₜ[k] (b • y)) = (a ⊗ₜ[k] b) • ηK (x ⊗ₜ[k] y)
          classical
          simp only [ηK, TensorProduct.lift.tmul, LinearMap.mk₂_apply]
          rw [Finsupp.sum_smul_index' (by intro m; simp)]
          simp only [Finsupp.sum]
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [map_smul, smul_smul]
          change ((a * x m) ⊗ₜ[k] (1 : B)) • (((1 : A) ⊗ₜ[k] b) • ηm m y) =
            ((a ⊗ₜ[k] b) * (x m ⊗ₜ[k] (1 : B))) • ηm m y
          rw [smul_smul]
          congr 1
          rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
            mul_one, one_mul, mul_one]
        | add t₁ t₂ h₁ h₂ => simp [smul_add, map_add, h₁, h₂]
      | add ab₁ ab₂ h₁ h₂ => simp [add_smul, map_add, h₁, h₂]
    let η : (F₁ ⊗[k] F₂) →ₗ[A ⊗[k] B] I :=
      { toFun := ηK, map_add' := ηK.map_add, map_smul' := hη_smul }
    refine ⟨η, ?_⟩
    -- Use k-linear splitting of π₂ : F₂ → N to decompose any t ∈ ker p2 into F₁ ⊗[k] K₂
    let bN := Module.Basis.ofVectorSpace k N
    let sec₂ : N →ₗ[k] F₂ := bN.constr k (fun i => Classical.choose (hπ₂ (bN i)))
    have hsec₂ : (π₂.restrictScalars k).comp sec₂ = LinearMap.id := by
      apply bN.ext
      intro i
      simp only [LinearMap.comp_apply, LinearMap.id_apply, LinearMap.coe_restrictScalars, sec₂,
        Module.Basis.constr_basis]
      exact Classical.choose_spec (hπ₂ (bN i))
    let proj₂ : F₂ →ₗ[k] K₂ :=
      { toFun := fun y =>
          ⟨y - sec₂ (π₂ y), by
            change π₂ (y - sec₂ (π₂ y)) = 0
            rw [map_sub]
            have h := LinearMap.congr_fun hsec₂ (π₂ y)
            simp only [LinearMap.comp_apply, LinearMap.id_apply, LinearMap.coe_restrictScalars] at h
            rw [h, sub_self]⟩
        map_add' := fun y₁ y₂ => by apply Subtype.ext; simp [map_add]; abel
        map_smul' := fun c y => by
          apply Subtype.ext
          change c • y - sec₂ (π₂ (c • y)) = c • (y - sec₂ (π₂ y))
          have hπc : π₂ (c • y) = c • π₂ y := by
            rw [← algebraMap_smul B c y, map_smul, algebraMap_smul]
          rw [hπc, map_smul, smul_sub] }
    have hη_on_K2 : ∀ (x : M →₀ A) (y : K₂),
        η (x ⊗ₜ[k] (y.1 : N →₀ B)) = γ ⟨x ⊗ₜ[k] (y.1 : N →₀ B), by
          change x ⊗ₜ[k] π₂ y.1 = 0
          rw [LinearMap.mem_ker.mp y.2, TensorProduct.tmul_zero]⟩ := by
      intro x y
      classical
      change (x.sum fun m a => (a ⊗ₜ[k] (1 : B)) • ηm m y.1) = _
      have hsum : (⟨x ⊗ₜ[k] y.1, by
          change x ⊗ₜ[k] π₂ y.1 = 0
          rw [LinearMap.mem_ker.mp y.2, TensorProduct.tmul_zero]⟩ : LinearMap.ker p2) =
          x.sum fun m a => (a ⊗ₜ[k] (1 : B)) •
            ⟨Finsupp.single m (1 : A) ⊗ₜ[k] y.1, by
              change Finsupp.single m (1 : A) ⊗ₜ[k] π₂ y.1 = 0
              rw [LinearMap.mem_ker.mp y.2, TensorProduct.tmul_zero]⟩ := by
        apply Subtype.ext
        rw [Finsupp.sum, Submodule.coe_sum]
        dsimp only
        conv_lhs => rw [← Finsupp.sum_single x]
        rw [Finsupp.sum, TensorProduct.sum_tmul]
        refine Finset.sum_congr rfl fun m _ => ?_
        change Finsupp.single m (x m) ⊗ₜ[k] (y.1 : N →₀ B) = (x m • Finsupp.single m (1 : A)) ⊗ₜ[k] ((1 : B) • (y.1 : N →₀ B))
        rw [Finsupp.smul_single, smul_eq_mul, mul_one, one_smul]
      conv_rhs => rw [hsum]
      rw [Finsupp.sum, Finsupp.sum, map_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [map_smul, hηm_spec m y]
    -- Lift K₂ → ker p2 as a k-linear map F₁ ⊗[k] K₂ → ker p2
    let inclK2 : (F₁ ⊗[k] K₂) →ₗ[k] (F₁ ⊗[k] F₂) :=
      TensorProduct.map LinearMap.id (K₂.subtype.restrictScalars k)
    have hmemK2 : ∀ u : F₁ ⊗[k] K₂, inclK2 u ∈ LinearMap.ker p2 := by
      intro u
      induction u using TensorProduct.induction_on with
      | zero => simp
      | tmul x y =>
        change x ⊗ₜ[k] π₂ y.1 = 0
        rw [LinearMap.mem_ker.mp y.2, TensorProduct.tmul_zero]
      | add u₁ u₂ h₁ h₂ =>
        rw [map_add]
        exact Submodule.add_mem _ h₁ h₂
    have hη_eq_γ : ∀ u : F₁ ⊗[k] K₂, η (inclK2 u) = γ ⟨inclK2 u, hmemK2 u⟩ := by
      intro u
      induction u using TensorProduct.induction_on with
      | zero =>
        rw [show (⟨inclK2 0, hmemK2 0⟩ : LinearMap.ker p2) = 0 from Subtype.ext (map_zero inclK2),
          map_zero, map_zero, map_zero]
      | tmul x y => exact hη_on_K2 x y
      | add u₁ u₂ h₁ h₂ =>
        have hadd : (⟨inclK2 (u₁ + u₂), hmemK2 (u₁ + u₂)⟩ : LinearMap.ker p2) =
            ⟨inclK2 u₁, hmemK2 u₁⟩ + ⟨inclK2 u₂, hmemK2 u₂⟩ := by
          apply Subtype.ext
          exact map_add inclK2 u₁ u₂
        rw [hadd, map_add, map_add, map_add, h₁, h₂]
    have hdecomp : ∀ t : F₁ ⊗[k] F₂,
        t = inclK2 (TensorProduct.map LinearMap.id proj₂ t) +
            TensorProduct.map LinearMap.id sec₂ (p2 t) := by
      intro t
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul x y =>
        change x ⊗ₜ[k] y = x ⊗ₜ[k] (y - sec₂ (π₂ y)) + x ⊗ₜ[k] sec₂ (π₂ y)
        rw [← TensorProduct.tmul_add, sub_add_cancel]
      | add t₁ t₂ h₁ h₂ =>
        simp only [map_add]
        conv_lhs => rw [h₁, h₂]
        abel
    ext ⟨t, ht⟩
    have ht0 : p2 t = 0 := LinearMap.mem_ker.mp ht
    have hteq : t = inclK2 (TensorProduct.map LinearMap.id proj₂ t) := by
      have hd := hdecomp t
      rw [ht0, map_zero, add_zero] at hd
      exact hd
    have hsub : (⟨t, ht⟩ : LinearMap.ker p2) =
        ⟨inclK2 (TensorProduct.map LinearMap.id proj₂ t), hmemK2 _⟩ :=
      Subtype.ext hteq
    change η t = γ ⟨t, ht⟩
    rw [hsub]
    conv_lhs => rw [hteq]
    exact hη_eq_γ _
  -- Step 1c: M ⊗[k] N is I-acyclic via π₁ : F₁ → M and hHom
  let π₁ : F₁ →ₗ[A] M := Finsupp.linearCombination A id
  have hπ₁ : Function.Surjective π₁ := fun m => ⟨Finsupp.single m 1, by dsimp [π₁]; rw [Finsupp.linearCombination_single, one_smul]; rfl⟩
  let p1K : (F₁ ⊗[k] N) →ₗ[k] (M ⊗[k] N) :=
    TensorProduct.map (π₁.restrictScalars k) LinearMap.id
  have hp1_smul : ∀ (ab : A ⊗[k] B) (t : F₁ ⊗[k] N), p1K (ab • t) = ab • p1K t := by
    intro ab t
    induction ab using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul x n =>
        change π₁ (a • x) ⊗ₜ[k] (b • n) = (a ⊗ₜ[k] b) • (π₁ x ⊗ₜ[k] n)
        rw [hact, map_smul]
      | add t₁ t₂ h₁ h₂ => simp [smul_add, map_add, h₁, h₂]
    | add ab₁ ab₂ h₁ h₂ => simp [add_smul, map_add, h₁, h₂]
  let p1 : (F₁ ⊗[k] N) →ₗ[A ⊗[k] B] (M ⊗[k] N) :=
    { toFun := p1K, map_add' := p1K.map_add, map_smul' := hp1_smul }
  have hp1_surj : Function.Surjective p1 := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => exact ⟨0, map_zero _⟩
    | tmul m n =>
      obtain ⟨x, hx⟩ := hπ₁ m
      exact ⟨x ⊗ₜ[k] n, by change π₁ x ⊗ₜ[k] n = m ⊗ₜ[k] n; rw [hx]⟩
    | add t₁ t₂ h₁ h₂ =>
      obtain ⟨u₁, hu₁⟩ := h₁
      obtain ⟨u₂, hu₂⟩ := h₂
      exact ⟨u₁ + u₂, by rw [map_add, hu₁, hu₂]⟩
  refine isExtZero_of_surj_ext p1 hp1_surj hF1N ?_
  intro γ
  let K₁ : Submodule A F₁ := LinearMap.ker π₁
  let α : K₁ →+ (N →ₗ[B] I) :=
    { toFun := fun x =>
        { toFun := fun n => γ ⟨x.1 ⊗ₜ[k] n, by
            change π₁ x.1 ⊗ₜ[k] n = 0
            rw [LinearMap.mem_ker.mp x.2, TensorProduct.zero_tmul]⟩
          map_add' := fun n₁ n₂ => by
            rw [← map_add]
            congr 1
            apply Subtype.ext
            exact TensorProduct.tmul_add _ _ _
          map_smul' := fun b n => by
            have hsm : ((1 : A) ⊗ₜ[k] b) •
                (⟨x.1 ⊗ₜ[k] n, by
                  change π₁ x.1 ⊗ₜ[k] n = 0
                  rw [LinearMap.mem_ker.mp x.2, TensorProduct.zero_tmul]⟩ : LinearMap.ker p1) =
                ⟨x.1 ⊗ₜ[k] (b • n), by
                  change π₁ x.1 ⊗ₜ[k] (b • n) = 0
                  rw [LinearMap.mem_ker.mp x.2, TensorProduct.zero_tmul]⟩ := by
              apply Subtype.ext
              change ((1 : A) • x.1) ⊗ₜ[k] (b • n) = _
              rw [one_smul]
            have := map_smul γ ((1 : A) ⊗ₜ[k] b) ⟨x.1 ⊗ₜ[k] n, by
              change π₁ x.1 ⊗ₜ[k] n = 0
              rw [LinearMap.mem_ker.mp x.2, TensorProduct.zero_tmul]⟩
            rw [hsm] at this
            exact this }
      map_zero' := by
        ext n
        change γ ⟨(0 : F₁) ⊗ₜ[k] n, _⟩ = 0
        have h0 : (⟨(0 : F₁) ⊗ₜ[k] n, by
            change π₁ 0 ⊗ₜ[k] n = 0
            simp⟩ : LinearMap.ker p1) = 0 := by
          apply Subtype.ext
          exact TensorProduct.zero_tmul _ _
        rw [h0, map_zero]
      map_add' := fun x₁ x₂ => by
        ext n
        change γ ⟨(x₁.1 + x₂.1) ⊗ₜ[k] n, _⟩ = γ ⟨x₁.1 ⊗ₜ[k] n, _⟩ + γ ⟨x₂.1 ⊗ₜ[k] n, _⟩
        rw [← map_add]
        congr 1
        apply Subtype.ext
        exact TensorProduct.add_tmul _ _ _ }
  have hα_smul : ∀ (a : A) (x : K₁) (n : N), α (a • x) n = (a ⊗ₜ[k] (1 : B)) • α x n := by
    intro a x n
    have hsm : (a ⊗ₜ[k] (1 : B)) •
        (⟨x.1 ⊗ₜ[k] n, by
          change π₁ x.1 ⊗ₜ[k] n = 0
          rw [LinearMap.mem_ker.mp x.2, TensorProduct.zero_tmul]⟩ : LinearMap.ker p1) =
        ⟨(a • x.1) ⊗ₜ[k] n, by
          change π₁ (a • x.1) ⊗ₜ[k] n = 0
          rw [map_smul, LinearMap.mem_ker.mp x.2, smul_zero, TensorProduct.zero_tmul]⟩ := by
      apply Subtype.ext
      change (a • x.1) ⊗ₜ[k] ((1 : B) • n) = _
      rw [one_smul]
    have := map_smul γ (a ⊗ₜ[k] (1 : B)) ⟨x.1 ⊗ₜ[k] n, by
      change π₁ x.1 ⊗ₜ[k] n = 0
      rw [LinearMap.mem_ker.mp x.2, TensorProduct.zero_tmul]⟩
    rw [hsm] at this
    exact this
  obtain ⟨β, hβ_smul, hβ_ext⟩ := hHom K₁ F₁ K₁.subtype Subtype.val_injective α hα_smul
  let ηK : (F₁ ⊗[k] N) →ₗ[k] I :=
    TensorProduct.lift
      (LinearMap.mk₂ k (fun (x : F₁) (n : N) => β x n)
        (fun x₁ x₂ n => by simp [map_add])
        (fun c x n => by
          have hcx : c • x = (algebraMap k A c) • x := (algebraMap_smul A c x).symm
          rw [hcx, hβ_smul, hkI]
          congr 1)
        (fun x n₁ n₂ => by simp [map_add])
        (fun c x n => by
          have hcn : c • n = (algebraMap k B c) • n := (algebraMap_smul B c n).symm
          rw [hcn, map_smul, hkI]
          change ((1 : A) ⊗ₜ[k] algebraMap k B c) • β x n = algebraMap k (A ⊗[k] B) c • β x n
          congr 1
          rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
            TensorProduct.tmul_smul]
          rfl))
  have hη_smul : ∀ (ab : A ⊗[k] B) (t : F₁ ⊗[k] N), ηK (ab • t) = ab • ηK t := by
    intro ab t
    induction ab using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul x n =>
        change β (a • x) (b • n) = (a ⊗ₜ[k] b) • β x n
        rw [hβ_smul, map_smul]
        change (a ⊗ₜ[k] (1 : B)) • (((1 : A) ⊗ₜ[k] b) • β x n) = (a ⊗ₜ[k] b) • β x n
        rw [smul_smul]
        congr 1
        rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
      | add t₁ t₂ h₁ h₂ => simp [smul_add, map_add, h₁, h₂]
    | add ab₁ ab₂ h₁ h₂ => simp [add_smul, map_add, h₁, h₂]
  let η : (F₁ ⊗[k] N) →ₗ[A ⊗[k] B] I :=
    { toFun := ηK, map_add' := ηK.map_add, map_smul' := hη_smul }
  refine ⟨η, ?_⟩
  let bM := Module.Basis.ofVectorSpace k M
  let sec₁ : M →ₗ[k] F₁ := bM.constr k (fun i => Classical.choose (hπ₁ (bM i)))
  have hsec₁ : (π₁.restrictScalars k).comp sec₁ = LinearMap.id := by
    apply bM.ext
    intro i
    simp only [LinearMap.comp_apply, LinearMap.id_apply, LinearMap.coe_restrictScalars, sec₁,
      Module.Basis.constr_basis]
    exact Classical.choose_spec (hπ₁ (bM i))
  let proj₁ : F₁ →ₗ[k] K₁ :=
    { toFun := fun x =>
        ⟨x - sec₁ (π₁ x), by
          change π₁ (x - sec₁ (π₁ x)) = 0
          rw [map_sub]
          have h := LinearMap.congr_fun hsec₁ (π₁ x)
          simp only [LinearMap.comp_apply, LinearMap.id_apply, LinearMap.coe_restrictScalars] at h
          rw [h, sub_self]⟩
      map_add' := fun x₁ x₂ => by apply Subtype.ext; simp [map_add]; abel
      map_smul' := fun c x => by
        apply Subtype.ext
        change c • x - sec₁ (π₁ (c • x)) = c • (x - sec₁ (π₁ x))
        have hπc : π₁ (c • x) = c • π₁ x := by
          rw [← algebraMap_smul A c x, map_smul, algebraMap_smul]
        rw [hπc, map_smul, smul_sub] }
  let inclK1 : (K₁ ⊗[k] N) →ₗ[k] (F₁ ⊗[k] N) :=
    TensorProduct.map (K₁.subtype.restrictScalars k) LinearMap.id
  have hmemK1 : ∀ u : K₁ ⊗[k] N, inclK1 u ∈ LinearMap.ker p1 := by
    intro u
    induction u using TensorProduct.induction_on with
    | zero => simp
    | tmul x n =>
      change π₁ x.1 ⊗ₜ[k] n = 0
      rw [LinearMap.mem_ker.mp x.2, TensorProduct.zero_tmul]
    | add u₁ u₂ h₁ h₂ =>
      rw [map_add]
      exact Submodule.add_mem _ h₁ h₂
  have hη_eq_γ : ∀ u : K₁ ⊗[k] N, η (inclK1 u) = γ ⟨inclK1 u, hmemK1 u⟩ := by
    intro u
    induction u using TensorProduct.induction_on with
    | zero =>
      rw [show (⟨inclK1 0, hmemK1 0⟩ : LinearMap.ker p1) = 0 from Subtype.ext (map_zero inclK1),
        map_zero, map_zero, map_zero]
    | tmul x n =>
      change β x.1 n = α x n
      rw [show x.1 = K₁.subtype x from rfl, hβ_ext x]
    | add u₁ u₂ h₁ h₂ =>
      have hadd : (⟨inclK1 (u₁ + u₂), hmemK1 (u₁ + u₂)⟩ : LinearMap.ker p1) =
          ⟨inclK1 u₁, hmemK1 u₁⟩ + ⟨inclK1 u₂, hmemK1 u₂⟩ := by
        apply Subtype.ext
        exact map_add inclK1 u₁ u₂
      rw [hadd, map_add, map_add, map_add, h₁, h₂]
  have hdecomp : ∀ t : F₁ ⊗[k] N,
      t = inclK1 (TensorProduct.map proj₁ LinearMap.id t) +
          TensorProduct.map sec₁ LinearMap.id (p1 t) := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul x n =>
      change x ⊗ₜ[k] n = (x - sec₁ (π₁ x)) ⊗ₜ[k] n + sec₁ (π₁ x) ⊗ₜ[k] n
      rw [← TensorProduct.add_tmul, sub_add_cancel]
    | add t₁ t₂ h₁ h₂ =>
      simp only [map_add]
      conv_lhs => rw [h₁, h₂]
      abel
  ext ⟨t, ht⟩
  have ht0 : p1 t = 0 := LinearMap.mem_ker.mp ht
  have hteq : t = inclK1 (TensorProduct.map proj₁ LinearMap.id t) := by
    have hd := hdecomp t
    rw [ht0, map_zero, add_zero] at hd
    exact hd
  have hsub : (⟨t, ht⟩ : LinearMap.ker p1) =
      ⟨inclK1 (TensorProduct.map proj₁ LinearMap.id t), hmemK1 _⟩ :=
    Subtype.ext hteq
  change η t = γ ⟨t, ht⟩
  rw [hsub]
  conv_lhs => rw [hteq]
  exact hη_eq_γ _

theorem OMA.solution : type_of% @OMA.S_mo_295419.main := by
  refine ⟨?_, ?_, ?_⟩
  · -- Part 1: Acyclicity of pure tensors M ⊗_k N
    intro k A B _ _ _ _ _ I _ _ M N _ _ _ _ _ _ _ _ _ hact hI hHom
    exact isExtZero_pureTensor_aux hact hI hHom
  · -- Part 2: Closure under direct summands, extensions, and finite filtrations
    refine ⟨?_, ?_, ?_⟩
    · intro R I X X' _ _ _ _ _ _ _ hds hX'
      exact isExtZero_of_directSummand hds hX'
    · intro R I X₁ X₂ X₃ _ _ _ _ _ _ _ _ _ i p hi hp hip hX₁ hX₃
      exact isExtZero_of_ext i p hi hp hip hX₁ hX₃
    · intro R I X _ _ _ _ _ m F h0 hm hmono hstep
      exact isExtZero_of_filtration m F h0 hm hmono hstep
  · -- Part 3: Exactness on all finite-length (A ⊗_k B)-modules
    intro k A B _ _ _ _ _ I X _ _ _ _ m F hI hHom h0 hm hmono hcomp
    refine isExtZero_of_filtration m F h0 hm hmono ?_
    intro r
    obtain ⟨M, N, _, _, _, _, _, _, _, _, _, hact, hds⟩ := hcomp r
    exact isExtZero_of_directSummand hds (isExtZero_pureTensor_aux hact hI (hHom N))
