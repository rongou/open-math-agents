import OMAStatements.S_mo_448422

/-
Crux (Tate pairing, following Dave Benson's MathOverflow comment 1158761).
For every field k, every finite-dimensional k-algebra R, and every k-linear
τ : R → k satisfying τ(ab) = τ(ba) for all a,b ∈ R and
(∀ b ∈ R, τ(ab) = 0) → a = 0 for all a ∈ R, take any R-module X and any
finite projective R-modules P₀, P, J with finite dual bases B, D, F.
For every surjection q : P₀ → X, surjection p : P → ker q, and injection
j : X → J, and for every finite R-module Y, let i : ker q → P₀ be the
kernel inclusion. The k-bilinear pairing sends b : X → Y and x : Y → ker q
to the trace induced by τ and B of i ∘ x ∘ b ∘ q.
For every x : Y → ker q, this trace vanishes for all b : X → Y if and only if
there is a w : Y → P with p ∘ w = x. For every b : X → Y, this trace vanishes
for all x : Y → ker q if and only if there is a w : J → Y with w ∘ j = b.
-/

open CategoryTheory CategoryTheory.Limits
open scoped BigOperators ModuleCat.Algebra ZeroObject

universe u

namespace OMA448422
open OMA.S_mo_448422

section Trace
variable {k R : Type u} [Field k] [Ring R] [Algebra k R]

private def regularToDual (τ : R →ₗ[k] k) : R →ₗ[k] Module.Dual k R :=
  LinearMap.mk₂ k (fun a b ↦ τ (b * a))
    (fun a a' b ↦ by simp [mul_add])
    (fun c a b ↦ by simp [Algebra.mul_smul_comm])
    (fun a b b' ↦ by simp [add_mul])
    (fun c a b ↦ by simp [Algebra.smul_mul_assoc])

private theorem regularToDual_bijective [Module.Finite k R] (τ : R →ₗ[k] k)
    (hτ : ∀ a : R, (∀ b : R, τ (a * b) = 0) → a = 0)
    (hc : ∀ a b : R, τ (a * b) = τ (b * a)) :
    Function.Bijective (regularToDual τ) := by
  have hi : Function.Injective (regularToDual τ) :=
    LinearMap.ker_eq_bot.mp <| (LinearMap.ker_eq_bot').mpr <| fun a ha ↦
      hτ a fun b ↦ (hc a b).trans (show τ (b * a) = 0 from
        congrArg (fun f : Module.Dual k R ↦ f b) ha)
  exact ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (Subspace.dual_finrank_eq (K := k) (V := R)).symm).mp hi⟩

-- The symmetrizing form represents k-linear functionals by R-linear maps into R.
private theorem represented [Module.Finite k R] (τ : R →ₗ[k] k)
    (hτ : ∀ a : R, (∀ b : R, τ (a * b) = 0) → a = 0)
    (hc : ∀ a b : R, τ (a * b) = τ (b * a))
    (Y : ModuleCat.{u} R) (φ : Module.Dual k Y) :
    ∃ f : Y →ₗ[R] R, ∀ y, τ (f y) = φ y := by
  let E := LinearEquiv.ofBijective (regularToDual τ) (regularToDual_bijective τ hτ hc)
  let F (y : Y) : Module.Dual k R :=
    φ.comp ((LinearMap.toSpanSingleton R Y y).restrictScalars k)
  have H (y : Y) (r : R) : τ (r * E.symm (F y)) = φ (r • y) :=
    congrArg (fun f : Module.Dual k R ↦ f r) (E.apply_symm_apply (F y))
  let f : Y →ₗ[R] R :=
    { toFun := fun y ↦ E.symm (F y)
      map_add' := by
        intro x y
        apply E.injective
        rw [map_add]
        simp only [E.apply_symm_apply]
        ext r
        change φ (r • (x + y)) = φ (r • x) + φ (r • y)
        rw [smul_add, map_add]
      map_smul' := by
        intro a y
        apply E.injective
        ext r
        change τ (r * E.symm (F (a • y))) = τ (r * (a * E.symm (F y)))
        rw [H, ← mul_assoc, H, mul_smul] }
  refine ⟨f, fun y ↦ ?_⟩
  change τ (E.symm (F y)) = φ y
  simpa only [one_mul, one_smul] using H y 1

-- A finite dual basis expresses each element as a sum of scalar multiples.
private structure Frame (P : ModuleCat.{u} R) where
  n : ℕ
  vec : Fin n → P
  coord : Fin n → (P →ₗ[R] R)
  expand : ∀ x : P, (∑ i, coord i x • vec i) = x

private theorem existsFrame (P : ModuleCat.{u} R) [Module.Finite R P] [Projective P] :
    Nonempty (Frame P) := by
  classical
  obtain ⟨n, f, hf⟩ := (Submodule.fg_iff_exists_fin_linearMap R P).mp (Module.Finite.fg_top (R := R) (M := P))
  obtain ⟨g, hg⟩ := f.exists_rightInverse_of_surjective hf
  let b := Pi.basisFun R (Fin n)
  refine ⟨⟨n, fun i ↦ f (b i), fun i ↦ (LinearMap.proj i).comp g, fun x ↦ ?_⟩⟩
  have hx := congrArg f (b.sum_repr (g x))
  simpa only [b, map_sum, map_smul, Pi.basisFun_repr, LinearMap.comp_apply, LinearMap.proj_apply,
    LinearMap.id_apply] using
    hx.trans (LinearMap.congr_fun hg x)

private def trace {P : ModuleCat.{u} R} (B : Frame P) (τ : R →ₗ[k] k) (f : P ⟶ P) : k :=
  ∑ i, τ (B.coord i (f.hom (B.vec i)))

private theorem trace_rotate {P Q : ModuleCat.{u} R} (B : Frame P) (D : Frame Q)
    (τ : R →ₗ[k] k) (hc : ∀ a b : R, τ (a * b) = τ (b * a))
    (f : P ⟶ Q) (g : Q ⟶ P) :
    trace B τ (f ≫ g) = trace D τ (g ≫ f) := by
  classical
  unfold trace
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
  calc
    _ = ∑ i, ∑ j, τ (D.coord j (f.hom (B.vec i)) * B.coord i (g.hom (D.vec j))) := by
      apply Finset.sum_congr rfl
      intro i _
      conv_lhs => rw [← D.expand (f.hom (B.vec i))]
      simp only [map_sum, map_smul, smul_eq_mul]
    _ = ∑ j, ∑ i, τ (B.coord i (g.hom (D.vec j)) * D.coord j (f.hom (B.vec i))) := by
      simp_rw [hc (D.coord _ _) (B.coord _ _)]
      rw [Finset.sum_comm]
    _ = _ := by
      symm
      apply Finset.sum_congr rfl
      intro j _
      conv_lhs => rw [← B.expand (g.hom (D.vec j))]
      simp only [map_sum, map_smul, smul_eq_mul]

private def tracePair {P Y : ModuleCat.{u} R} (B : Frame P)
    (τ : R →ₗ[k] k) :
    (Y ⟶ P) →ₗ[k] Module.Dual k (P ⟶ Y) :=
  LinearMap.mk₂ k (fun g f ↦ trace B τ (f ≫ g))
    (fun g g' f ↦ by simp [trace, Preadditive.comp_add, Finset.sum_add_distrib])
    (fun c g f ↦ by
      simp only [trace, Linear.comp_smul, ModuleCat.hom_smul, LinearMap.smul_apply]
      rw [Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [show B.coord i (c • (f ≫ g).hom (B.vec i)) =
          c • B.coord i ((f ≫ g).hom (B.vec i)) from
        ((B.coord i).restrictScalars k).map_smul c _]
      exact τ.map_smul c _)
    (fun g f f' ↦ by simp [trace, Preadditive.add_comp, Finset.sum_add_distrib])
    (fun c g f ↦ by
      simp only [trace, Linear.smul_comp, ModuleCat.hom_smul, LinearMap.smul_apply]
      rw [Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [show B.coord i (c • (f ≫ g).hom (B.vec i)) =
          c • B.coord i ((f ≫ g).hom (B.vec i)) from
        ((B.coord i).restrictScalars k).map_smul c _]
      exact τ.map_smul c _)

private theorem trace_rank_one {P Y : ModuleCat.{u} R} (B : Frame P)
    (τ : R →ₗ[k] k) (hc : ∀ a b : R, τ (a * b) = τ (b * a))
    (l : P →ₗ[R] R) (y : Y) (g : Y ⟶ P) :
    trace B τ (ModuleCat.ofHom (l.smulRight y) ≫ g) = τ (l (g.hom y)) := by
  classical
  simp only [trace, ModuleCat.hom_comp, ModuleCat.hom_ofHom, LinearMap.comp_apply,
    LinearMap.smulRight_apply, map_smul, smul_eq_mul]
  simp_rw [hc (l _) (B.coord _ _)]
  conv_rhs => rw [← B.expand (g.hom y)]
  simp only [map_sum, map_smul, smul_eq_mul]

private theorem trace_rank_one_right {P Y : ModuleCat.{u} R} (B : Frame P)
    (τ : R →ₗ[k] k) (hc : ∀ a b : R, τ (a * b) = τ (b * a))
    (l : Y →ₗ[R] R) (x : P) (f : P ⟶ Y) :
    trace B τ (f ≫ ModuleCat.ofHom (l.smulRight x)) = τ (l (f.hom x)) := by
  classical
  simp only [trace, ModuleCat.hom_comp, ModuleCat.hom_ofHom, LinearMap.comp_apply,
    LinearMap.smulRight_apply, map_smul, smul_eq_mul]
  simp_rw [hc (l _) (B.coord _ _)]
  conv_rhs => rw [← B.expand x]
  simp only [map_sum, map_smul, smul_eq_mul]

private theorem finiteHom [Module.Finite k R] (U V : ModuleCat.{u} R)
    [Module.Finite R U] [Module.Finite R V] : Module.Finite k (U ⟶ V) := by
  letI : Module.Finite k U := Module.Finite.trans R U
  letI : Module.Finite k V := Module.Finite.trans R V
  exact Module.Finite.of_injective (ModuleCat.homLinearEquiv (S := k)).toLinearMap
    ModuleCat.hom_injective

private theorem tracePair_bijective [Module.Finite k R]
    {P Y : ModuleCat.{u} R} [Module.Finite R P] [Module.Finite R Y]
    (B : Frame P) (τ : R →ₗ[k] k)
    (hc : ∀ a b : R, τ (a * b) = τ (b * a))
    (hn : ∀ a : R, (∀ b : R, τ (a * b) = 0) → a = 0) :
    Function.Bijective (tracePair (Y := Y) B τ) := by
  letI : Module.Finite k Y := Module.Finite.trans R Y
  letI : Module.Finite k (Y ⟶ P) := finiteHom (k := k) Y P
  let M := tracePair (Y := Y) B τ
  constructor
  · refine LinearMap.ker_eq_bot.mp <| LinearMap.ker_eq_bot'.mpr ?_
    intro g hg
    apply ModuleCat.hom_ext
    ext y
    change g.hom y = 0
    have H (i : Fin B.n) : B.coord i (g.hom y) = 0 := by
      apply hn
      intro r
      let l : P →ₗ[R] R :=
        { toFun := fun x ↦ B.coord i x * r
          map_add' := fun x z ↦ by rw [map_add, add_mul]
          map_smul' := fun a x ↦ by rw [map_smul]; exact mul_assoc _ _ _ }
      have hh := congrArg (fun φ : Module.Dual k (P ⟶ Y) ↦
        φ (ModuleCat.ofHom (l.smulRight y))) hg
      change trace B τ (ModuleCat.ofHom (l.smulRight y) ≫ g) = 0 at hh
      rwa [trace_rank_one B τ hc] at hh
    rw [← B.expand (g.hom y)]
    simp [H]
  · apply LinearMap.flip_injective_iff₁.mp
    refine LinearMap.ker_eq_bot.mp <| LinearMap.ker_eq_bot'.mpr ?_
    intro f hf
    apply ModuleCat.hom_ext
    ext x
    change f.hom x = 0
    have H (i : Fin B.n) : f.hom (B.vec i) = 0 := by
      by_contra h
      obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_ne_zero k h
      obtain ⟨l, hl⟩ := represented τ hn hc Y φ
      have hh := congrArg (fun ψ : Module.Dual k (Y ⟶ P) ↦
        ψ (ModuleCat.ofHom (l.smulRight (B.vec i)))) hf
      change trace B τ (f ≫ ModuleCat.ofHom (l.smulRight (B.vec i))) = 0 at hh
      rw [trace_rank_one_right B τ hc, hl] at hh
      exact hφ hh
    rw [← B.expand x]
    simp [H]

private theorem functionalFactors {V W : Type u} [AddCommGroup V] [AddCommGroup W]
    [Module k V] [Module k W] (L : V →ₗ[k] W) (φ : Module.Dual k V)
    (h : ∀ v, L v = 0 → φ v = 0) :
    ∃ ψ : Module.Dual k W, L.dualMap ψ = φ := by
  apply LinearMap.mem_range.mp
  rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker, Submodule.mem_dualAnnihilator]
  exact h

private theorem projectiveEmbedding [Module.Finite k R]
    (τ : R →ₗ[k] k) (hc : ∀ a b : R, τ (a * b) = τ (b * a))
    (hn : ∀ a : R, (∀ b : R, τ (a * b) = 0) → a = 0)
    (X : ModuleCat.{u} R) [Module.Finite R X] :
    ∃ (J : ModuleCat.{u} R) (_ : Module.Finite R J) (_ : Projective J) (j : X ⟶ J), Mono j := by
  classical
  letI : Module.Finite k X := Module.Finite.trans R X
  let b := Module.Free.chooseBasis k X
  choose l hl using fun i ↦ represented τ hn hc X (b.coord i)
  let j : X →ₗ[R] (Module.Free.ChooseBasisIndex k X → R) := LinearMap.pi l
  refine ⟨_, inferInstance, ModuleCat.projective_of_free (Pi.basisFun R _), ModuleCat.ofHom j,
    (ModuleCat.mono_iff_injective _).2 ?_⟩
  apply LinearMap.ker_eq_bot.mp
  rw [LinearMap.ker_eq_bot']
  intro x hx
  apply b.ext_elem
  intro i
  have hi := congrFun hx i
  change l i x = 0 at hi
  change b.coord i x = b.coord i 0
  rw [← hl, hi, map_zero, map_zero]

private theorem finiteProjectiveInjective [Module.Finite k R]
    (τ : R →ₗ[k] k) (hc : ∀ a b : R, τ (a * b) = τ (b * a))
    (hn : ∀ a : R, (∀ b : R, τ (a * b) = 0) → a = 0)
    (P : ModuleCat.{u} R) [Module.Finite R P] [Projective P] :
    Injective P := by
  classical
  obtain ⟨B⟩ := existsFrame P
  constructor
  intro U V f j hj
  let v (i : Fin B.n) : U →ₗ[k] k :=
    τ.comp (((B.coord i).comp f.hom).restrictScalars k)
  let J : U →ₗ[k] V := j.hom.restrictScalars k
  have hJ : Function.Injective J := (ModuleCat.mono_iff_injective j).mp hj
  choose w hw using fun i ↦ LinearMap.dualMap_surjective_of_injective hJ (v i)
  choose l hl using fun i ↦ represented τ hn hc V (w i)
  let g : V →ₗ[R] P := ∑ i, (l i).smulRight (B.vec i)
  refine ⟨ModuleCat.ofHom g, ?_⟩
  have H (i : Fin B.n) (x : U) : l i (j.hom x) = B.coord i (f.hom x) := by
    apply sub_eq_zero.mp
    apply hn
    intro r
    have hh := congrArg (fun φ : Module.Dual k U ↦ φ (r • x)) (hw i)
    change w i (j.hom (r • x)) = τ (B.coord i (f.hom (r • x))) at hh
    rw [← hl i (j.hom (r • x)), j.hom.map_smul, (l i).map_smul,
      f.hom.map_smul, (B.coord i).map_smul] at hh
    rw [sub_mul, map_sub, hc _ r, hc _ r]
    exact sub_eq_zero.mpr hh
  apply ModuleCat.hom_ext
  ext x
  change g (j.hom x) = f.hom x
  simp only [g, LinearMap.sum_apply, LinearMap.smulRight_apply, H]
  exact B.expand _

-- The two kernels in the perfect pairing come from composing with p ≫ i and q ≫ j.
private theorem tateAnnihilators [Module.Finite k R]
    (τ : R →ₗ[k] k) (hc : ∀ a b : R, τ (a * b) = τ (b * a))
    (hn : ∀ a : R, (∀ b : R, τ (a * b) = 0) → a = 0)
    {P₀ X P J : ModuleCat.{u} R}
    [Module.Finite R P₀] [Module.Finite R P] [Module.Finite R J]
    (B : Frame P₀) (D : Frame P) (F : Frame J)
    (q : P₀ ⟶ X) [Epi q] (p : P ⟶ kernel q) [Epi p]
    (j : X ⟶ J) [Mono j]
    (Y : ModuleCat.{u} R) [Module.Finite R Y] :
    (∀ x : Y ⟶ kernel q,
      (∀ b : X ⟶ Y, trace B τ (q ≫ b ≫ x ≫ kernel.ι q) = 0) ↔
        ∃ w : Y ⟶ P, w ≫ p = x) ∧
    (∀ b : X ⟶ Y,
      (∀ x : Y ⟶ kernel q, trace B τ (q ≫ b ≫ x ≫ kernel.ι q) = 0) ↔
        ∃ w : J ⟶ Y, j ≫ w = b) := by
  let i := kernel.ι q
  let T := tracePair (Y := Y) B τ
  have hT := tracePair_bijective (Y := Y) B τ hc hn
  constructor
  · intro x
    constructor
    · intro hx
      let L := Linear.leftComp k Y (p ≫ i)
      obtain ⟨ψ, hψ⟩ := functionalFactors L (T (x ≫ i)) (by
        intro a ha
        change (p ≫ i) ≫ a = 0 at ha
        have H : i ≫ a = 0 := (cancel_epi p).mp (by simpa [Category.assoc] using ha)
        let b := Abelian.epiDesc q a H
        have hb : q ≫ b = a := Abelian.comp_epiDesc q a H
        simpa only [Category.assoc] using hb ▸ hx b)
      obtain ⟨w, hw⟩ := (tracePair_bijective (Y := Y) D τ hc hn).2 ψ
      refine ⟨w, (cancel_mono i).mp ?_⟩
      apply hT.1
      ext a
      change trace B τ (a ≫ (w ≫ p) ≫ i) = trace B τ (a ≫ x ≫ i)
      have H := congrArg (fun f : Module.Dual k (P₀ ⟶ Y) ↦ f a) hψ
      change ψ ((p ≫ i) ≫ a) = trace B τ (a ≫ x ≫ i) at H
      rw [← hw] at H
      change trace D τ (((p ≫ i) ≫ a) ≫ w) = _ at H
      simpa only [Category.assoc] using
        (trace_rotate B D τ hc (a ≫ w) (p ≫ i)).trans (by simpa only [Category.assoc] using H)
    · rintro ⟨w, rfl⟩ b
      have H := trace_rotate B D τ hc (q ≫ b ≫ w) (p ≫ i)
      simpa [Category.assoc, i, trace] using H
  · intro b
    constructor
    · intro hb
      let L := Linear.rightComp k Y (q ≫ j)
      obtain ⟨ψ, hψ⟩ := functionalFactors L (T.flip (q ≫ b)) (by
        intro a ha
        change a ≫ q ≫ j = 0 at ha
        have H : a ≫ q = 0 := (cancel_mono j).mp (by simpa [Category.assoc] using ha)
        let x := kernel.lift q a H
        have hx : x ≫ i = a := kernel.lift_ι q a H
        change trace B τ ((q ≫ b) ≫ a) = 0
        rw [← hx]
        simpa only [Category.assoc] using hb x)
      letI : Module.Finite k (Y ⟶ P₀) := finiteHom (k := k) Y P₀
      letI : Module.Finite k (Y ⟶ J) := finiteHom (k := k) Y J
      obtain ⟨w, hw⟩ := (LinearMap.flip_bijective_iff₁.mpr
        (tracePair_bijective (Y := Y) F τ hc hn)).2 ψ
      refine ⟨w, (cancel_epi q).mp ?_⟩
      apply (LinearMap.flip_bijective_iff₁.mpr hT).1
      ext a
      change trace B τ ((q ≫ j ≫ w) ≫ a) = trace B τ ((q ≫ b) ≫ a)
      have H := congrArg (fun f : Module.Dual k (Y ⟶ P₀) ↦ f a) hψ
      change ψ (a ≫ q ≫ j) = trace B τ ((q ≫ b) ≫ a) at H
      rw [← hw] at H
      change trace F τ (w ≫ a ≫ q ≫ j) = _ at H
      simpa only [Category.assoc] using
        (trace_rotate B F τ hc (q ≫ j) (w ≫ a)).trans (by
          simpa only [Category.assoc] using H)
    · rintro ⟨w, rfl⟩ x
      have H := trace_rotate B F τ hc (q ≫ j) (w ≫ x ≫ i)
      simpa [Category.assoc, i, trace] using H

private theorem finiteOfMono [Module.Finite k R] {U V : ModuleCat.{u} R}
    [Module.Finite R V] (f : U ⟶ V) [Mono f] : Module.Finite R U := by
  letI : Module.Finite k V := Module.Finite.trans R V
  letI : Module.Finite k U := Module.Finite.of_injective (f.hom.restrictScalars k)
    ((ModuleCat.mono_iff_injective f).mp inferInstance)
  exact Module.Finite.of_restrictScalars_finite k R U

private theorem finiteOfEpi {U V : ModuleCat.{u} R}
    [Module.Finite R U] (f : U ⟶ V) [Epi f] : Module.Finite R V :=
  Module.Finite.of_surjective f.hom ((ModuleCat.epi_iff_surjective f).mp inferInstance)

private theorem finiteBiprod (U V : ModuleCat.{u} R) [Module.Finite R U] [Module.Finite R V] :
    Module.Finite R (U ⊞ V : ModuleCat.{u} R) := by
  let e := ModuleCat.biprodIsoProd U V
  exact finiteOfEpi e.inv

private theorem isoOfMonoEnd [Module.Finite k R] {X : ModuleCat.{u} R}
    [Module.Finite R X] (f : X ⟶ X) [Mono f] : IsIso f := by
  letI : Module.Finite k X := Module.Finite.trans R X
  haveI : Epi f := (ModuleCat.epi_iff_surjective f).mpr
    (LinearMap.surjective_of_injective (f := f.hom.restrictScalars k)
      ((ModuleCat.mono_iff_injective f).mp inferInstance))
  exact isIso_of_mono_of_epi f

private theorem isoOfEpiEnd [Module.Finite k R] {X : ModuleCat.{u} R}
    [Module.Finite R X] (f : X ⟶ X) [Epi f] : IsIso f := by
  letI : Module.Finite k X := Module.Finite.trans R X
  haveI : Mono f := (ModuleCat.mono_iff_injective f).mpr
    (Module.End.injective_of_surjective k X (f := f.hom.restrictScalars k)
      ((ModuleCat.epi_iff_surjective f).mp inferInstance))
  exact isIso_of_mono_of_epi f

private theorem fitting [Module.Finite k R] {X : ModuleCat.{u} R}
    [Module.Finite R X] (hX : Indecomposable X) (f : End X) :
    IsUnit f ∨ IsUnit (1 - f) := by
  letI : Module.Finite k X := Module.Finite.trans R X
  letI : IsArtinian R X := isArtinian_of_tower k inferInstance
  letI : IsNoetherian R X := isNoetherian_of_tower k inferInstance
  let t := ModuleCat.endRingEquiv X f
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp t.eventually_isCompl_ker_pow_range_pow
  let U := LinearMap.ker (t ^ (N + 1))
  let V := LinearMap.range (t ^ (N + 1))
  have hUV : IsCompl U V := hN _ (Nat.le_succ _)
  let e := (U.prodEquivOfIsCompl V hUV).symm.toModuleIso
  let h := e ≪≫ (ModuleCat.biprodIsoProd (ModuleCat.of R U) (ModuleCat.of R V)).symm
  rcases hX.2 _ _ h with hU | hV
  · left
    letI : Subsingleton U := ModuleCat.subsingleton_of_isZero hU
    have hker : U = ⊥ := Submodule.eq_bot_of_subsingleton
    have hf : Mono f := (ModuleCat.mono_iff_injective _).mpr (LinearMap.ker_eq_bot.mp
      (LinearMap.ker_eq_bot'.mpr (fun x hx ↦ by
        have HM : x ∈ U := by
          change (t ^ (N + 1)) x = 0
          rw [pow_succ, Module.End.mul_apply]
          change (t ^ N) (f.hom x) = 0
          rw [hx, map_zero]
        rwa [hker, Submodule.mem_bot] at HM)))
    exact (isUnit_iff_isIso f).mpr (isoOfMonoEnd (k := k) f)
  · right
    letI : Subsingleton V := ModuleCat.subsingleton_of_isZero hV
    have hrange : V = ⊥ := Submodule.eq_bot_of_subsingleton
    have hn : IsNilpotent f := ⟨N + 1, (ModuleCat.endRingEquiv X).injective (by
      rw [map_pow, map_zero]
      exact LinearMap.range_eq_bot.mp hrange)⟩
    exact hn.isUnit_one_sub

-- Superfluity upgrades invertibility on the quotient to invertibility upstairs.
private theorem kernelUnitCriterion [Module.Finite k R]
    {P X : ModuleCat.{u} R} [Module.Finite R P] [Injective P]
    (q : P ⟶ X) (hq : IsProjectiveCover q)
    (hX : ∀ f : End X, IsUnit f ∨ IsUnit (1 - f)) (c : End (kernel q)) :
    IsUnit c ∨ IsUnit (1 - c) := by
  letI : Epi q := hq.2.1
  let i := kernel.ι q
  letI : Module.Finite R (↑(kernel q) : Type u) := finiteOfMono (k := k) i
  let C : End P := Injective.factorThru (c ≫ i) i
  have hC : i ≫ C = c ≫ i := Injective.comp_factorThru _ _
  let g : End X := Abelian.epiDesc q (C ≫ q) (by rw [← Category.assoc, hC, Category.assoc]; simp [i])
  have hg : q ≫ g = C ≫ q := Abelian.comp_epiDesc _ _ _
  have H (a : End (kernel q)) (A : End P) (b : End X)
      (hA : i ≫ A = a ≫ i) (hb : q ≫ b = A ≫ q) (hu : IsUnit b) : IsUnit a := by
    letI : IsIso b := (isUnit_iff_isIso _).mp hu
    haveI : Epi (A ≫ q) := hb ▸ (inferInstance : Epi (q ≫ b))
    have hsur := (ModuleCat.epi_iff_surjective (A ≫ q)).mp inferInstance
    have htop : A.hom.range ⊔ q.hom.ker = ⊤ := by
      apply top_unique
      intro x _
      obtain ⟨y, hy⟩ := hsur (q.hom x)
      change q.hom (A.hom y) = q.hom x at hy
      apply Submodule.mem_sup.mpr
      refine ⟨A.hom y, ⟨y, rfl⟩, x - A.hom y, ?_, by abel⟩
      rw [LinearMap.mem_ker, map_sub, hy, sub_self]
    haveI : Epi A := (ModuleCat.epi_iff_surjective _).mpr
      (LinearMap.range_eq_top.mp (hq.2.2 _ htop))
    letI : IsIso A := isoOfEpiEnd (k := k) A
    haveI : Mono (a ≫ i) := hA ▸ (inferInstance : Mono (i ≫ A))
    haveI : Mono a := mono_of_mono a i
    exact (isUnit_iff_isIso _).mpr (isoOfMonoEnd (k := k) a)
  rcases hX g with hu | hu
  · exact Or.inl (H c C g hC hg hu)
  · exact Or.inr (H (1 - c) (1 - C) (1 - g)
      (by change i ≫ (𝟙 P - End.asHom C) = (𝟙 _ - End.asHom c) ≫ i
          simp [Preadditive.comp_sub, Preadditive.sub_comp, hC])
      (by change q ≫ (𝟙 X - End.asHom g) = (𝟙 P - End.asHom C) ≫ q
          simp [Preadditive.comp_sub, Preadditive.sub_comp, hg]) hu)

private theorem atomInStableHom [Module.Finite k R] {X Y : ModuleCat.{u} R}
    [Module.Finite R X] [Module.Finite R Y] (f : X ⟶ Y) (hf : f ∉ projectiveMaps X Y) :
    ∃ S : Submodule (End X)ᵐᵒᵖ (StableHom X Y), IsAtom S := by
  let E := (End X)ᵐᵒᵖ
  letI : Module.Finite k (X ⟶ Y) := finiteHom (k := k) X Y
  letI : IsScalarTower k E (X ⟶ Y) :=
    ⟨fun c a z ↦ show (c • a.unop) ≫ z = c • (a.unop ≫ z) from
      Linear.smul_comp _ _ _ c a.unop z⟩
  letI : IsArtinian E (X ⟶ Y) := isArtinian_of_tower k inferInstance
  letI : IsArtinian E (StableHom X Y) :=
    isArtinian_of_surjective (X ⟶ Y) (projectiveMaps X Y).mkQ (Submodule.mkQ_surjective _)
  letI : IsAtomic (Submodule E (StableHom X Y)) := isAtomic_of_orderBot_wellFounded_lt wellFounded_lt
  have hne : (projectiveMaps X Y).mkQ f ≠ 0 := fun h ↦ hf ((Submodule.Quotient.mk_eq_zero _).mp h)
  letI : Nontrivial (StableHom X Y) := nontrivial_of_ne _ _ hne
  exact IsAtomic.exists_atom _

private theorem socleAnnihilated {E M : Type u} [Ring E] [AddCommGroup M] [Module E M]
    (hE : ∀ a : E, IsUnit a ∨ IsUnit (1 - a))
    (hm : ∀ a b : E, IsUnit (a * b) → IsUnit a ∧ IsUnit b)
    {x : M} (hx : Submodule.span E {x} = sSup {S : Submodule E M | IsAtom S})
    (a : E) (ha : ¬IsUnit a) : a • x = 0 := by
  let T : Submodule E M :=
    { carrier := {z | ∀ b : E, ¬IsUnit b → b • z = 0}
      zero_mem' := by simp
      add_mem' := fun hz hw b hb ↦ by rw [smul_add, hz b hb, hw b hb, add_zero]
      smul_mem' := fun c _ hz b hb ↦ by
        rw [← mul_smul]
        exact hz (b * c) (fun h ↦ hb (hm b c h).1) }
  have hT : sSup {S : Submodule E M | IsAtom S} ≤ T := by
    apply sSup_le
    intro S hS z hz b hb
    by_contra h
    have hspan : Submodule.span E {b • z} ≤ S :=
      Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (S.smul_mem b hz))
    have hne : Submodule.span E {b • z} ≠ ⊥ := by
      intro hh
      have H : b • z ∈ Submodule.span E {b • z} := Submodule.subset_span (Set.mem_singleton _)
      exact h (by simpa [hh] using H)
    have heq : Submodule.span E {b • z} = S :=
      by
        by_contra hn
        exact hne (hS.2 _ (lt_of_le_of_ne hspan hn))
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (heq.symm ▸ hz)
    have hcb : ¬ IsUnit (c * b) := fun hu ↦ hb (hm c b hu).2
    have hu := (hE (c * b)).resolve_left hcb
    have H : (1 - c * b) • z = 0 := by rw [sub_smul, one_smul, mul_smul, hc, sub_self]
    exact h (by rw [hu.smul_eq_zero.mp H, smul_zero])
  exact hT (hx ▸ Submodule.subset_span (Set.mem_singleton x)) a ha

private theorem pullbackShortExact {P X K : ModuleCat.{u} R}
    (p : P ⟶ K) [Epi p] (ξ : X ⟶ K) : (pullbackSequence p ξ).ShortExact := by
  let g := pullback.snd p ξ
  let f : kernel p ⟶ pullback p ξ := pullback.lift (kernel.ι p) (0 : kernel p ⟶ X) (by simp)
  have hzero : f ≫ g = 0 := pullback.lift_snd _ _ _
  haveI : Epi g := Abelian.epi_pullback_of_epi_f p ξ
  let lift {W : ModuleCat.{u} R} (w : W ⟶ pullback p ξ) (hw : w ≫ g = 0) :
      W ⟶ kernel p :=
    kernel.lift p (w ≫ pullback.fst p ξ) (by
      change w ≫ pullback.snd p ξ = 0 at hw
      rw [Category.assoc, pullback.condition, ← Category.assoc, hw, zero_comp])
  have fac {W : ModuleCat.{u} R} (w : W ⟶ pullback p ξ) (hw : w ≫ g = 0) :
      lift w hw ≫ f = w := by
    change w ≫ pullback.snd p ξ = 0 at hw
    apply pullback.hom_ext
    · simp [f, lift, Category.assoc, pullback.lift_fst]
    · simp [f, hw, Category.assoc, pullback.lift_snd]
  have hlim : IsLimit (KernelFork.ofι f hzero) :=
    KernelFork.IsLimit.ofι f hzero (@lift) (@fac) (by
      intro W w hw m hm
      have H : m ≫ kernel.ι p = w ≫ pullback.fst p ξ := by
        simpa [f, Category.assoc, pullback.lift_fst] using
          congrArg (fun l : W ⟶ pullback p ξ ↦ l ≫ pullback.fst p ξ) hm
      apply (cancel_mono (kernel.ι p)).mp
      simpa [lift] using H)
  have hm : Mono f := mono_of_isLimit_fork hlim
  exact ShortComplex.ShortExact.mk'
    ((pullbackSequence p ξ).exact_of_f_is_kernel hlim) hm (Abelian.epi_pullback_of_epi_f p ξ)

-- Push out along a proposed left factor. A nonsplit pushout would force a splitting.
private theorem almostSplitOfRight (S : ShortComplex (ModuleCat.{u} R))
    [Module.Finite R S.X₂] (hS : S.ShortExact)
    (hu : ∀ c : End S.X₁, IsUnit c ∨ IsUnit (1 - c))
    (hn : ¬ IsSplitEpi S.g)
    (hr : ∀ (Y : ModuleCat.{u} R), Module.Finite R Y →
      ∀ a : Y ⟶ S.X₃, (¬ IsSplitEpi a) → ∃ b : Y ⟶ S.X₂, b ≫ S.g = a) :
    IsAlmostSplit S := by
  letI : Mono S.f := hS.mono_f
  letI : Epi S.g := hS.epi_g
  have hnf : ¬ IsSplitMono S.f := by
    intro H
    exact hn (ShortComplex.Splitting.ofExactOfRetraction S hS.exact
      (retraction S.f) (IsSplitMono.id _) inferInstance).isSplitEpi_g
  refine ⟨hS, hnf, ?_, hn, hr⟩
  intro Y hY a ha
  let Z := pushout S.f a
  let l : S.X₂ ⟶ Z := pushout.inl S.f a
  let r : Y ⟶ Z := pushout.inr S.f a
  have sq : S.f ≫ l = a ≫ r := pushout.condition
  let g : Z ⟶ S.X₃ := pushout.desc S.g 0 (by simp)
  have hg₁ : l ≫ g = S.g := pushout.inl_desc _ _ _
  have hg₂ : r ≫ g = 0 := pushout.inr_desc _ _ _
  haveI : Epi g := epi_of_epi_fac hg₁
  haveI : Mono r := Abelian.mono_pushout_of_mono_f S.f a
  let S' := ShortComplex.mk r g hg₂
  let desc {W : ModuleCat.{u} R} (w : Z ⟶ W) (hw : r ≫ w = 0) : S.X₃ ⟶ W :=
    hS.exact.desc (l ≫ w) (by rw [← Category.assoc, sq, Category.assoc, hw, comp_zero])
  have fac {W : ModuleCat.{u} R} (w : Z ⟶ W) (hw : r ≫ w = 0) :
      g ≫ desc w hw = w := by
    apply pushout.hom_ext
    · change l ≫ (g ≫ desc w hw) = l ≫ w
      rw [← Category.assoc, hg₁]
      exact hS.exact.g_desc _ _
    · change r ≫ (g ≫ desc w hw) = r ≫ w
      rw [← Category.assoc, hg₂, zero_comp, hw]
  have hex : S'.Exact := S'.exact_of_g_is_cokernel
    (CokernelCofork.IsColimit.ofπ g hg₂ (@desc) (@fac) (by
      intro W w hw m hm
      exact (cancel_epi g).mp (hm.trans (fac w hw).symm)))
  by_cases hs : IsSplitEpi g
  · let s := ShortComplex.Splitting.ofExactOfSection S' hex (section_ g)
      (IsSplitEpi.id _) inferInstance
    refine ⟨l ≫ s.r, ?_⟩
    rw [← Category.assoc, sq, Category.assoc]
    change a ≫ (S'.f ≫ s.r) = a
    rw [s.f_r, Category.comp_id]
  · haveI : Module.Finite R (S.X₂ ⊞ Y : ModuleCat.{u} R) := finiteBiprod S.X₂ Y
    haveI : Epi (biprod.desc l r) := (IsPushout.of_hasPushout S.f a).epi_shortComplex_g
    have hZ : Module.Finite R Z := finiteOfEpi (biprod.desc l r)
    obtain ⟨b, hb⟩ := hr Z hZ g hs
    obtain ⟨d, hd⟩ := hS.exact.lift' (r ≫ b) (by rw [Category.assoc, hb, hg₂])
    obtain ⟨v, hv⟩ := hS.exact.lift' (𝟙 S.X₂ - l ≫ b) (by
      rw [Preadditive.sub_comp, Category.id_comp, Category.assoc, hb, hg₁, sub_self])
    have hv' : End.of (S.f ≫ v) = 1 - End.of (a ≫ d) := by
      apply End.ext
      change S.f ≫ v = 𝟙 S.X₁ - a ≫ d
      apply (cancel_mono S.f).mp
      rw [Category.assoc, hv, Preadditive.comp_sub, Category.comp_id,
        Preadditive.sub_comp, Category.id_comp, Category.assoc, hd,
        reassoc_of% sq]
    rcases hu (a ≫ d) with h | h
    · letI : IsIso (a ≫ d) := (isUnit_iff_isIso _).mp h
      exact (ha ⟨⟨d ≫ inv (a ≫ d), by simp [← Category.assoc]⟩⟩).elim
    · have hunit : IsUnit (End.of (S.f ≫ v)) := hv'.symm ▸ h
      letI : IsIso (S.f ≫ v) := (isUnit_iff_isIso _).mp hunit
      exact (hnf ⟨⟨v ≫ inv (S.f ≫ v), by simp [← Category.assoc]⟩⟩).elim

private theorem liftsIffProjective {P X K : ModuleCat.{u} R} [Projective P]
    (p : P ⟶ K) [Epi p] (x : X ⟶ K) :
    (∃ w : X ⟶ P, w ≫ p = x) ↔ x ∈ projectiveMaps X K := by
  constructor
  · rintro ⟨w, rfl⟩
    exact ⟨P, inferInstance, w, p, rfl⟩
  · rintro ⟨Q, hQ, a, b, rfl⟩
    exact ⟨a ≫ Projective.factorThru b p, by simp⟩

private theorem symmetricAlmostSplit [Module.Finite k R]
    (τ : R →ₗ[k] k) (hc : ∀ a b : R, τ (a * b) = τ (b * a))
    (hn : ∀ a : R, (∀ b : R, τ (a * b) = 0) → a = 0)
    {X P₀ : ModuleCat.{u} R} [Module.Finite R X] [Module.Finite R P₀]
    (hX : Indecomposable X) (hXproj : ¬ Projective X)
    (q : P₀ ⟶ X) (hq : IsProjectiveCover q)
    {P : ModuleCat.{u} R} [Module.Finite R P]
    (p : P ⟶ kernel q) (hp : IsProjectiveCover p)
    (ξ : X ⟶ kernel q) (hξ : GeneratesStableSocle ξ) :
    IsAlmostSplit (pullbackSequence p ξ) := by
  letI : Projective P₀ := hq.1
  letI : Epi q := hq.2.1
  letI : Projective P := hp.1
  letI : Epi p := hp.2.1
  letI : Module.Finite R (↑(kernel q) : Type u) := finiteOfMono (k := k) (kernel.ι q)
  obtain ⟨J, hfinJ, hprojJ, j, hj⟩ := projectiveEmbedding τ hc hn X
  obtain ⟨B⟩ := existsFrame P₀
  obtain ⟨D⟩ := existsFrame P
  obtain ⟨F⟩ := existsFrame J
  let duality (Y : ModuleCat.{u} R) [Module.Finite R Y] :=
    tateAnnihilators τ hc hn B D F q p j Y
  -- The identity cannot lie in the left annihilator since X is nonprojective.
  have hnonzero : ∃ x : X ⟶ kernel q, x ∉ projectiveMaps X (kernel q) := by
    by_contra! H
    obtain ⟨w, hw⟩ := ((duality X).2 (𝟙 X)).mp
      (fun x ↦ ((duality X).1 x).mpr ((liftsIffProjective p x).mpr (H x)) (𝟙 X))
    exact hXproj (Retract.mk j w hw).projective
  obtain ⟨x, hx⟩ := hnonzero
  obtain ⟨T, hT⟩ := atomInStableHom (k := k) x hx
  have hξnonzero : ξ ∉ projectiveMaps X (kernel q) := by
    intro hξzero
    have hz : (projectiveMaps X (kernel q)).mkQ ξ = 0 :=
      (Submodule.Quotient.mk_eq_zero _).mpr hξzero
    have hle : T ≤ Submodule.span (End X)ᵐᵒᵖ {(projectiveMaps X (kernel q)).mkQ ξ} :=
      hξ ▸ le_sSup hT
    rw [hz, Submodule.span_zero_singleton] at hle
    exact hT.1 (le_bot_iff.mp hle)
  let S := pullbackSequence p ξ
  have hnS : ¬ IsSplitEpi S.g := by
    intro hs
    change IsSplitEpi (pullback.snd p ξ) at hs
    obtain ⟨s⟩ := hs.exists_splitEpi
    apply hξnonzero
    apply (liftsIffProjective p ξ).mp
    refine ⟨s.section_ ≫ pullback.fst p ξ, ?_⟩
    rw [Category.assoc, pullback.condition, ← Category.assoc, s.id, Category.id_comp]
  letI : Module.Finite R (P ⊞ X : ModuleCat.{u} R) := finiteBiprod P X
  let m := Abelian.PullbackToBiproductIsKernel.pullbackToBiproduct p ξ
  letI : Mono m := mono_of_isLimit_fork
    (Abelian.PullbackToBiproductIsKernel.isLimitPullbackToBiproduct p ξ)
  letI : Module.Finite R (↑(pullback p ξ) : Type u) := finiteOfMono (k := k) m
  letI : Module.Finite R S.X₂ := inferInstanceAs (Module.Finite R (↑(pullback p ξ) : Type u))
  have hXunits := fitting (k := k) hX
  letI : Injective P₀ := finiteProjectiveInjective τ hc hn P₀
  letI : Injective P := finiteProjectiveInjective τ hc hn P
  apply almostSplitOfRight S (pullbackShortExact p ξ)
    (kernelUnitCriterion (k := k) p hp (kernelUnitCriterion (k := k) q hq hXunits)) hnS
  intro Y hY a ha
  change Y ⟶ X at a
  -- Every composite back into X acts as zero on the stable socle.
  have hzero (b : X ⟶ Y) : b ≫ a ≫ ξ ∈ projectiveMaps X (kernel q) := by
    have hb : ¬ IsUnit (End.of (b ≫ a)) := by
      intro h
      let f : X ⟶ X := b ≫ a
      letI : IsIso f := (isUnit_iff_isIso (End.of f)).mp h
      have hsec : (inv f ≫ b) ≫ a = 𝟙 X := by
        rw [Category.assoc]
        exact IsIso.inv_hom_id f
      have hsplit : IsSplitEpi a := IsSplitEpi.mk' ⟨inv f ≫ b, hsec⟩
      exact ha hsplit
    have hop (c : (End X)ᵐᵒᵖ) : IsUnit c ∨ IsUnit (1 - c) :=
      (hXunits c.unop).imp isUnit_unop.mp
        (fun h ↦ isUnit_unop.mp h)
    have hmul (c d : (End X)ᵐᵒᵖ) (h : IsUnit (c * d)) : IsUnit c ∧ IsUnit d := by
      letI : IsIso (c.unop ≫ d.unop) := (isUnit_iff_isIso _).mp
        (isUnit_unop.mpr h)
      haveI : Mono c.unop := mono_of_mono c.unop d.unop
      haveI : Epi d.unop := epi_of_epi c.unop d.unop
      exact ⟨isUnit_unop.mp ((isUnit_iff_isIso _).mpr
        (isoOfMonoEnd (k := k) c.unop)), isUnit_unop.mp
        ((isUnit_iff_isIso _).mpr (isoOfEpiEnd (k := k) d.unop))⟩
    have Hz := socleAnnihilated hop hmul hξ (MulOpposite.op (End.of (b ≫ a)))
      (fun h ↦ hb (isUnit_unop.mpr h))
    apply (Submodule.Quotient.mk_eq_zero _).mp
    rw [← Category.assoc]
    change (projectiveMaps X _).mkQ ((MulOpposite.op (End.of (b ≫ a))) • ξ) = 0
    rw [map_smul]
    exact Hz
  obtain ⟨w, hw⟩ := ((duality Y).1 (a ≫ ξ)).mp (fun b ↦ by
    have H := ((duality X).1 (b ≫ a ≫ ξ)).mpr
      ((liftsIffProjective p _).mpr (hzero b)) (𝟙 X)
    simpa only [Category.id_comp, Category.assoc] using H)
  exact ⟨pullback.lift w a hw, pullback.lift_snd _ _ _⟩

end Trace
end OMA448422

open OMA448422 OMA.S_mo_448422

theorem OMA.solution : type_of% @OMA.S_mo_448422.main := by
  intro k A _ _ _ _ hA X P₀ _ _ hX hXproj q hq P _ p hp ξ hξ
  obtain ⟨hfin, τ, hc, hn⟩ := hA
  let e : A ≃ₗ[k] Aᵐᵒᵖ := MulOpposite.opLinearEquiv k
  letI : Module.Finite k Aᵐᵒᵖ := Module.Finite.equiv e
  let σ : Aᵐᵒᵖ →ₗ[k] k := τ.comp e.symm.toLinearMap
  have hs (a b : Aᵐᵒᵖ) : σ (a * b) = σ (b * a) := hc b.unop a.unop
  have hd (a : Aᵐᵒᵖ) (ha : ∀ b : Aᵐᵒᵖ, σ (a * b) = 0) : a = 0 := by
    apply MulOpposite.unop_injective
    apply hn
    intro b
    exact (hc a.unop b).trans (ha (MulOpposite.op b))
  exact symmetricAlmostSplit σ hs hd hX hXproj q hq p hp ξ hξ
