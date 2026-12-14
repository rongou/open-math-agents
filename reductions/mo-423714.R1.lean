import OMAStatements.S_mo_423714

-- Credit to @bigdegenenergy.

namespace OMA.R_mo_423714_R1

open OMA.S_mo_423714
open scoped OMA.S_mo_423714 TensorProduct

/-- Specialization of the tensor product, and a frame lifting any given free fiber. -/
def H1 : Prop :=
  ∀ {A W : Type} [CommRing A] [Algebra ℂ A] [AddCommGroup W] [Module ℂ W]
    (e : A →ₐ[ℂ] ℂ), PresentsFiber e (fiber (W := W) e) ∧
    ∀ {M : Type} [AddCommGroup M] [Module A M] [Module ℂ M] [IsScalarTower ℂ A M]
      [Module.Free A M] (q : M →ₗ[ℂ] W), PresentsFiber e q →
      ∃ t : M ≃ₗ[A] Bundle A W, ∀ m, fiber e (t m) = q m

/-- Subtracting the diagonal action identifies flat actions with Maurer–Cartan cochains. -/
def H2 : Prop :=
  ∀ {A W L : Type} [CommRing A] [Algebra ℂ A] [AddCommGroup W] [Module ℂ W]
    [LieRing L] [LieAlgebra ℂ L] (e : A →ₐ[ℂ] ℂ)
    (d : L →ₗ⁅ℂ⁆ Derivation ℂ A A) (s : L →ₗ⁅ℂ⁆ Module.End ℂ W),
    (∀ x a, e (d x a) = 0) →
    ∃ F : Cocycles e d s ≃ Action e d s,
      ∀ b x v, (F b).rep x v = twisted d s b.oneForm x v

/-- Perfect actions taking values in a proper ideal times a free module vanish. -/
def H3 : Prop :=
  ∀ {A M L : Type} [CommRing A] [IsDomain A] [IsNoetherianRing A] [Algebra ℂ A]
    [AddCommGroup M] [Module A M] [Module ℂ M] [IsScalarTower ℂ A M]
    [Module.Free A M] [LieRing L] [LieAlgebra ℂ L]
    (I : Ideal A), I ≠ ⊤ → Perfect L →
    ∀ p : L →ₗ⁅ℂ⁆ Module.End ℂ M,
      (∀ x (a : A) m, p x (a • m) = a • p x m) →
      (∀ x m, p x m ∈ I • (⊤ : Submodule A M)) → ∀ x m, p x m = 0

/-- A nonperfect complex Lie algebra has a nonzero character. -/
def H4 : Prop :=
  ∀ {L : Type} [LieRing L] [LieAlgebra ℂ L], ¬ Perfect L →
    ∃ χ : L →ₗ[ℂ] ℂ, (∀ (x y : L), χ ⁅x, y⁆ = 0) ∧ ∃ x, χ x ≠ 0

section

private theorem columns {M N ι L : Type} [AddCommGroup M] [Module ℂ M]
    [AddCommGroup N] [Module ℂ N] (B : Module.Basis ι ℂ M)
    (p : L → Module.End ℂ M) (q : L → Module.End ℂ N) :
    (∃ g : M ≃ₗ[ℂ] N, ∀ x v, g (p x v) = q x (g v)) ↔ ColumnCriterion B p q := by
  classical
  have expand (g : M ≃ₗ[ℂ] N) (v : M) :
      g v = (B.repr v).sum (fun j a => a • g (B j)) := by
    conv_lhs => rw [← B.linearCombination_repr v]
    simp [Finsupp.linearCombination_apply, Finsupp.sum, map_sum]
  constructor
  · rintro ⟨g, hg⟩
    refine ⟨(B.map g), (B.map g).linearIndependent, (B.map g).span_eq, ?_⟩
    intro x i
    change q x (g (B i)) = _
    rw [← hg, expand]
    rfl
  · rintro ⟨u, hu, hs, he⟩
    let C := Module.Basis.mk hu (ge_of_eq hs)
    let g := B.equiv C (Equiv.refl ι)
    have hgu (i) : g (B i) = u i := by simp [g, C]
    refine ⟨g, fun x v => ?_⟩
    have hmaps : g.toLinearMap.comp (p x) = (q x).comp g.toLinearMap := by
      apply B.ext
      intro i
      change g (p x (B i)) = q x (g (B i))
      rw [hgu, he, expand]
      simp only [hgu]
    exact LinearMap.congr_fun hmaps v

private theorem ker_proper {A : Type} [CommRing A] [Algebra ℂ A] (e : A →ₐ[ℂ] ℂ) :
    RingHom.ker e.toRingHom ≠ ⊤ := by
  intro h
  have hh : (1 : A) ∈ RingHom.ker e.toRingHom := by rw [h]; trivial
  simpa using hh

private theorem scalar_action {A L : Type} [CommRing A] [Algebra ℂ A]
    [LieRing L] [LieAlgebra ℂ L] (a : A) (χ : L →ₗ[ℂ] ℂ)
    (hχ : ∀ (x y : L), χ ⁅x, y⁆ = 0) :
    ∃ p : L →ₗ⁅ℂ⁆ Module.End ℂ A, ∀ x f, p x f = χ x • (a * f) := by
  let T : Module.End ℂ A := Algebra.lmul ℂ A a
  refine ⟨{ toLinearMap := (LinearMap.id.smulRight T).comp χ, map_lie' := ?_ }, fun _ _ => rfl⟩
  intro x y
  change χ ⁅x, y⁆ • T = ⁅χ x • T, χ y • T⁆
  change χ ⁅x, y⁆ • T = (χ x • T) * (χ y • T) - (χ y • T) * (χ x • T)
  rw [hχ, zero_smul, smul_mul_smul_comm, smul_mul_smul_comm, mul_comm (χ x), sub_self]

private theorem diagonal_zero {A W L : Type} [CommRing A] [Algebra ℂ A]
    [AddCommGroup W] [Module ℂ W] [LieRing L] [LieAlgebra ℂ L]
    (x : L) (v : Bundle A W) :
    diagonal (0 : L →ₗ⁅ℂ⁆ Derivation ℂ A A) (0 : L →ₗ⁅ℂ⁆ Module.End ℂ W) x v = 0 := by
  simp [diagonal]

private theorem regular_fiber {A : Type} [CommRing A] [Algebra ℂ A] (e : A →ₐ[ℂ] ℂ) :
    PresentsFiber e e.toLinearMap := by
  refine ⟨fun c => ⟨algebraMap ℂ A c, e.commutes c⟩, ?_, ?_⟩
  · intro a m
    exact map_mul e a m
  · intro m
    rw [Ideal.smul_top_eq_map]
    change e m = 0 ↔ m ∈ Ideal.map (RingHom.id A) (RingHom.ker e.toRingHom)
    rw [Ideal.map_id]
    rfl

set_option maxHeartbeats 1000000 in
theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_423714.main := by
  classical
  intro h1 h2 h3 h4
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro A W L _ _ _ _ _ _ e d s hd
    obtain ⟨F, hF⟩ := h2 e d s hd
    refine ⟨(h1 e).1, F, hF, ?_, ?_⟩
    · intro b c
      unfold Isomorphic Gauge
      apply exists_congr
      intro g
      apply forall_congr'
      intro x
      apply forall_congr'
      intro v
      simp only [hF, twisted, LinearMap.add_apply, forget, LinearMap.restrictScalars_apply, map_add]
      constructor <;> intro h
      · have hh := congrArg (fun z => z - g (diagonal d s x v) - c.oneForm x (g v)) h
        abel_nf at hh ⊢
        exact hh
      · have hh := congrArg (fun z => z + g (diagonal d s x v) + c.oneForm x (g v)) h
        abel_nf at hh ⊢
        exact hh
    · intro ι B b c
      simp only [hF]
      exact columns B _ _
  · intro A M W L _ _ _ _ _ _ _ _ _ _ _ e d s q hd hq p hp hr
    obtain ⟨t, ht⟩ := (h1 e).2 q hq
    obtain ⟨F, hF⟩ := h2 e d s hd
    let u := t.restrictScalars ℂ
    let P : Action e d s := {
      rep := {
        toLinearMap := {
          toFun := fun x => u.toLinearMap.comp ((p x).comp u.symm.toLinearMap)
          map_add' := by intro x y; ext v; simp
          map_smul' := by intro c x; ext v; simp }
        map_lie' := by
          intro x y
          apply LinearMap.ext
          intro v
          change u (p ⁅x, y⁆ (u.symm v)) =
            u (p x (u.symm (u (p y (u.symm v))))) - u (p y (u.symm (u (p x (u.symm v)))))
          rw [p.map_lie]
          change u (p x (p y (u.symm v)) - p y (p x (u.symm v))) = _
          simp }
      leibniz := by
        intro x a v
        change t (p x (t.symm (a • v))) = _
        rw [map_smul, hp, map_add, map_smul, map_smul, t.apply_symm_apply]
        rfl
      reduction := by
        intro x v
        change fiber e (t (p x (t.symm v))) = _
        rw [ht, hr, ← ht (t.symm v), t.apply_symm_apply] }
    let b := F.symm P
    have hb (x v) : twisted d s b.oneForm x v = t (p x (t.symm v)) := by
      rw [← hF, F.apply_symm_apply]
      rfl
    refine ⟨t, b, ht, fun x m => ?_, fun B => ?_⟩
    · rw [hb, t.symm_apply_apply]
    · rw [← columns B (diagonal d s) (twisted d s b.oneForm)]
      constructor
      · rintro ⟨g, hg⟩
        exact ⟨g.trans u, fun x v => by simp [hb, hg, u]⟩
      · rintro ⟨g, hg⟩
        refine ⟨g.trans u.symm, fun x v => t.injective ?_⟩
        simpa [u, hb] using hg x v
  · intro A M W L _ _ _ _ _ _ _ _ _ _ _ _ _ e q hq hL p hp he
    exact h3 _ (ker_proper e) hL p hp fun x m => (hq.2.2 _).mp (he x m)
  · intro A L _ _ _ _ _ _ e a ha hn
    constructor
    · intro hL p hp he
      have hz := h3 _ (ker_proper e) hL p hp
        (fun x f => ((regular_fiber e).2.2 _).mp (he x f))
      exact ⟨(TensorProduct.rid ℂ A).symm, fun x f => by rw [hz, diagonal_zero, map_zero]⟩
    · intro hall
      by_contra hnL
      obtain ⟨χ, hχ, x, hx⟩ := h4 hnL
      obtain ⟨p, hp⟩ := scalar_action a χ hχ
      have hm (y : L) (b f : A) : p y (b * f) = b * p y f := by
        simp only [hp, Algebra.smul_def]
        ring
      have he (y f) : e (p y f) = 0 := by simp [hp, ha]
      obtain ⟨g, hg⟩ := hall p hm he
      have hz : p x 1 = 0 := by
        apply g.injective
        rw [hg, diagonal_zero, map_zero]
      rw [hp, mul_one] at hz
      exact (smul_ne_zero hx hn) hz
  · have hbr (x y : ℂ) : ⁅x, y⁆ = 0 := by change x * y - y * x = 0; rw [mul_comm x y, sub_self]
    refine ⟨hbr, regular_fiber lineOrigin, ?_⟩
    obtain ⟨p, hp⟩ := scalar_action (Polynomial.X : Polynomial ℂ) LinearMap.id hbr
    change (∀ x f, p x f = x • (Polynomial.X * f)) at hp
    refine ⟨p, hp, ?_, ?_, ?_⟩
    · intro x a f
      simp only [hp, smul_eq_mul, Algebra.smul_def]
      ring
    · intro x f
      simp [hp, lineOrigin]
    · rintro ⟨g, hg⟩
      have hz : p 1 1 = 0 := by
        apply g.injective
        rw [hg, diagonal_zero, map_zero]
      exact (Polynomial.X_ne_zero (R := ℂ)) (by simpa [hp] using hz)

end

end OMA.R_mo_423714_R1
