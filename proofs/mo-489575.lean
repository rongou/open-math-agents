import OMAStatements.S_mo_489575
import Mathlib.Tactic

open OMA.S_mo_489575

noncomputable section

namespace OMA.S_mo_489575.Helper

section General

variable {R A M : Type} [CommRing R] [CommRing A] [Algebra R A]
  [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]

private lemma square_left (L : LeibnizAlgebroid R A M) (x y : M) :
    L.bracket (L.bracket x x) y = 0 :=
  add_right_cancel ((L.leibniz x x y).symm.trans (zero_add _).symm)

private lemma span_square_left (L : LeibnizAlgebroid R A M) (y : M) :
    Submodule.span R (Set.range fun x : M => L.bracket x x) ≤
      LinearMap.ker (L.bracket.flip y) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨x, rfl⟩
  exact LinearMap.mem_ker.mpr (square_left L x y)

private lemma square_mem (L : LeibnizAlgebroid R A M) (x : M) :
    L.bracket x x ∈ leibnizKernel L :=
  Submodule.mem_sInf.mpr fun _ hI => hI.1 x

private lemma bracket_mem_left (L : LeibnizAlgebroid R A M) {u : M}
    (hu : u ∈ leibnizKernel L) (y : M) : L.bracket u y ∈ leibnizKernel L :=
  Submodule.mem_sInf.mpr fun I hI => hI.2.1 u (Submodule.mem_sInf.mp hu I hI) y

private lemma bracket_mem_right (L : LeibnizAlgebroid R A M) (y : M) {u : M}
    (hu : u ∈ leibnizKernel L) : L.bracket y u ∈ leibnizKernel L :=
  Submodule.mem_sInf.mpr fun I hI => hI.2.2 y u (Submodule.mem_sInf.mp hu I hI)

private lemma kernel_le_anchor (L : LeibnizAlgebroid R A M) :
    leibnizKernel L ≤ LinearMap.ker L.anchor := by
  apply sInf_le
  refine ⟨?_, ?_, ?_⟩
  · intro x
    apply LinearMap.mem_ker.mpr
    ext a
    simp [L.anchor_bracket]
  · intro u hu y
    rw [LinearMap.mem_ker] at hu ⊢
    ext a
    simp [L.anchor_bracket, hu]
  · intro y u hu
    rw [LinearMap.mem_ker] at hu ⊢
    ext a
    simp [L.anchor_bracket, hu]

private abbrev qmk (L : LeibnizAlgebroid R A M) (x : M) : M ⧸ leibnizKernel L :=
  Submodule.Quotient.mk x

private def quotBracketFun (L : LeibnizAlgebroid R A M) :
    (M ⧸ leibnizKernel L) → (M ⧸ leibnizKernel L) → (M ⧸ leibnizKernel L) :=
  Quotient.lift₂ (fun x y => qmk L (L.bracket x y)) (by
    intro x₁ y₁ x₂ y₂ hx hy
    change (leibnizKernel L).quotientRel x₁ x₂ at hx
    change (leibnizKernel L).quotientRel y₁ y₂ at hy
    apply Quotient.sound
    change (leibnizKernel L).quotientRel (L.bracket x₁ y₁) (L.bracket x₂ y₂)
    rw [Submodule.quotientRel_def] at hx hy ⊢
    have hsum : L.bracket x₁ y₁ - L.bracket x₂ y₂ =
        L.bracket (x₁ - x₂) y₁ + L.bracket x₂ (y₁ - y₂) := by
      simp only [map_sub, LinearMap.sub_apply]
      abel
    rw [hsum]
    exact (leibnizKernel L).add_mem (bracket_mem_left L hx y₁) (bracket_mem_right L x₂ hy))

private def quotBracket (L : LeibnizAlgebroid R A M) :
    (M ⧸ leibnizKernel L) →ₗ[R] (M ⧸ leibnizKernel L) →ₗ[R] (M ⧸ leibnizKernel L) where
  toFun q₁ :=
    { toFun := quotBracketFun L q₁
      map_add' := fun q₂ q₃ => by
        induction q₁ using Submodule.Quotient.induction_on
        rename_i x
        induction q₂ using Submodule.Quotient.induction_on
        rename_i y
        induction q₃ using Submodule.Quotient.induction_on
        rename_i z
        change qmk L (L.bracket x (y + z)) = qmk L (L.bracket x y) + qmk L (L.bracket x z)
        simp only [qmk, map_add, Submodule.Quotient.mk_add]
      map_smul' := fun r q₂ => by
        induction q₁ using Submodule.Quotient.induction_on
        rename_i x
        induction q₂ using Submodule.Quotient.induction_on
        rename_i y
        change qmk L (L.bracket x (r • y)) = r • qmk L (L.bracket x y)
        simp only [qmk, map_smul, Submodule.Quotient.mk_smul] }
  map_add' := fun q₁ q₂ => by
    apply LinearMap.ext
    intro q₃
    induction q₁ using Submodule.Quotient.induction_on
    rename_i x
    induction q₂ using Submodule.Quotient.induction_on
    rename_i y
    induction q₃ using Submodule.Quotient.induction_on
    rename_i z
    change qmk L (L.bracket (x + y) z) = qmk L (L.bracket x z) + qmk L (L.bracket y z)
    simp only [qmk, map_add, LinearMap.add_apply, Submodule.Quotient.mk_add]
  map_smul' := fun r q₁ => by
    apply LinearMap.ext
    intro q₂
    induction q₁ using Submodule.Quotient.induction_on
    rename_i x
    induction q₂ using Submodule.Quotient.induction_on
    rename_i y
    change qmk L (L.bracket (r • x) y) = r • qmk L (L.bracket x y)
    simp only [qmk, map_smul, LinearMap.smul_apply, Submodule.Quotient.mk_smul]

private def quotLie (L : LeibnizAlgebroid R A M) : LieAlgebroid R A (M ⧸ leibnizKernel L) where
  bracket := quotBracket L
  leibniz := fun q₁ q₂ q₃ => by
    induction q₁ using Submodule.Quotient.induction_on
    rename_i x
    induction q₂ using Submodule.Quotient.induction_on
    rename_i y
    induction q₃ using Submodule.Quotient.induction_on
    rename_i z
    change qmk L (L.bracket x (L.bracket y z)) =
      qmk L (L.bracket (L.bracket x y) z) + qmk L (L.bracket y (L.bracket x z))
    simp only [qmk, L.leibniz x y z, Submodule.Quotient.mk_add]
  anchor := (leibnizKernel L).liftQ L.anchor (kernel_le_anchor L)
  anchor_deriv := fun q a b => by
    induction q using Submodule.Quotient.induction_on
    rename_i x
    exact L.anchor_deriv x a b
  anchor_bracket := fun q₁ q₂ a => by
    induction q₁ using Submodule.Quotient.induction_on
    rename_i x
    induction q₂ using Submodule.Quotient.induction_on
    rename_i y
    exact L.anchor_bracket x y a
  bracket_smul_right := fun q₁ q₂ a => by
    induction q₁ using Submodule.Quotient.induction_on
    rename_i x
    induction q₂ using Submodule.Quotient.induction_on
    rename_i y
    change qmk L (L.bracket x (a • y)) =
      a • qmk L (L.bracket x y) + L.anchor x a • qmk L y
    simp only [qmk, L.bracket_smul_right, Submodule.Quotient.mk_add, Submodule.Quotient.mk_smul]
  alt := fun q => by
    induction q using Submodule.Quotient.induction_on
    rename_i x
    exact (Submodule.Quotient.mk_eq_zero (leibnizKernel L)).mpr (square_mem L x)

private def quotHom (L : LeibnizAlgebroid R A M) :
    LeibnizAlgebroidHom L (quotLie L).toLeibnizAlgebroid where
  toLinearMap := (leibnizKernel L).mkQ
  map_bracket := fun _ _ => rfl
  map_anchor := fun _ => rfl

private lemma kernel_le_hom {N : Type} [AddCommGroup N] [Module R N] [Module A N]
    [IsScalarTower R A N] {L : LeibnizAlgebroid R A M} {L' : LieAlgebroid R A N}
    (φ : LeibnizAlgebroidHom L L'.toLeibnizAlgebroid) :
    leibnizKernel L ≤ LinearMap.ker φ.toLinearMap := by
  apply sInf_le
  refine ⟨?_, ?_, ?_⟩
  · intro x
    rw [LinearMap.mem_ker, φ.map_bracket]
    exact L'.alt _
  · intro u hu y
    rw [LinearMap.mem_ker] at hu ⊢
    rw [φ.map_bracket, hu, map_zero, LinearMap.zero_apply]
  · intro y u hu
    rw [LinearMap.mem_ker] at hu ⊢
    rw [φ.map_bracket, hu, map_zero]

private lemma universal (L : LeibnizAlgebroid R A M) :
    ∃ (Q : Type) (_ : AddCommGroup Q) (_ : Module R Q) (_ : Module A Q)
      (_ : IsScalarTower R A Q) (LQ : LieAlgebroid R A Q)
      (π : LeibnizAlgebroidHom L LQ.toLeibnizAlgebroid),
      Function.Surjective π.toLinearMap ∧
      LinearMap.ker π.toLinearMap = leibnizKernel L ∧
      ∀ (N : Type) [AddCommGroup N] [Module R N] [Module A N] [IsScalarTower R A N]
        (L' : LieAlgebroid R A N) (φ : LeibnizAlgebroidHom L L'.toLeibnizAlgebroid),
        ∃! ψ : LeibnizAlgebroidHom LQ.toLeibnizAlgebroid L'.toLeibnizAlgebroid,
          ∀ x : M, ψ.toLinearMap (π.toLinearMap x) = φ.toLinearMap x := by
  refine ⟨M ⧸ leibnizKernel L, inferInstance, inferInstance, inferInstance, inferInstance,
    quotLie L, quotHom L, (leibnizKernel L).mkQ_surjective, (leibnizKernel L).ker_mkQ, ?_⟩
  intro N _ _ _ _ L' φ
  refine ⟨{
    toLinearMap := (leibnizKernel L).liftQ φ.toLinearMap (kernel_le_hom φ)
    map_bracket := fun q₁ q₂ => by
      induction q₁ using Submodule.Quotient.induction_on
      rename_i x
      induction q₂ using Submodule.Quotient.induction_on
      rename_i y
      exact φ.map_bracket x y
    map_anchor := fun q => by
      induction q using Submodule.Quotient.induction_on
      rename_i x
      exact φ.map_anchor x
  }, fun _ => rfl, ?_⟩
  intro ψ hψ
  cases ψ
  congr 1
  apply LinearMap.ext
  intro q
  induction q using Submodule.Quotient.induction_on
  rename_i x
  exact hψ x

private lemma lie_identities (L' : LieAlgebroid R A M) :
    leibnizKernel L'.toLeibnizAlgebroid = ⊥ ∧
    (∀ x y : M, L'.bracket x y = -L'.bracket y x) ∧
    (∀ (a : A) (x y : M),
      L'.bracket (a • x) y = a • L'.bracket x y - (L'.anchor y a) • x) := by
  have skew (x y : M) : L'.bracket x y = -L'.bracket y x := by
    have h := L'.alt (x + y)
    simp only [map_add, LinearMap.add_apply, L'.alt, zero_add, add_zero] at h
    calc
      L'.bracket x y = (L'.bracket x y + L'.bracket y x) - L'.bracket y x := by abel
      _ = -L'.bracket y x := by rw [add_comm (L'.bracket x y) (L'.bracket y x), h, zero_sub]
  refine ⟨?_, skew, ?_⟩
  · apply le_bot_iff.mp
    apply sInf_le
    refine ⟨?_, ?_, ?_⟩
    · intro x
      rw [Submodule.mem_bot]
      exact L'.alt x
    · intro u hu y
      rw [Submodule.mem_bot] at hu ⊢
      rw [hu, map_zero, LinearMap.zero_apply]
    · intro y u hu
      rw [Submodule.mem_bot] at hu ⊢
      rw [hu, map_zero]
  · intro a x y
    rw [skew (a • x) y, L'.bracket_smul_right, skew y x, smul_neg]
    abel

end General

private lemma classical_kernel {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
    (L : LeibnizAlgebroid R R M) :
    leibnizKernel L = Submodule.span R (Set.range fun x : M => L.bracket x x) ∧
    ∀ u ∈ leibnizKernel L, ∀ y : M, L.bracket u y = 0 := by
  let S : Submodule R M := Submodule.span R (Set.range fun x : M => L.bracket x x)
  have sq (x : M) : L.bracket x x ∈ S := Submodule.subset_span ⟨x, rfl⟩
  have left (u : M) (hu : u ∈ S) (y : M) : L.bracket u y = 0 :=
    LinearMap.mem_ker.mp (span_square_left L y hu)
  have right (y : M) : S ≤ S.comap (L.bracket y) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x, rfl⟩
    change L.bracket y (L.bracket x x) ∈ S
    let v := L.bracket y x
    have h : L.bracket y (L.bracket x x) =
        L.bracket (v + x) (v + x) - L.bracket v v - L.bracket x x := by
      rw [L.leibniz]
      change L.bracket v x + L.bracket x v = _
      simp only [map_add, LinearMap.add_apply]
      abel
    rw [h]
    exact S.sub_mem (S.sub_mem (sq (v + x)) (sq v)) (sq x)
  have heq : leibnizKernel L = S := by
    apply le_antisymm
    · apply sInf_le
      exact ⟨sq, fun u hu y => by rw [left u hu y]; exact S.zero_mem,
        fun y _ hu => right y hu⟩
    · exact Submodule.span_le.mpr (by rintro _ ⟨x, rfl⟩; exact square_mem L x)
  exact ⟨heq, fun u hu y => left u (heq ▸ hu) y⟩

private abbrev ExM := (ℤ × ℤ × ℤ) × (ℤ × ℤ)

private def exAction (a : ℤ × ℤ) (u : ExM) : ExM :=
  ((a.1 * u.1.1, a.1 * u.1.2.1, a.1 * u.1.2.2), (a.2 * u.2.1, a.2 * u.2.2))

local instance exModule : Module (ℤ × ℤ) ExM where
  smul := exAction
  one_smul u := by change exAction 1 u = u; ext <;> simp [exAction]
  mul_smul a b u := by
    change exAction (a * b) u = exAction a (exAction b u)
    ext <;> simp [exAction, mul_assoc]
  smul_zero a := by change exAction a 0 = 0; ext <;> simp [exAction]
  smul_add a u v := by
    change exAction a (u + v) = exAction a u + exAction a v
    ext <;> simp [exAction, mul_add]
  add_smul a b u := by
    change exAction (a + b) u = exAction a u + exAction b u
    ext <;> simp [exAction, add_mul]
  zero_smul u := by change exAction 0 u = 0; ext <;> simp [exAction]

private def exBracketFun (u v : ExM) : ExM :=
  ((0, u.2.1 * v.1.1, u.1.1 * v.1.2.1 - u.1.2.1 * v.1.1 + u.2.2 * v.1.1),
    (0, u.1.1 * v.2.1))

private def exBracket : ExM →ₗ[ℤ] ExM →ₗ[ℤ] ExM where
  toFun u :=
    { toFun := exBracketFun u
      map_add' := fun v w => by
        change exBracketFun u (v + w) = exBracketFun u v + exBracketFun u w
        ext <;> simp [exBracketFun] <;> ring
      map_smul' := fun r v => by
        change exBracketFun u (r • v) = r • exBracketFun u v
        ext <;> simp [exBracketFun] <;> ring }
  map_add' u v := by
    apply LinearMap.ext
    intro w
    change exBracketFun (u + v) w = exBracketFun u w + exBracketFun v w
    ext <;> simp [exBracketFun] <;> ring
  map_smul' r u := by
    apply LinearMap.ext
    intro v
    change exBracketFun (r • u) v = r • exBracketFun u v
    ext <;> simp [exBracketFun] <;> ring

private lemma obstruction :
    ∃ (M : Type) (_ : AddCommGroup M) (_ : Module (ℤ × ℤ) M)
      (L : LeibnizAlgebroid ℤ (ℤ × ℤ) M) (x y : M) (a : ℤ × ℤ),
    a • L.bracket x x ∉ Submodule.span ℤ (Set.range fun u : M => L.bracket u u) ∧
    L.bracket (a • L.bracket x x) y ≠ 0 := by
  let L : LeibnizAlgebroid ℤ (ℤ × ℤ) ExM :=
    { bracket := exBracket
      leibniz := fun u v w => by
        change exBracketFun u (exBracketFun v w) =
          exBracketFun (exBracketFun u v) w + exBracketFun v (exBracketFun u w)
        ext <;> simp [exBracketFun] <;> ring
      anchor := 0
      anchor_deriv := fun _ _ _ => by simp
      anchor_bracket := fun _ _ _ => by simp
      bracket_smul_right := fun u v a => by
        change exBracketFun u (exAction a v) = exAction a (exBracketFun u v) + exAction 0 v
        ext <;> simp [exBracketFun, exAction] <;> ring }
  let x : ExM := ((1, 0, 0), (1, 0))
  let y : ExM := ((1, 0, 0), (0, 0))
  let a : ℤ × ℤ := (1, 0)
  have hne : L.bracket (a • L.bracket x x) y ≠ 0 := by
    intro h
    change exBracketFun (exAction a (exBracketFun x x)) y = 0 at h
    have hc := congrArg (fun m : ExM => m.1.2.2) h
    norm_num [x, y, a, exAction, exBracketFun] at hc
  refine ⟨ExM, inferInstance, exModule, L, x, y, a, ?_, hne⟩
  intro hm
  exact hne (LinearMap.mem_ker.mp (span_square_left L y hm))

end OMA.S_mo_489575.Helper

open OMA.S_mo_489575.Helper

theorem OMA.solution : type_of% @OMA.S_mo_489575.main := by
  refine ⟨?_, ?_, ?_, ?_, obstruction⟩
  · intro R A M _ _ _ _ _ _ _ L
    exact universal L
  · intro R A M _ _ _ _ _ _ _ L u hu
    exact LinearMap.mem_ker.mp (kernel_le_anchor L hu)
  · intro R A M _ _ _ _ _ _ _ L
    exact lie_identities L
  · intro R M _ _ _ L
    exact classical_kernel L
