import Mathlib

namespace OMA.S_mo_281428

open MulOpposite

/-- The subgroup of `FreeAbelianGroup (N × M)` generating the `S`-balanced bilinear relations
for the tensor product `N ⊗_S M` of a right `S`-module `N` and a left `S`-module `M` over a
(not necessarily commutative) ring `S`. -/
def BalancedTensorRel (S : Type) [Ring S] (N : Type) [AddCommGroup N] [Module Sᵐᵒᵖ N]
    (M : Type) [AddCommGroup M] [Module S M] : AddSubgroup (FreeAbelianGroup (N × M)) :=
  AddSubgroup.closure
    ({ z | ∃ n₁ n₂ m, z = FreeAbelianGroup.of (n₁ + n₂, m) -
        FreeAbelianGroup.of (n₁, m) - FreeAbelianGroup.of (n₂, m) } ∪
     { z | ∃ n m₁ m₂, z = FreeAbelianGroup.of (n, m₁ + m₂) -
        FreeAbelianGroup.of (n, m₁) - FreeAbelianGroup.of (n, m₂) } ∪
     { z | ∃ (s : S) (n : N) (m : M), z = FreeAbelianGroup.of (op s • n, m) -
        FreeAbelianGroup.of (n, s • m) })

/-- The balanced tensor product `N ⊗_S M` of a right `S`-module `N` and a left `S`-module `M`
over a (not necessarily commutative) ring `S`. -/
abbrev BalancedTensor (S : Type) [Ring S] (N : Type) [AddCommGroup N] [Module Sᵐᵒᵖ N]
    (M : Type) [AddCommGroup M] [Module S M] : Type :=
  FreeAbelianGroup (N × M) ⧸ BalancedTensorRel S N M

/-- Pure tensor `n ⊗_S m` in `BalancedTensor S N M`. -/
noncomputable def tmul (S : Type) [Ring S] (N : Type) [AddCommGroup N] [Module Sᵐᵒᵖ N]
    (M : Type) [AddCommGroup M] [Module S M] (n : N) (m : M) : BalancedTensor S N M :=
  QuotientAddGroup.mk (FreeAbelianGroup.of (n, m))

/-- A projective resolution `⋯ → L₁ → L₀ → M → 0` of a left `R`-module `M`. -/
structure LeftRes (R : Type) [Ring R] (M : Type) [AddCommGroup M] [Module R M] where
  obj : ℕ → Type
  addCommGroup : ∀ n, AddCommGroup (obj n)
  module : ∀ n, Module R (obj n)
  projective : ∀ n, Module.Projective R (obj n)
  d : ∀ n, obj (n + 1) →ₗ[R] obj n
  ε : obj 0 →ₗ[R] M
  d_comp_d : ∀ n x, d n (d (n + 1) x) = 0
  ε_comp_d : ∀ x, ε (d 0 x) = 0
  exact_zero : ∀ x, ε x = 0 → ∃ y, d 0 y = x
  exact_succ : ∀ n x, d n x = 0 → ∃ y, d (n + 1) y = x
  ε_surj : Function.Surjective ε

instance LeftRes.instAddCommGroup {R : Type} [Ring R] {M : Type} [AddCommGroup M] [Module R M]
    (L : LeftRes R M) (n : ℕ) : AddCommGroup (L.obj n) := L.addCommGroup n

instance LeftRes.instModule {R : Type} [Ring R] {M : Type} [AddCommGroup M] [Module R M]
    (L : LeftRes R M) (n : ℕ) : Module R (L.obj n) := L.module n

instance LeftRes.instProjective {R : Type} [Ring R] {M : Type} [AddCommGroup M] [Module R M]
    (L : LeftRes R M) (n : ℕ) : Module.Projective R (L.obj n) := L.projective n

/-- Restrict a projective `SΛ`-resolution `P` to a projective `S`-resolution via
`SkewMonoidAlgebra.singleOneRingHom`, given projectivity of each term over `S`. -/
noncomputable def restrictRes (S : Type) [Ring S] (Λ : Type) [Group Λ] [MulSemiringAction Λ S]
    (M : Type) [AddCommGroup M] [Module (SkewMonoidAlgebra S Λ) M]
    (P : LeftRes (SkewMonoidAlgebra S Λ) M)
    (hproj : ∀ n, @Module.Projective S _ (P.obj n) _
      (Module.compHom (P.obj n) (SkewMonoidAlgebra.singleOneRingHom (k := S) (G := Λ)))) :
    @LeftRes S _ M _
      (Module.compHom M (SkewMonoidAlgebra.singleOneRingHom (k := S) (G := Λ))) :=
  letI : Module S M := Module.compHom M (SkewMonoidAlgebra.singleOneRingHom (k := S) (G := Λ))
  { obj := P.obj
    addCommGroup := P.addCommGroup
    module := fun n => Module.compHom (P.obj n) (SkewMonoidAlgebra.singleOneRingHom (k := S) (G := Λ))
    projective := hproj
    d := fun n =>
      letI : Module S (P.obj (n + 1)) :=
        Module.compHom (P.obj (n + 1)) (SkewMonoidAlgebra.singleOneRingHom (k := S) (G := Λ))
      letI : Module S (P.obj n) :=
        Module.compHom (P.obj n) (SkewMonoidAlgebra.singleOneRingHom (k := S) (G := Λ))
      { toFun := P.d n
        map_add' := (P.d n).map_add'
        map_smul' := fun s x => (P.d n).map_smul' (SkewMonoidAlgebra.singleOneRingHom s) x }
    ε :=
      letI : Module S (P.obj 0) :=
        Module.compHom (P.obj 0) (SkewMonoidAlgebra.singleOneRingHom (k := S) (G := Λ))
      { toFun := P.ε
        map_add' := P.ε.map_add'
        map_smul' := fun s x => P.ε.map_smul' (SkewMonoidAlgebra.singleOneRingHom s) x }
    d_comp_d := P.d_comp_d
    ε_comp_d := P.ε_comp_d
    exact_zero := P.exact_zero
    exact_succ := P.exact_succ
    ε_surj := P.ε_surj }

/-- The `n`-th cycle subgroup of the complex `N ⊗_S L_•` with differentials `dN`. -/
def TensorCycles (S : Type) [Ring S] (N : Type) [AddCommGroup N] [Module Sᵐᵒᵖ N]
    (M : Type) [AddCommGroup M] [Module S M] (L : LeftRes S M)
    (dN : ∀ n, BalancedTensor S N (L.obj (n + 1)) →+ BalancedTensor S N (L.obj n)) :
    ∀ n, AddSubgroup (BalancedTensor S N (L.obj n))
  | 0 => ⊤
  | k + 1 => (dN k).ker

/-- The `n`-th homology group `Tor^S_n(N, M) = H_n(N ⊗_S L_•)` computed from a projective
resolution `L` and its induced differentials `dN`. -/
abbrev TorGroup (S : Type) [Ring S] (N : Type) [AddCommGroup N] [Module Sᵐᵒᵖ N]
    (M : Type) [AddCommGroup M] [Module S M] (L : LeftRes S M)
    (dN : ∀ n, BalancedTensor S N (L.obj (n + 1)) →+ BalancedTensor S N (L.obj n)) (n : ℕ) : Type :=
  TensorCycles S N M L dN n ⧸ (dN n).range.addSubgroupOf (TensorCycles S N M L dN n)

/-- A chain map `φ_• : L₁ → L₂` of projective `S`-resolutions lifting the identity on `M`. -/
structure IsChainLift (S : Type) [Ring S] (M : Type) [AddCommGroup M] [Module S M]
    (L₁ L₂ : LeftRes S M) (φ : ∀ n, L₁.obj n →ₗ[S] L₂.obj n) : Prop where
  comm_d : ∀ n x, φ n (L₁.d n x) = L₂.d n (φ (n + 1) x)
  comm_ε : ∀ x, L₂.ε (φ 0 x) = L₁.ε x

/--
For a (not necessarily commutative) ring `S`, a two-sided ideal `I` of `S`, a group `Λ` acting on
`S` by ring automorphisms preserving `I`, the smash product `SΛ = SkewMonoidAlgebra S Λ`, and a
right `SΛ`-module `N`:
1. `S / I` carries a canonical left `SΛ`-module structure `(s ⊗ λ) • [x] = [s · (λ • x)]`, and
   admits a projective `SΛ`-resolution `P` whose terms are also projective as left `S`-modules.
2. For every projective `S`-resolution `L` of `S / I`, each `Tor^S_n(N, S / I) = H_n(N ⊗_S L_•)`
   carries a canonical `Λ`-module structure (`DistribMulAction Λ`) which:
   - in degree `0` agrees under `H_0(N ⊗_S L_•) ≃+ N ⊗_S (S / I)` with the formula
     `λ • (n ⊗ [s]) = (n · λ⁻¹) ⊗ [λ • s]`;
   - in every degree `n` is `Λ`-equivariantly isomorphic via any comparison lift `φ : L → P` to
     `H_n(N ⊗_S P_•)` equipped with the chain-level diagonal action
     `λ • (n ⊗ p) = (n · λ⁻¹) ⊗ (λ • p)` for every projective `SΛ`-resolution `P` of `S / I`.
3. Under the change-of-rings identification `N ⊗_{SΛ} (SΛ ⊗_S (S / I)) ≃+ N ⊗_S (S / I)`, the
   naive action `n ⊗ (a ⊗ m) ↦ (n · λ⁻¹) ⊗ (λ a ⊗ m)` is trivial, while the right `Λ`-action on
   `SΛ ⊗_S (S / I)` given by `a ⊗ m ↦ (a λ⁻¹) ⊗ (λ • m)` commutes with the left `SΛ`-action and
   transports to the exact diagonal action `(n · λ⁻¹) ⊗ (λ • m)` on `N ⊗_S (S / I)`.
-/
theorem main :
    ∀ (S : Type) [Ring S] (I : TwoSidedIdeal S)
      (Λ : Type) [Group Λ] [MulSemiringAction Λ S]
      (_hI : ∀ (g : Λ) (x : S), x ∈ I → g • x ∈ I)
      (N : Type) [AddCommGroup N] [Module (SkewMonoidAlgebra S Λ)ᵐᵒᵖ N],
      letI : Module Sᵐᵒᵖ N :=
        Module.compHom N (SkewMonoidAlgebra.singleOneRingHom (k := S) (G := Λ)).op
      ∃ (instQ : Module (SkewMonoidAlgebra S Λ) I.ringCon.Quotient),
        (∀ (g : Λ) (s x : S),
          @HSMul.hSMul _ _ _ (@instHSMul _ _ instQ.toSMul)
            (SkewMonoidAlgebra.single g s) (I.ringCon.mk' x) = I.ringCon.mk' (s * g • x)) ∧
        letI : Module (SkewMonoidAlgebra S Λ) I.ringCon.Quotient := instQ
        letI : Module S I.ringCon.Quotient :=
          Module.compHom I.ringCon.Quotient (SkewMonoidAlgebra.singleOneRingHom (k := S) (G := Λ))
        (∃ (P : LeftRes (SkewMonoidAlgebra S Λ) I.ringCon.Quotient),
          ∀ n, @Module.Projective S _ (P.obj n) _
            (Module.compHom (P.obj n) (SkewMonoidAlgebra.singleOneRingHom (k := S) (G := Λ)))) ∧
        (∀ (L : LeftRes S I.ringCon.Quotient)
           (dN : ∀ n, BalancedTensor S N (L.obj (n + 1)) →+ BalancedTensor S N (L.obj n))
           (_hdN : ∀ n x y, dN n (tmul S N (L.obj (n + 1)) x y) = tmul S N (L.obj n) x (L.d n y))
           (εN : BalancedTensor S N (L.obj 0) →+ BalancedTensor S N I.ringCon.Quotient)
           (_hεN : ∀ x y, εN (tmul S N (L.obj 0) x y) = tmul S N I.ringCon.Quotient x (L.ε y)),
          ∃ (act : ∀ n, DistribMulAction Λ (TorGroup S N I.ringCon.Quotient L dN n)),
            (∃ (e0 : TorGroup S N I.ringCon.Quotient L dN 0 ≃+ BalancedTensor S N I.ringCon.Quotient),
              (∀ z, e0 (QuotientAddGroup.mk ⟨z, trivial⟩) = εN z) ∧
              (∀ (g : Λ) (x : N) (s : S),
                e0 ((act 0).smul g (e0.symm (tmul S N I.ringCon.Quotient x (I.ringCon.mk' s)))) =
                  tmul S N I.ringCon.Quotient
                    (op (SkewMonoidAlgebra.single g⁻¹ (1 : S)) • x)
                    (I.ringCon.mk' (g • s)))) ∧
            (∀ (P : LeftRes (SkewMonoidAlgebra S Λ) I.ringCon.Quotient)
               (hproj : ∀ n, @Module.Projective S _ (P.obj n) _
                 (Module.compHom (P.obj n) (SkewMonoidAlgebra.singleOneRingHom (k := S) (G := Λ))))
               (dNP : ∀ n, BalancedTensor S N ((restrictRes S Λ I.ringCon.Quotient P hproj).obj (n + 1)) →+
                 BalancedTensor S N ((restrictRes S Λ I.ringCon.Quotient P hproj).obj n))
               (_hdNP : ∀ n x y,
                 dNP n (tmul S N ((restrictRes S Λ I.ringCon.Quotient P hproj).obj (n + 1)) x y) =
                   tmul S N ((restrictRes S Λ I.ringCon.Quotient P hproj).obj n) x
                     ((restrictRes S Λ I.ringCon.Quotient P hproj).d n y))
               (φ : ∀ n, L.obj n →ₗ[S] (restrictRes S Λ I.ringCon.Quotient P hproj).obj n)
               (_hφ : IsChainLift S I.ringCon.Quotient L (restrictRes S Λ I.ringCon.Quotient P hproj) φ)
               (actP : ∀ n, DistribMulAction Λ
                 (TorGroup S N I.ringCon.Quotient (restrictRes S Λ I.ringCon.Quotient P hproj) dNP n))
               (_hactP : ∀ n (g : Λ)
                 (z w : TensorCycles S N I.ringCon.Quotient (restrictRes S Λ I.ringCon.Quotient P hproj) dNP n),
                 (∃ (t : BalancedTensor S N ((restrictRes S Λ I.ringCon.Quotient P hproj).obj n) →+
                     BalancedTensor S N ((restrictRes S Λ I.ringCon.Quotient P hproj).obj n)),
                   (∀ (x : N) (p : P.obj n),
                     t (tmul S N ((restrictRes S Λ I.ringCon.Quotient P hproj).obj n) x p) =
                       tmul S N ((restrictRes S Λ I.ringCon.Quotient P hproj).obj n)
                         (op (SkewMonoidAlgebra.single g⁻¹ (1 : S)) • x)
                         (SkewMonoidAlgebra.single g (1 : S) • p)) ∧
                   t z.1 = w.1) →
                 (actP n).smul g (QuotientAddGroup.mk z) = QuotientAddGroup.mk w),
              ∀ n, ∃ (eP : TorGroup S N I.ringCon.Quotient L dN n ≃+
                  TorGroup S N I.ringCon.Quotient (restrictRes S Λ I.ringCon.Quotient P hproj) dNP n),
                (∀ (z : TensorCycles S N I.ringCon.Quotient L dN n)
                   (w : TensorCycles S N I.ringCon.Quotient (restrictRes S Λ I.ringCon.Quotient P hproj) dNP n)
                   (φN : BalancedTensor S N (L.obj n) →+
                     BalancedTensor S N ((restrictRes S Λ I.ringCon.Quotient P hproj).obj n)),
                  (∀ x y, φN (tmul S N (L.obj n) x y) =
                    tmul S N ((restrictRes S Λ I.ringCon.Quotient P hproj).obj n) x (φ n y)) →
                  φN z.1 = w.1 →
                  eP (QuotientAddGroup.mk z) = QuotientAddGroup.mk w) ∧
                (∀ (g : Λ) (c : TorGroup S N I.ringCon.Quotient L dN n),
                  eP ((act n).smul g c) = (actP n).smul g (eP c)))) ∧
        (letI : Module Sᵐᵒᵖ (SkewMonoidAlgebra S Λ) :=
          Module.compHom (SkewMonoidAlgebra S Λ)
            (SkewMonoidAlgebra.singleOneRingHom (k := S) (G := Λ)).op
         ∃ (instInd : Module (SkewMonoidAlgebra S Λ)
             (BalancedTensor S (SkewMonoidAlgebra S Λ) I.ringCon.Quotient)),
           (∀ (a b : SkewMonoidAlgebra S Λ) (m : I.ringCon.Quotient),
             @HSMul.hSMul _ _ _ (@instHSMul _ _ instInd.toSMul) a
               (tmul S (SkewMonoidAlgebra S Λ) I.ringCon.Quotient b m) =
               tmul S (SkewMonoidAlgebra S Λ) I.ringCon.Quotient (a * b) m) ∧
           letI : Module (SkewMonoidAlgebra S Λ)
             (BalancedTensor S (SkewMonoidAlgebra S Λ) I.ringCon.Quotient) := instInd
           ∃ (Φ : BalancedTensor (SkewMonoidAlgebra S Λ) N
               (BalancedTensor S (SkewMonoidAlgebra S Λ) I.ringCon.Quotient) ≃+
               BalancedTensor S N I.ringCon.Quotient),
             (∀ (x : N) (a : SkewMonoidAlgebra S Λ) (m : I.ringCon.Quotient),
               Φ (tmul (SkewMonoidAlgebra S Λ) N _ x
                 (tmul S (SkewMonoidAlgebra S Λ) I.ringCon.Quotient a m)) =
                 tmul S N I.ringCon.Quotient (op a • x) m) ∧
             (∀ (g : Λ) (x : N) (a : SkewMonoidAlgebra S Λ) (m : I.ringCon.Quotient),
               tmul (SkewMonoidAlgebra S Λ) N _
                 (op (SkewMonoidAlgebra.single g⁻¹ (1 : S)) • x)
                 (tmul S (SkewMonoidAlgebra S Λ) I.ringCon.Quotient
                   (SkewMonoidAlgebra.single g (1 : S) * a) m) =
                 tmul (SkewMonoidAlgebra S Λ) N _ x
                   (tmul S (SkewMonoidAlgebra S Λ) I.ringCon.Quotient a m)) ∧
             (∀ (g : Λ),
               ∃ (rg : BalancedTensor S (SkewMonoidAlgebra S Λ) I.ringCon.Quotient →ₗ[SkewMonoidAlgebra S Λ]
                   BalancedTensor S (SkewMonoidAlgebra S Λ) I.ringCon.Quotient),
                 (∀ (a : SkewMonoidAlgebra S Λ) (m : I.ringCon.Quotient),
                   rg (tmul S (SkewMonoidAlgebra S Λ) I.ringCon.Quotient a m) =
                     tmul S (SkewMonoidAlgebra S Λ) I.ringCon.Quotient
                       (a * SkewMonoidAlgebra.single g⁻¹ (1 : S))
                       (SkewMonoidAlgebra.single g (1 : S) • m)) ∧
                 (∀ (x : N) (a : SkewMonoidAlgebra S Λ) (m : I.ringCon.Quotient),
                   Φ (tmul (SkewMonoidAlgebra S Λ) N _ x
                     (rg (tmul S (SkewMonoidAlgebra S Λ) I.ringCon.Quotient a m))) =
                     tmul S N I.ringCon.Quotient
                       (op (SkewMonoidAlgebra.single g⁻¹ (1 : S)) • (op a • x))
                       (SkewMonoidAlgebra.single g (1 : S) • m)))) := by
  sorry

end OMA.S_mo_281428
