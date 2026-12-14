import Mathlib.Algebra.Ring.Defs

/-!
# Categorical Künneth theorem for module categories over a pushout of commutative algebras

Formalization of `mo-35309`: given two commutative `R`-algebras `A` and `B`
with pushout `P = A ⊗_R B` in commutative `R`-algebras, how is the category of
modules (and DG-modules) over `P` related to the module categories over `A` and
`B`?

From only the ring-level universal property of the pushout `P = A ⊗_R B` and
the `R`-bilinear universal property of the tensor product `M ⊗_R N`, we prove
constructively:

1. **Object equivalence (`Mod_{A ⊗_R B} ≃ Bimod_{A,B/R}`)**: `P`-module
   structures on an abelian group `M` are in canonical bijection with pairs of
   commuting `A`- and `B`-module actions on `M` that agree along `R`.
2. **Morphism equivalence (full & faithful)**: an additive map `f : M → N`
   between `P`-modules is `P`-linear if and only if it is simultaneously
   `A`-linear and `B`-linear.
3. **External Künneth tensor product & Hom-tensor adjunction**: for any
   `A`-module `M`, `B`-module `N`, and `R`-tensor product `T = M ⊗_R N`, `T`
   carries a unique `P`-module structure extending `(a ⊗ b) · (m ⊗ n) =
   (a · m) ⊗ (b · n)`, yielding the canonical Künneth adjunction bijections
   `Hom_P(M ⊗_R N, K) ≅ Bilin_{A,B/R}(M, N; K) ≅ Hom_A(M, Hom_B(N, K))`.
4. **DG-module Künneth tensor product**: given DG-module structures `(d_M, ε_M)`
   on `M` and `(d_N, ε_N)` on `N` (where `ε` is the grading parity involution),
   `T = M ⊗_R N` carries a unique `P`-linear DG-module structure `(d_T, ε_T)`
   with Koszul-sign differential `d_T(m ⊗ n) = d_M(m) ⊗ n + ε_M(m) ⊗ d_N(n)`
   and parity `ε_T(m ⊗ n) = ε_M(m) ⊗ ε_N(n)`.
-/

namespace OMA.S_mo_35309

/-- An additive group homomorphism. -/
def IsAddHom {M N : Type} [AddCommGroup M] [AddCommGroup N] (f : M → N) : Prop :=
  ∀ x y : M, f (x + y) = f x + f y

/-- A unital ring homomorphism. -/
def IsRingHom {R S : Type} [Ring R] [Ring S] (f : R → S) : Prop :=
  f 1 = 1 ∧ (∀ x y : R, f (x + y) = f x + f y) ∧ (∀ x y : R, f (x * y) = f x * f y)

/-- Universal property of `P = A ⊗_R B` as the pushout of commutative
`R`-algebras `A` and `B` into arbitrary rings `E` via commuting `R`-balanced
pairs of ring homomorphisms. -/
def IsRingPushout {R A B P : Type}
    [CommRing R] [CommRing A] [CommRing B] [CommRing P]
    (ιA : R → A) (ιB : R → B) (inA : A → P) (inB : B → P) : Prop :=
  IsRingHom ιA ∧ IsRingHom ιB ∧ IsRingHom inA ∧ IsRingHom inB ∧
  (∀ r : R, inA (ιA r) = inB (ιB r)) ∧
  (∀ (E : Type) [Ring E] (fA : A → E) (fB : B → E),
    IsRingHom fA → IsRingHom fB →
    (∀ r : R, fA (ιA r) = fB (ιB r)) →
    (∀ (a : A) (b : B), fA a * fB b = fB b * fA a) →
    ∃ u : P → E,
      (IsRingHom u ∧ (∀ a : A, u (inA a) = fA a) ∧ (∀ b : B, u (inB b) = fB b)) ∧
      (∀ u' : P → E, IsRingHom u' →
        (∀ a : A, u' (inA a) = fA a) →
        (∀ b : B, u' (inB b) = fB b) →
        ∀ p : P, u' p = u p))

/-- Left module action of a ring `R` on an abelian group `M`. -/
def IsModuleAction {R M : Type} [Ring R] [AddCommGroup M] (smul : R → M → M) : Prop :=
  (∀ m : M, smul 1 m = m) ∧
  (∀ r s : R, ∀ m : M, smul (r * s) m = smul r (smul s m)) ∧
  (∀ r s : R, ∀ m : M, smul (r + s) m = smul r m + smul s m) ∧
  (∀ r : R, ∀ m1 m2 : M, smul r (m1 + m2) = smul r m1 + smul r m2)

/-- An `R`-linear map between `R`-modules. -/
def IsLinearMap {R M N : Type} [Ring R] [AddCommGroup M] [AddCommGroup N]
    (smulM : R → M → M) (smulN : R → N → N) (f : M → N) : Prop :=
  IsAddHom f ∧ ∀ (r : R) (m : M), f (smulM r m) = smulN r (f m)

/-- An `R`-balanced biadditive map `M × N → K`. -/
def IsRBilinear {R M N K : Type} [Ring R]
    [AddCommGroup M] [AddCommGroup N] [AddCommGroup K]
    (smulM : R → M → M) (smulN : R → N → N) (φ : M → N → K) : Prop :=
  (∀ m1 m2 n, φ (m1 + m2) n = φ m1 n + φ m2 n) ∧
  (∀ m n1 n2, φ m (n1 + n2) = φ m n1 + φ m n2) ∧
  (∀ r m n, φ (smulM r m) n = φ m (smulN r n))

/-- Universal property of the `R`-tensor product `T = M ⊗_R N`. -/
def IsRTensorProduct {R M N T : Type} [Ring R]
    [AddCommGroup M] [AddCommGroup N] [AddCommGroup T]
    (smulM : R → M → M) (smulN : R → N → N) (tmul : M → N → T) : Prop :=
  IsRBilinear smulM smulN tmul ∧
  (∀ (K : Type) [AddCommGroup K] (φ : M → N → K),
    IsRBilinear smulM smulN φ →
    ∃ h : T → K,
      (IsAddHom h ∧ ∀ m n, h (tmul m n) = φ m n) ∧
      (∀ h' : T → K, IsAddHom h' → (∀ m n, h' (tmul m n) = φ m n) → ∀ t : T, h' t = h t))

/-- A DG-module over a ring `A`: an `A`-module with `A`-linear differential `d`
(`d² = 0`) and grading parity involution `ε` (`ε² = id`, `d ∘ ε = -ε ∘ d`). -/
def IsDGModule {A M : Type} [Ring A] [AddCommGroup M]
    (smulA : A → M → M) (d ε : M → M) : Prop :=
  IsModuleAction smulA ∧
  IsLinearMap smulA smulA d ∧
  IsLinearMap smulA smulA ε ∧
  (∀ m : M, d (d m) = 0) ∧
  (∀ m : M, ε (ε m) = m) ∧
  (∀ m : M, d (ε m) = -ε (d m))

theorem main :
    ∀ (R A B P : Type) [CommRing R] [CommRing A] [CommRing B] [CommRing P]
      (ιA : R → A) (ιB : R → B) (inA : A → P) (inB : B → P),
      IsRingPushout ιA ιB inA inB →
      -- 1. Object equivalence: P-module structures ↔ R-balanced commuting (A, B)-actions.
      ((∀ (M : Type) [AddCommGroup M] (smulA : A → M → M) (smulB : B → M → M),
          IsModuleAction smulA → IsModuleAction smulB →
          (∀ r m, smulA (ιA r) m = smulB (ιB r) m) →
          (∀ a b m, smulA a (smulB b m) = smulB b (smulA a m)) →
          ∃ smulP : P → M → M,
            (IsModuleAction smulP ∧
              (∀ a m, smulP (inA a) m = smulA a m) ∧
              (∀ b m, smulP (inB b) m = smulB b m)) ∧
            (∀ smulP' : P → M → M, IsModuleAction smulP' →
              (∀ a m, smulP' (inA a) m = smulA a m) →
              (∀ b m, smulP' (inB b) m = smulB b m) →
              ∀ p m, smulP' p m = smulP p m)) ∧
       (∀ (M : Type) [AddCommGroup M] (smulP : P → M → M),
          IsModuleAction smulP →
          IsModuleAction (fun a m => smulP (inA a) m) ∧
          IsModuleAction (fun b m => smulP (inB b) m) ∧
          (∀ r m, smulP (inA (ιA r)) m = smulP (inB (ιB r)) m) ∧
          (∀ a b m, smulP (inA a) (smulP (inB b) m) = smulP (inB b) (smulP (inA a) m)))) ∧
      -- 2. Morphism equivalence: P-linear ↔ A-linear ∧ B-linear.
      (∀ (M N : Type) [AddCommGroup M] [AddCommGroup N]
          (smulPM : P → M → M) (smulPN : P → N → N) (f : M → N),
          IsModuleAction smulPM → IsModuleAction smulPN →
          (IsLinearMap smulPM smulPN f ↔
            IsLinearMap (fun a m => smulPM (inA a) m) (fun a n => smulPN (inA a) n) f ∧
            IsLinearMap (fun b m => smulPM (inB b) m) (fun b n => smulPN (inB b) n) f)) ∧
      -- 3 & 4. External Künneth tensor product, Hom-tensor adjunction, and DG-module compatibility.
      (∀ (M N T : Type) [AddCommGroup M] [AddCommGroup N] [AddCommGroup T]
          (smulA : A → M → M) (smulB : B → N → N) (tmul : M → N → T),
          IsModuleAction smulA → IsModuleAction smulB →
          IsRTensorProduct (fun r m => smulA (ιA r) m) (fun r n => smulB (ιB r) n) tmul →
          ∃ smulPT : P → T → T,
            (IsModuleAction smulPT ∧
              (∀ a m n, smulPT (inA a) (tmul m n) = tmul (smulA a m) n) ∧
              (∀ b m n, smulPT (inB b) (tmul m n) = tmul m (smulB b n))) ∧
            (∀ smulPT' : P → T → T, IsModuleAction smulPT' →
              (∀ a m n, smulPT' (inA a) (tmul m n) = tmul (smulA a m) n) →
              (∀ b m n, smulPT' (inB b) (tmul m n) = tmul m (smulB b n)) →
              ∀ p t, smulPT' p t = smulPT p t) ∧
            -- 3b. Künneth Hom-tensor adjunction: Hom_P(M ⊗_R N, K) ≅ Hom_A(M, Hom_B(N, K)).
            (∀ (K : Type) [AddCommGroup K] (smulPK : P → K → K),
              IsModuleAction smulPK →
              (∀ h : T → K, IsLinearMap smulPT smulPK h →
                (∀ m, IsLinearMap smulB (fun b k => smulPK (inB b) k) (fun n => h (tmul m n))) ∧
                (∀ m1 m2 n, h (tmul (m1 + m2) n) = h (tmul m1 n) + h (tmul m2 n)) ∧
                (∀ a m n, h (tmul (smulA a m) n) = smulPK (inA a) (h (tmul m n)))) ∧
              (∀ ψ : M → N → K,
                (∀ m, IsLinearMap smulB (fun b k => smulPK (inB b) k) (ψ m)) →
                (∀ m1 m2 n, ψ (m1 + m2) n = ψ m1 n + ψ m2 n) →
                (∀ a m n, ψ (smulA a m) n = smulPK (inA a) (ψ m n)) →
                ∃ h : T → K,
                  (IsLinearMap smulPT smulPK h ∧ ∀ m n, h (tmul m n) = ψ m n) ∧
                  (∀ h' : T → K, IsLinearMap smulPT smulPK h' →
                    (∀ m n, h' (tmul m n) = ψ m n) → ∀ t, h' t = h t))) ∧
            -- 4. DG-module Künneth tensor product (Koszul sign differential & parity).
            (∀ (dM εM : M → M) (dN εN : N → N),
              IsDGModule smulA dM εM → IsDGModule smulB dN εN →
              ∃ (dT εT : T → T),
                IsDGModule smulPT dT εT ∧
                (∀ m n, dT (tmul m n) = tmul (dM m) n + tmul (εM m) (dN n)) ∧
                (∀ m n, εT (tmul m n) = tmul (εM m) (εN n)) ∧
                (∀ dT' εT' : T → T,
                  IsAddHom dT' → IsAddHom εT' →
                  (∀ m n, dT' (tmul m n) = tmul (dM m) n + tmul (εM m) (dN n)) →
                  (∀ m n, εT' (tmul m n) = tmul (εM m) (εN n)) →
                  (∀ t, dT' t = dT t) ∧ (∀ t, εT' t = εT t)))) := by
  sorry

end OMA.S_mo_35309
