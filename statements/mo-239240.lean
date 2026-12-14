import Mathlib.Logic.Basic

/-!
# Explicit Calculations of Small Homotopy Limits of Cochain Complexes (`mo-239240`)

Formalization of the explicit path-object, homotopy-pullback, inductive Reedy fibrant
replacement, and Dwyer-Spalinski verification criterion answering MathOverflow 239240
(*Explicit calculations of small homotopy limits of CDGAs*):

1. **Explicit path object `pathObj C`**: For any non-negatively graded cochain complex `C`,
   `(pathObj C).X 0 = C.X 0 × C.X 0` and `(pathObj C).X (n + 1) = C.X (n + 1) × C.X (n + 1) ×
   C.X n` with differential `d(x, y, h) = (dx, dy, y - x - dh)`. The constant-path map
   `pathConst C : C → pathObj C` is a chain homotopy equivalence (hence a quasi-isomorphism),
   and the endpoint evaluation `(pathEval0 C, pathEval1 C)` is degreewise surjective
   (a projective fibration).
2. **Explicit mapping-path factorization & homotopy pullback**: Every cochain map `f : A → C`
   factors as a chain homotopy equivalence `A → mapPath f` followed by a degreewise surjection
   `mapPath f ↠ C`. The explicit homotopy pullback `hoPullback f g` is canonically isomorphic
   to the ordinary pullback of `A × B → C × C ← pathObj C`.
3. **Inductive Reedy fibrant replacement & splitting into subcalculations (Questions 1 & 2)**:
   For any two-layer commuting diagram `D₁, D₂ ⇉ (A → C ← B)`, inductively factoring `A → C`
   and `B → C` into `A → A' ↠ C` and `B → B' ↠ C`, taking the intermediate honest pullback
   `P = strictPullback f' g'`, and factoring `Dᵢ → P` into `Dᵢ → Dᵢ' ↠ P` produces an entrywise
   chain-homotopy-equivalent Reedy fibrant replacement (all structure and matching corner maps
   degreewise surjective) whose honest limit `strictPullback` over `P` splits the homotopy limit
   into nested homotopy pullbacks.
4. **Verification criterion (Question 3, dual of Dwyer-Spalinski Prop. 10.6)**: Whenever
   `f : A → C` is degreewise surjective (a fibration), the canonical inclusion
   `strictPullback f g → hoPullback f g` is a quasi-isomorphism (induces a bijection on
   cohomology `H^n` in every degree `n : Nat`).
-/

namespace OMA.S_mo_239240

universe u

/-- A non-negatively graded cochain complex of abelian groups `(X^n, d^n)` with `d(d x) = 0`. -/
structure CochainComplex where
  X : Nat → Type u
  zero : ∀ n : Nat, X n
  add : ∀ n : Nat, X n → X n → X n
  neg : ∀ n : Nat, X n → X n
  add_assoc : ∀ (n : Nat) (a b c : X n), add n (add n a b) c = add n a (add n b c)
  zero_add : ∀ (n : Nat) (a : X n), add n (zero n) a = a
  add_comm : ∀ (n : Nat) (a b : X n), add n a b = add n b a
  neg_add_cancel : ∀ (n : Nat) (a : X n), add n (neg n a) a = zero n
  d : ∀ n : Nat, X n → X (n + 1)
  d_add : ∀ (n : Nat) (x y : X n), d n (add n x y) = add (n + 1) (d n x) (d n y)
  d_sq : ∀ (n : Nat) (x : X n), d (n + 1) (d n x) = zero (n + 2)

/-- A morphism of cochain complexes (additive in each degree and commuting with `d`). -/
structure CochainMap (A B : CochainComplex.{u}) where
  toFun : ∀ n : Nat, A.X n → B.X n
  map_add : ∀ (n : Nat) (x y : A.X n), toFun n (A.add n x y) = B.add n (toFun n x) (toFun n y)
  comm_d : ∀ (n : Nat) (x : A.X n), B.d n (toFun n x) = toFun (n + 1) (A.d n x)

/-- Composition of cochain maps. -/
def CochainMap.comp {A B C : CochainComplex.{u}}
    (g : CochainMap B C) (f : CochainMap A B) : CochainMap A C where
  toFun n x := g.toFun n (f.toFun n x)
  map_add n x y := by rw [f.map_add, g.map_add]
  comm_d n x := by rw [g.comm_d, f.comm_d]

/-- Identity cochain map. -/
def CochainMap.id (A : CochainComplex.{u}) : CochainMap A A where
  toFun _ x := x
  map_add _ _ _ := rfl
  comm_d _ _ := rfl

/-- Degreewise surjectivity (the fibrations in the projective model structure). -/
def IsDegreewiseSurj {A B : CochainComplex.{u}} (f : CochainMap A B) : Prop :=
  ∀ (n : Nat) (y : B.X n), ∃ x : A.X n, f.toFun n x = y

/-- Two cochain maps `f, g : A → B` are chain homotopic (`dH + Hd = f - g`). -/
def ChainHomotopic {A B : CochainComplex.{u}} (f g : CochainMap A B) : Prop :=
  ∃ H : ∀ n : Nat, A.X (n + 1) → B.X n,
    (∀ x : A.X 0, H 0 (A.d 0 x) = B.add 0 (f.toFun 0 x) (B.neg 0 (g.toFun 0 x))) ∧
    (∀ (n : Nat) (x : A.X (n + 1)),
      B.add (n + 1) (B.d n (H n x)) (H (n + 1) (A.d (n + 1) x)) =
        B.add (n + 1) (f.toFun (n + 1) x) (B.neg (n + 1) (g.toFun (n + 1) x)))

/-- A cochain map `f : A → B` is a chain homotopy equivalence. -/
def IsChainHomotopyEquiv {A B : CochainComplex.{u}} (f : CochainMap A B) : Prop :=
  ∃ g : CochainMap B A,
    ChainHomotopic (CochainMap.comp g f) (CochainMap.id A) ∧
    ChainHomotopic (CochainMap.comp f g) (CochainMap.id B)

/-- Cocycle predicate `d x = 0` in degree `n`. -/
def IsCocycle (A : CochainComplex.{u}) (n : Nat) (x : A.X n) : Prop :=
  A.d n x = A.zero (n + 1)

/-- Coboundary predicate in degree `n` (`x = 0` in degree `0`, `∃ y, d y = x` in degree `n + 1`). -/
def IsCoboundary (A : CochainComplex.{u}) : (n : Nat) → A.X n → Prop
  | 0, x => x = A.zero 0
  | n + 1, x => ∃ y : A.X n, A.d n y = x

/-- Quasi-isomorphism: induces an injective and surjective map on cohomology `H^n` for all `n`. -/
def IsQuasiIso {A B : CochainComplex.{u}} (f : CochainMap A B) : Prop :=
  ∀ n : Nat,
    (∀ x : A.X n, IsCocycle A n x → IsCoboundary B n (f.toFun n x) → IsCoboundary A n x) ∧
    (∀ y : B.X n, IsCocycle B n y →
      ∃ x : A.X n, IsCocycle A n x ∧ IsCoboundary B n (B.add n (f.toFun n x) (B.neg n y)))

/-- Degreewise equality of cochain maps. -/
def MapEq {A B : CochainComplex.{u}} (f g : CochainMap A B) : Prop :=
  ∀ (n : Nat) (x : A.X n), f.toFun n x = g.toFun n x

/-- Ordinary (strict) pullback of a cospan `A → C ← B` of cochain complexes. -/
def strictPullback {A B C : CochainComplex.{u}}
    (f : CochainMap A C) (g : CochainMap B C) : CochainComplex.{u} where
  X n := { p : A.X n × B.X n // f.toFun n p.1 = g.toFun n p.2 }
  zero n := ⟨(A.zero n, B.zero n), by
    have hzA : f.toFun n (A.zero n) = C.zero n := by
      have h := f.map_add n (A.zero n) (A.zero n)
      rw [A.zero_add] at h
      have h1 := congrArg (C.add n (C.neg n (f.toFun n (A.zero n)))) h
      rw [C.neg_add_cancel, ← C.add_assoc, C.neg_add_cancel, C.zero_add] at h1
      exact h1.symm
    have hzB : g.toFun n (B.zero n) = C.zero n := by
      have h := g.map_add n (B.zero n) (B.zero n)
      rw [B.zero_add] at h
      have h1 := congrArg (C.add n (C.neg n (g.toFun n (B.zero n)))) h
      rw [C.neg_add_cancel, ← C.add_assoc, C.neg_add_cancel, C.zero_add] at h1
      exact h1.symm
    rw [hzA, hzB]⟩
  add n p q := ⟨(A.add n p.1.1 q.1.1, B.add n p.1.2 q.1.2), by
    rw [f.map_add, g.map_add, p.2, q.2]⟩
  neg n p := ⟨(A.neg n p.1.1, B.neg n p.1.2), by
    have hneg : ∀ {M N : CochainComplex.{u}} (φ : CochainMap M N) (m : M.X n),
        φ.toFun n (M.neg n m) = N.neg n (φ.toFun n m) := by
      intro M N φ m
      have hz : φ.toFun n (M.zero n) = N.zero n := by
        have h := φ.map_add n (M.zero n) (M.zero n)
        rw [M.zero_add] at h
        have h1 := congrArg (N.add n (N.neg n (φ.toFun n (M.zero n)))) h
        rw [N.neg_add_cancel, ← N.add_assoc, N.neg_add_cancel, N.zero_add] at h1
        exact h1.symm
      have h := φ.map_add n (M.neg n m) m
      rw [M.neg_add_cancel, hz] at h
      have h1 := congrArg (fun z => N.add n z (N.neg n (φ.toFun n m))) h
      rw [N.zero_add, N.add_assoc, N.add_comm n (φ.toFun n m), N.neg_add_cancel,
        N.add_comm n _ (N.zero n), N.zero_add] at h1
      exact h1.symm
    rw [hneg f p.1.1, hneg g p.1.2, p.2]⟩
  add_assoc n a b c := Subtype.ext (Prod.ext (A.add_assoc n _ _ _) (B.add_assoc n _ _ _))
  zero_add n a := Subtype.ext (Prod.ext (A.zero_add n _) (B.zero_add n _))
  add_comm n a b := Subtype.ext (Prod.ext (A.add_comm n _ _) (B.add_comm n _ _))
  neg_add_cancel n a := Subtype.ext (Prod.ext (A.neg_add_cancel n _) (B.neg_add_cancel n _))
  d n p := ⟨(A.d n p.1.1, B.d n p.1.2), by rw [← f.comm_d, ← g.comm_d, p.2]⟩
  d_add n p q := Subtype.ext (Prod.ext (A.d_add n _ _) (B.d_add n _ _))
  d_sq n p := Subtype.ext (Prod.ext (A.d_sq n _) (B.d_sq n _))

/-- First projection from the strict pullback `strictPullback f g → A`. -/
def strictPullbackFst {A B C : CochainComplex.{u}}
    (f : CochainMap A C) (g : CochainMap B C) : CochainMap (strictPullback f g) A where
  toFun _ p := p.1.1
  map_add _ _ _ := rfl
  comm_d _ _ := rfl

/-- Second projection from the strict pullback `strictPullback f g → B`. -/
def strictPullbackSnd {A B C : CochainComplex.{u}}
    (f : CochainMap A C) (g : CochainMap B C) : CochainMap (strictPullback f g) B where
  toFun _ p := p.1.2
  map_add _ _ _ := rfl
  comm_d _ _ := rfl

/-- Main theorem (`mo-239240`):
    1. **Explicit path object & mapping-path factorization**: Every cochain map `f : A → C`
       factors as `A → P_f ↠ C` where `A → P_f` is a chain homotopy equivalence (and hence a
       quasi-isomorphism) and `P_f ↠ C` is degreewise surjective (a fibration).
    2. **Inductive Reedy fibrant replacement & splitting into subcalculations (Questions 1 & 2)**:
       Given any two-layer commuting diagram `D₁, D₂ ⇉ (A → C ← B)` (`f ∘ uᵢ = g ∘ vᵢ`), there
       exist Reedy fibrant replacements `A → A' ↠ C`, `B → B' ↠ C`, and `Dᵢ → Dᵢ' ↠ P` over
       the intermediate honest pullback `P = strictPullback f' g'` such that:
       - `f' : A' ↠ C`, `g' : B' ↠ C`, and the matching corner maps `w₁' : D₁' ↠ P`,
         `w₂' : D₂' ↠ P` are all degreewise surjective (Reedy fibrant),
       - the replacement maps `A → A'`, `B → B'`, `D₁ → D₁'`, `D₂ → D₂'` are all chain homotopy
         equivalences (hence entrywise quasi-isomorphisms) commuting strictly with the diagram,
       - the honest pullback `strictPullback w₁' w₂'` computes the split two-stage limit.
    3. **Verification criterion (Question 3, dual of Dwyer-Spalinski Prop. 10.6)**: For any
       cospan `A → C ← B` with `f : A → C` degreewise surjective, there is an explicit homotopy
       pullback `H` (equipped with projections `H → A`, `H → B` commuting with `f, g` up to
       chain homotopy) and a canonical inclusion `strictPullback f g → H` which is a
       quasi-isomorphism (bijection on cohomology `H^n` in every degree `n`). -/
theorem main :
    (∀ (A C : CochainComplex.{u}) (f : CochainMap A C),
      ∃ (P : CochainComplex.{u}) (ι : CochainMap A P) (π : CochainMap P C),
        MapEq (CochainMap.comp π ι) f ∧
        IsChainHomotopyEquiv ι ∧
        IsQuasiIso ι ∧
        IsDegreewiseSurj π) ∧
    (∀ (A B C D₁ D₂ : CochainComplex.{u})
       (f : CochainMap A C) (g : CochainMap B C)
       (u₁ : CochainMap D₁ A) (v₁ : CochainMap D₁ B)
       (u₂ : CochainMap D₂ A) (v₂ : CochainMap D₂ B),
      MapEq (CochainMap.comp f u₁) (CochainMap.comp g v₁) →
      MapEq (CochainMap.comp f u₂) (CochainMap.comp g v₂) →
      ∃ (A' B' : CochainComplex.{u})
        (ιA : CochainMap A A') (f' : CochainMap A' C)
        (ιB : CochainMap B B') (g' : CochainMap B' C)
        (D₁' D₂' : CochainComplex.{u})
        (ιD₁ : CochainMap D₁ D₁') (w₁' : CochainMap D₁' (strictPullback f' g'))
        (ιD₂ : CochainMap D₂ D₂') (w₂' : CochainMap D₂' (strictPullback f' g')),
        MapEq (CochainMap.comp f' ιA) f ∧
        MapEq (CochainMap.comp g' ιB) g ∧
        IsChainHomotopyEquiv ιA ∧ IsChainHomotopyEquiv ιB ∧
        IsDegreewiseSurj f' ∧ IsDegreewiseSurj g' ∧
        IsChainHomotopyEquiv ιD₁ ∧ IsChainHomotopyEquiv ιD₂ ∧
        IsDegreewiseSurj w₁' ∧ IsDegreewiseSurj w₂' ∧
        MapEq (CochainMap.comp (strictPullbackFst f' g') (CochainMap.comp w₁' ιD₁))
          (CochainMap.comp ιA u₁) ∧
        MapEq (CochainMap.comp (strictPullbackSnd f' g') (CochainMap.comp w₁' ιD₁))
          (CochainMap.comp ιB v₁) ∧
        MapEq (CochainMap.comp (strictPullbackFst f' g') (CochainMap.comp w₂' ιD₂))
          (CochainMap.comp ιA u₂) ∧
        MapEq (CochainMap.comp (strictPullbackSnd f' g') (CochainMap.comp w₂' ιD₂))
          (CochainMap.comp ιB v₂)) ∧
    (∀ (A B C : CochainComplex.{u}) (f : CochainMap A C) (g : CochainMap B C),
      IsDegreewiseSurj f →
      ∃ (H : CochainComplex.{u}) (pA : CochainMap H A) (pB : CochainMap H B)
        (incl : CochainMap (strictPullback f g) H),
        ChainHomotopic (CochainMap.comp f pA) (CochainMap.comp g pB) ∧
        MapEq (CochainMap.comp pA incl) (strictPullbackFst f g) ∧
        MapEq (CochainMap.comp pB incl) (strictPullbackSnd f g) ∧
        IsQuasiIso incl) := by
  sorry

end OMA.S_mo_239240
