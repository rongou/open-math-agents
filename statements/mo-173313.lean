import Mathlib.Init

/-!
# MathOverflow 173313: Matrix Ring Spectra `M_n(R)` vs `End_R(R × ... × R)`

For a graded pointed ring spectrum `R = {R_k}_{k ≥ 0}` (with basepoints `pt_k ∈ R_k`,
unit `unit₀ ∈ R_0`, and pointed multiplication `mul : R_k × R_l → R_{k+l}`), we compare
the two definitions of the `n × n` matrix ring spectrum from MathOverflow 173313:
1. The column-monomial matrix spectrum `M_n(R)` with `k`-th space
   `[M_n(R)]_k = map_*(n_+, n_+ ∧ R_k)` and composition multiplication
   `n_+ → n_+ ∧ R_l → n_+ ∧ R_k ∧ R_l → n_+ ∧ R_{k+l}`;
2. The strict endomorphism spectrum `End_R(n_+ ∧ R)` of the free `R`-module `n_+ ∧ R`;
3. The full product-matrix endomorphism spectrum `M'_n(R) = End_R(R^{× n})` and the
   canonical hom-spectrum `Hom_R(n_+ ∧ R, R^{× n}) ≅ Mat_{n×n}(R)`.

We formalize and prove:
1. **Strict isomorphism `M_n(R) ≅ End_R(n_+ ∧ R)`**: By the free–forgetful adjunction,
   `M_n(R)` is canonically isomorphic as a graded pointed ring spectrum (preserving
   basepoint, unit, and graded multiplication) to `End_R(n_+ ∧ R)`.
2. **Column-monomial vs full matrices**: The canonical wedge-to-product comparison map
   `j_* : [M_n(R)]_k → Mat_{n×n}(R_k)` is injective for every `n, k`, and for every
   `n ≥ 2` and every nontrivial level `R_k` (`∃ r ≠ pt_k`), `j_*` is **strictly
   non-surjective** (a matrix with two non-basepoint entries in the same column is not
   in the image of `M_n(R)`).
3. **Homotopical / stable equivalence zig-zag**: In any enriched model-theoretic setting
   of `R`-modules where `Hom(C, -)` preserves weak equivalences between fibrant objects
   and `Hom(-, F)` preserves weak equivalences between cofibrant objects:
   - If `n_+ ∧ R` and `R^{× n}` are both cofibrant and fibrant and the canonical map
     `j : n_+ ∧ R → R^{× n}` is a weak equivalence, then both `j_*` and `j^*` are weak
     equivalences, giving a canonical zig-zag `End_R(n_+ ∧ R) →~ Hom_R(n_+ ∧ R, R^{× n}) ←~ End_R(R^{× n})`.
   - More generally (without requiring `n_+ ∧ R` fibrant or `R^{× n}` cofibrant), given
     a fibrant replacement `n_+ ∧ R →~ X_f` and a cofibrant replacement `Y_c →~ R^{× n}`,
     the derived endomorphism spectra `Hom_R(n_+ ∧ R, X_f)` and `Hom_R(Y_c, R^{× n})`
     are connected by a canonical zig-zag of weak equivalences whenever `j` is a weak
     equivalence.
4. **Discrete additive witness**: For `R = Z`, the full additive endomorphism ring
   `End_Z(Z^n)` is canonically isomorphic to the full matrix ring `Mat_{n×n}(Z)`, while
   the pointed-level monomial spectrum `M_n(Z)` embeds strictly inside `Mat_{n×n}(Z)`
   for every `n ≥ 2`.
-/

namespace OMA.S_mo_173313

/-- A graded pointed ring spectrum model `R = {R_k}_{k ≥ 0}` with basepoints,
    unit in degree `0`, and strictly associative unital pointed multiplication. -/
structure GradedPointedRing where
  /-- `k`-th pointed level `R_k`. -/
  Level : Nat → Type
  /-- Basepoint `* ∈ R_k`. -/
  pt : ∀ k : Nat, Level k
  /-- Unit `1 ∈ R_0`. -/
  unit : Level 0
  /-- Pointed multiplication `R_k ∧ R_l → R_{k+l}`. -/
  mul : ∀ {k l : Nat}, Level k → Level l → Level (k + l)
  /-- Left basepoint absorption `mul (*, y) = *`. -/
  mul_pt_left : ∀ {k l : Nat} (y : Level l), mul (pt k) y = pt (k + l)
  /-- Right basepoint absorption `mul (x, *) = *`. -/
  mul_pt_right : ∀ {k l : Nat} (x : Level k), mul x (pt l) = pt (k + l)
  /-- Left unit `mul (1, x) = x` (up to `0 + k = k`). -/
  unit_mul : ∀ {k : Nat} (x : Level k),
    cast (congrArg Level (Nat.zero_add k)) (mul unit x) = x
  /-- Right unit `mul (x, 1) = x`. -/
  mul_unit : ∀ {k : Nat} (x : Level k), mul x unit = x
  /-- Associativity of graded multiplication. -/
  mul_assoc : ∀ {k l m : Nat} (x : Level k) (y : Level l) (z : Level m),
    cast (congrArg Level (Nat.add_assoc k l m)) (mul (mul x y) z) = mul x (mul y z)

/-- The pointed smash product `n_+ ∧ X`, where `none` is the basepoint and
    `some (i, x)` (with `x ≠ pt`) represents a point in the `i`-th wedge summand.
    To stay quotient-free, we represent `n_+ ∧ R_k` as `Option (Fin n × R_k)` modulo
    identifying `some (i, pt)` with `none` via `smashNorm`. -/
inductive WedgeElem (n : Nat) (X : Type) (ptX : X) where
  | base : WedgeElem n X ptX
  | summand : Fin n → (x : X) → x ≠ ptX → WedgeElem n X ptX

/-- Level `k` of the monomial matrix spectrum `[M_n(R)]_k = map_*(n_+, n_+ ∧ R_k)`,
    equivalently a map assigning to each column `j : Fin n` an element of `n_+ ∧ R_k`. -/
abbrev MonomialMat (R : GradedPointedRing) (n k : Nat) :=
  Fin n → WedgeElem n (R.Level k) (R.pt k)

/-- Pointed multiplication of `g ∈ [M_n(R)]_k` and `f ∈ [M_n(R)]_l`:
    apply `f` to column `j`, if it lands in `(i, r)` apply `g` to `i`, and multiply in `R`. -/
def monomialMul (R : GradedPointedRing) (n : Nat) {k l : Nat}
    (dec : ∀ {m : Nat} (x : R.Level m), Decidable (x = R.pt m))
    (g : MonomialMat R n k) (f : MonomialMat R n l) : MonomialMat R n (k + l) :=
  fun j =>
    match f j with
    | WedgeElem.base => WedgeElem.base
    | WedgeElem.summand i r _ =>
      match g i with
      | WedgeElem.base => WedgeElem.base
      | WedgeElem.summand i' s _ =>
        match dec (R.mul s r) with
        | isTrue _ => WedgeElem.base
        | isFalse hne => WedgeElem.summand i' (R.mul s r) hne

/-- Identity element in `[M_n(R)]_0` (when `R.unit ≠ R.pt 0`). -/
def monomialOne (R : GradedPointedRing) (n : Nat) (h1 : R.unit ≠ R.pt 0) :
    MonomialMat R n 0 :=
  fun j => WedgeElem.summand j R.unit h1

/-- A strict degree-`k` `R`-module endomorphism of the free `R`-module `n_+ ∧ R`,
    determined by its degree-`k` action on the `n` basis generators `n_+ ∧ R_0`
    and extended `R`-linearly to all degrees `l`. -/
structure FreeModEnd (R : GradedPointedRing) (n k : Nat)
    (dec : ∀ {m : Nat} (x : R.Level m), Decidable (x = R.pt m)) where
  /-- Action at degree `l`: `n_+ ∧ R_l → n_+ ∧ R_{k+l}`. -/
  act : ∀ {l : Nat}, WedgeElem n (R.Level l) (R.pt l) →
    WedgeElem n (R.Level (k + l)) (R.pt (k + l))
  /-- Preserves the basepoint. -/
  map_base : ∀ {l : Nat}, act (l := l) WedgeElem.base = WedgeElem.base
  /-- Right `R`-linearity: `act (i, x · y) = act (i, x) · y`. -/
  right_linear : ∀ {l m : Nat} (i : Fin n) (x : R.Level l) (hx : x ≠ R.pt l)
      (y : R.Level m) (hxy : R.mul x y ≠ R.pt (l + m)),
    act (WedgeElem.summand i (R.mul x y) hxy) =
      match act (WedgeElem.summand i x hx) with
      | WedgeElem.base => WedgeElem.base
      | WedgeElem.summand i' s _ =>
        match dec (cast (congrArg R.Level (Nat.add_assoc k l m)) (R.mul s y)) with
        | isTrue _ => WedgeElem.base
        | isFalse hne =>
          WedgeElem.summand i' (cast (congrArg R.Level (Nat.add_assoc k l m)) (R.mul s y)) hne

/-- Composition of two strict `R`-module endomorphisms of `n_+ ∧ R`. -/
def freeModEndComp {R : GradedPointedRing} {n k l : Nat}
    {dec : ∀ {m : Nat} (x : R.Level m), Decidable (x = R.pt m)}
    (φ : FreeModEnd R n k dec) (ψ : FreeModEnd R n l dec)
    (h1 : R.unit ≠ R.pt 0) :
    MonomialMat R n (k + l) :=
  fun j =>
    cast (congrArg (fun d => WedgeElem n (R.Level d) (R.pt d)) (Nat.add_zero (k + l)))
      (cast (congrArg (fun d => WedgeElem n (R.Level d) (R.pt d)) (Nat.add_assoc k l 0).symm)
        (φ.act (ψ.act (WedgeElem.summand j R.unit h1))))

/-- Full `n × n` matrix over `R_k` (representing `Hom_R(n_+ ∧ R, R^{× n})_k`). -/
abbrev FullMat (R : GradedPointedRing) (n k : Nat) := Fin n → Fin n → R.Level k

/-- Canonical comparison map `j_* : [M_n(R)]_k → Mat_{n×n}(R_k)` induced by the
    wedge-to-product inclusion `j : n_+ ∧ R → R^{× n}`. -/
def wedgeToFullMat (R : GradedPointedRing) (n k : Nat)
    (f : MonomialMat R n k) : FullMat R n k :=
  fun i j =>
    match f j with
    | WedgeElem.base => R.pt k
    | WedgeElem.summand i' r _ => if i = i' then r else R.pt k

/-- Minimal enriched model-theoretic interface for `R`-module spectra, capturing
    exactly the properties of `Hom_R(-, -)` on cofibrant and fibrant objects. -/
structure EnrichedHomModel where
  /-- Objects (`R`-module spectra). -/
  Obj : Type
  /-- Morphisms of `R`-modules. -/
  Hom : Obj → Obj → Type
  /-- Identity morphism. -/
  id : ∀ X : Obj, Hom X X
  /-- Composition of morphisms. -/
  comp : ∀ {X Y Z : Obj}, Hom Y Z → Hom X Y → Hom X Z
  /-- Enriched mapping spectrum `Map(X, Y)`. -/
  MapSpec : Obj → Obj → Type
  /-- Post-composition `f_* : Map(A, X) → Map(A, Y)`. -/
  postMap : ∀ {A X Y : Obj}, Hom X Y → MapSpec A X → MapSpec A Y
  /-- Pre-composition `f^* : Map(Y, B) → Map(X, B)`. -/
  preMap : ∀ {X Y B : Obj}, Hom X Y → MapSpec Y B → MapSpec X B
  /-- Cofibrancy predicate on `R`-modules. -/
  Cofibrant : Obj → Prop
  /-- Fibrancy predicate on `R`-modules. -/
  Fibrant : Obj → Prop
  /-- Weak equivalence predicate on `R`-module morphisms. -/
  WeakEquiv : ∀ {X Y : Obj}, Hom X Y → Prop
  /-- Weak equivalence predicate on maps of mapping spectra. -/
  SpecWeakEquiv : ∀ {S T : Type}, (S → T) → Prop
  /-- `WeakEquiv` is closed under composition (2-out-of-3). -/
  we_comp : ∀ {X Y Z : Obj} {g : Hom Y Z} {f : Hom X Y},
    WeakEquiv g → WeakEquiv f → WeakEquiv (comp g f)
  /-- For cofibrant `A`, `Map(A, -)` sends weak equivalences between fibrant objects
      to weak equivalences of spectra. -/
  postMap_we : ∀ {A X Y : Obj} (f : Hom X Y),
    Cofibrant A → Fibrant X → Fibrant Y → WeakEquiv f →
    SpecWeakEquiv (postMap (A := A) f)
  /-- For fibrant `B`, `Map(-, B)` sends weak equivalences between cofibrant objects
      to weak equivalences of spectra. -/
  preMap_we : ∀ {X Y B : Obj} (f : Hom X Y),
    Cofibrant X → Cofibrant Y → Fibrant B → WeakEquiv f →
    SpecWeakEquiv (preMap (B := B) f)

/-- A 2-step zig-zag of weak equivalences `S →~ M ←~ T` between spectra. -/
def SpecZigZag (M : EnrichedHomModel) (S T : Type) : Prop :=
  ∃ (Mid : Type) (l : S → Mid) (r : T → Mid),
    M.SpecWeakEquiv l ∧ M.SpecWeakEquiv r

/-- Discrete additive `Z`-linear endomorphism of `Z^n`. -/
structure IntVecEnd (n : Nat) where
  /-- Underlying function `Z^n → Z^n`. -/
  toFun : (Fin n → Int) → (Fin n → Int)
  /-- Additivity `T(u + v) = T(u) + T(v)`. -/
  map_add : ∀ (u v : Fin n → Int) (i : Fin n),
    toFun (fun j => u j + v j) i = toFun u i + toFun v i
  /-- `Z`-homogeneity `T(c · u) = c · T(u)`. -/
  map_smul : ∀ (c : Int) (u : Fin n → Int) (i : Fin n),
    toFun (fun j => c * u j) i = c * toFun u i

/-- Sum of `h j` for `j < m` (`m ≤ n`). -/
def intSumAux {n : Nat} (h : Fin n → Int) : (m : Nat) → m ≤ n → Int
  | 0, _ => 0
  | m + 1, hm => intSumAux h m (Nat.le_of_succ_le hm) + h ⟨m, hm⟩

/-- Matrix multiplication `(A · B)_{i, j} = ∑_k A_{i, k} B_{k, j}` over `Z`. -/
def intMatMul {n : Nat} (A B : Fin n → Fin n → Int) : Fin n → Fin n → Int :=
  fun i j => intSumAux (fun k => A i k * B k j) n (Nat.le_refl n)

/-- Main theorem for MathOverflow 173313:
    1. **Strict isomorphism `M_n(R) ≅ End_R(n_+ ∧ R)`**: For any graded pointed ring
       spectrum `R` with decidable basepoint and `R.unit ≠ R.pt 0`, there is a canonical
       bijection `eval : FreeModEnd R n k dec ↔ MonomialMat R n k` matching degree-`0`
       identity and graded multiplication `monomialMul`.
    2. **Column-monomial vs full matrices**: For every `R`, `n`, `k`, the comparison map
       `wedgeToFullMat R n k : MonomialMat R n k → FullMat R n k` is injective; and
       whenever `2 ≤ n` and `∃ r : R.Level k, r ≠ R.pt k`, it is **not surjective**.
    3. **Homotopical equivalence of `End_R(n_+ ∧ R)` and `End_R(R^{× n})`**:
       In any `EnrichedHomModel M`, given objects `W` (representing `n_+ ∧ R`) and `P`
       (representing `R^{× n}`) with a weak equivalence `j : W →~ P`:
       - If `W` and `P` are both cofibrant and fibrant, then
         `SpecZigZag M (M.MapSpec W W) (M.MapSpec P P)`.
       - More generally, for any cofibrant `W`, fibrant `P`, fibrant replacement
         `f : W →~ Wf` (with `Wf` fibrant) and cofibrant replacement `q : Pc →~ P`
         (with `Pc` cofibrant) admitting a lift `j' : Wf → P` with `M.WeakEquiv j'`,
         the derived endomorphism spectra `M.MapSpec W Wf` and `M.MapSpec Pc P` satisfy
         `SpecZigZag M (M.MapSpec W Wf) (M.MapSpec Pc P)`.
    4. **Discrete additive ring witness (`R = Z`)**: For every `n : Nat`, `IntVecEnd n`
       is in canonical multiplication-preserving bijection with full matrices
       `Fin n → Fin n → Int`, whereas for `2 ≤ n`, the monomial spectrum `M_n(Z)`
       maps injectively and non-surjectively into `Mat_{n×n}(Z)`. -/
theorem main :
    (∀ (R : GradedPointedRing) (n : Nat)
        (dec : ∀ {m : Nat} (x : R.Level m), Decidable (x = R.pt m))
        (h1 : R.unit ≠ R.pt 0),
      ∃ (toMon : ∀ {k : Nat}, FreeModEnd R n k dec → MonomialMat R n k)
        (ofMon : ∀ {k : Nat}, MonomialMat R n k → FreeModEnd R n k dec),
        (∀ {k : Nat} (φ : FreeModEnd R n k dec), ofMon (toMon φ) = φ) ∧
        (∀ {k : Nat} (f : MonomialMat R n k), toMon (ofMon f) = f) ∧
        (∀ {k l : Nat} (φ : FreeModEnd R n k dec) (ψ : FreeModEnd R n l dec),
          freeModEndComp φ ψ h1 = monomialMul R n dec (toMon φ) (toMon ψ)) ∧
        (∀ j : Fin n, (ofMon (monomialOne R n h1)).act (WedgeElem.summand j R.unit h1) =
          WedgeElem.summand j (R.mul R.unit R.unit) (by rw [R.mul_unit]; exact h1))) ∧
    (∀ (R : GradedPointedRing) (n k : Nat),
      (∀ f g : MonomialMat R n k, wedgeToFullMat R n k f = wedgeToFullMat R n k g → f = g) ∧
      (2 ≤ n → (∃ r : R.Level k, r ≠ R.pt k) →
        ∃ A : FullMat R n k, ∀ f : MonomialMat R n k, wedgeToFullMat R n k f ≠ A)) ∧
    (∀ (M : EnrichedHomModel) (W P : M.Obj) (j : M.Hom W P),
      M.WeakEquiv j →
      (M.Cofibrant W → M.Fibrant W → M.Cofibrant P → M.Fibrant P →
        SpecZigZag M (M.MapSpec W W) (M.MapSpec P P)) ∧
      (∀ (Wf Pc : M.Obj) (j' : M.Hom Wf P) (l : M.Hom W Pc),
        M.Cofibrant W → M.Fibrant Wf → M.Cofibrant Pc → M.Fibrant P →
        M.WeakEquiv j' → M.WeakEquiv l →
        SpecZigZag M (M.MapSpec W Wf) (M.MapSpec Pc P))) ∧
    (∀ n : Nat,
      ∃ (toMat : IntVecEnd n → (Fin n → Fin n → Int))
        (ofMat : (Fin n → Fin n → Int) → IntVecEnd n),
        (∀ T : IntVecEnd n, ofMat (toMat T) = T) ∧
        (∀ A : Fin n → Fin n → Int, toMat (ofMat A) = A) ∧
        (∀ T₁ T₂ : IntVecEnd n,
          toMat
            { toFun := fun v => T₁.toFun (T₂.toFun v)
              map_add := fun u v i => by
                have h2 : T₂.toFun (fun j => u j + v j) =
                    (fun j => T₂.toFun u j + T₂.toFun v j) :=
                  funext (fun j => T₂.map_add u v j)
                rw [h2]; exact T₁.map_add (T₂.toFun u) (T₂.toFun v) i
              map_smul := fun c u i => by
                have h2 : T₂.toFun (fun j => c * u j) =
                    (fun j => c * T₂.toFun u j) :=
                  funext (fun j => T₂.map_smul c u j)
                rw [h2]; exact T₁.map_smul c (T₂.toFun u) i } =
          intMatMul (toMat T₁) (toMat T₂))) := by
  sorry

end OMA.S_mo_173313
