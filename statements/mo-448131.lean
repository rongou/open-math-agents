import Mathlib.Data.Set.Basic

namespace OMA.S_mo_448131

/-!
# Weak Filtered Colimits in the Effective Topos (mo-448131)

We formalize and resolve MathOverflow 448131 on filtered colimit-like constructions
`(X_∞, E_∞)` in the effective topos `Eff(P)` over a partial combinatory algebra `P`:

1. **Failure of external colimit and presentation-dependence (Example 1 & Remark):**
   For every countable nontrivial PCA `P` (in particular Kleene's first algebra `K_1`,
   giving Hyland's effective topos `Eff`), consider the directed system `X_m = Fin (2 * m)`
   of finite discrete assemblies with `E_m(u, u) = {scottNum P u}` and `E_m(u, v) = ∅`
   for `u ≠ v`. There exists a compatible family of levelwise automorphisms
   `h_m : (X_m, E_m) ≅ (X_m, E_m)` in `Eff(P)` that does not extend to any morphism
   `H : (X_∞, E_∞) → (X_∞, E_∞)` in `Eff(P)`. In particular, `(X_∞, E_∞)` is not the
   external colimit of `(X_m, E_m)` in `Eff(P)`.

2. **Exact universal property via internalization over the codiscrete poset `∇I`:**
   For every PCA `P` and every uniform directed system `D` of `Eff(P)`-objects indexed
   by a directed poset `I`, the set-theoretic colimit `(X_∞, E_∞)` is an object of `Eff(P)`
   and, equipped with the canonical projection `q : Σ_0 → (X_∞, E_∞)` from the internal
   total object `Σ_0 = ∑_{i ∈ ∇I} (X_i, E_i)`, is the exact coequalizer in `Eff(P)` of
   the two transition morphisms `d_0, d_1 : Σ_1 ⇉ Σ_0` (equivalently, the internal colimit
   of the diagram over `∇I`, characterized by uniformly realized cocones).

3. **Uniqueness under uniform isomorphisms:**
   Consequently, any isomorphism of internal diagrams over `∇I` (a uniformly realized
   compatible family of levelwise isomorphisms) induces a unique isomorphism
   `(X_∞, E_∞) ≅ (X'_∞, E'_∞)` in `Eff(P)` compatible with `q` and `q'`.
-/

/-- A partial combinatory algebra (PCA) with explicit total `k1`, `s1`, `s2` operations
representing the everywhere-defined partial applications `k • a`, `s • a`, `(s • a) • b`. -/
structure PCA where
  A : Type
  app : A → A → Option A
  k : A
  s : A
  k1 : A → A
  s1 : A → A
  s2 : A → A → A
  app_k : ∀ a, app k a = some (k1 a)
  app_k1 : ∀ a b, app (k1 a) b = some a
  app_s : ∀ a, app s a = some (s1 a)
  app_s1 : ∀ a b, app (s1 a) b = some (s2 a b)
  app_s2 : ∀ a b c x y z,
    app a c = some x → app b c = some y → app x y = some z → app (s2 a b) c = some z

/-- Identity combinator `I = S K K`. -/
def idComb (P : PCA) : P.A := P.s2 P.k P.k

/-- Combinator encoding the ordered pair `(a, b)` via `λ f. f a b`. -/
def pairComb (P : PCA) (a b : P.A) : P.A :=
  P.s2 (P.s2 (idComb P) (P.k1 a)) (P.k1 b)

/-- Scott zero numeral `λ z s. z`. -/
def scottZero (P : PCA) : P.A := P.k

/-- Scott successor `λ z s. s n`. -/
def scottSucc (P : PCA) (n : P.A) : P.A :=
  P.k1 (P.s2 (idComb P) (P.k1 n))

/-- Scott numerals in a PCA. -/
def scottNum (P : PCA) : Nat → P.A
  | 0 => scottZero P
  | n + 1 => scottSucc P (scottNum P n)

/-- Raw carrier and equality-existence predicate of an object in `Eff(P)`. -/
structure EffObj (P : PCA) where
  carrier : Type
  E : carrier → carrier → Set P.A

/-- An `EffObj P` is a valid object of the effective topos `Eff(P)` iff `E` is
realizable-symmetric and realizable-transitive. -/
def IsEffObj (P : PCA) (X : EffObj P) : Prop :=
  (∃ s : P.A, ∀ x y a, a ∈ X.E x y → ∃ b, P.app s a = some b ∧ b ∈ X.E y x) ∧
  (∃ t : P.A, ∀ x y z a b, a ∈ X.E x y → b ∈ X.E y z →
    ∃ ta c, P.app t a = some ta ∧ P.app ta b = some c ∧ c ∈ X.E x z)

/-- A relation `F : X → Y → Set P.A` is a functional relation (morphism) in `Eff(P)`. -/
def IsEffMorphism (P : PCA) (X Y : EffObj P) (F : X.carrier → Y.carrier → Set P.A) : Prop :=
  (∃ rL : P.A, ∀ x y a, a ∈ F x y → ∃ b, P.app rL a = some b ∧ b ∈ X.E x x) ∧
  (∃ rR : P.A, ∀ x y a, a ∈ F x y → ∃ b, P.app rR a = some b ∧ b ∈ Y.E y y) ∧
  (∃ rRel : P.A, ∀ x x' y y' u v a,
    u ∈ X.E x x' → v ∈ Y.E y y' → a ∈ F x y →
    ∃ r1 r2 c, P.app rRel u = some r1 ∧ P.app r1 v = some r2 ∧ P.app r2 a = some c ∧
      c ∈ F x' y') ∧
  (∃ rSV : P.A, ∀ x y y' a b, a ∈ F x y → b ∈ F x y' →
    ∃ r1 c, P.app rSV a = some r1 ∧ P.app r1 b = some c ∧ c ∈ Y.E y y') ∧
  (∃ rTot : P.A, ∀ x a, a ∈ X.E x x →
    ∃ y b, P.app rTot a = some b ∧ b ∈ F x y)

/-- Realizable equivalence of two relations (equality of morphisms in `Eff(P)`). -/
def EffRelEq (P : PCA) {α β : Type} (R S : α → β → Set P.A) : Prop :=
  (∃ r : P.A, ∀ x y a, a ∈ R x y → ∃ b, P.app r a = some b ∧ b ∈ S x y) ∧
  (∃ r : P.A, ∀ x y a, a ∈ S x y → ∃ b, P.app r a = some b ∧ b ∈ R x y)

/-- Composition of relations in `Eff(P)`. -/
def effCompRel (P : PCA) {α β γ : Type}
    (F : α → β → Set P.A) (G : β → γ → Set P.A) : α → γ → Set P.A :=
  fun x z => {p | ∃ y a b, a ∈ F x y ∧ b ∈ G y z ∧ p = pairComb P a b}

/-- Graph relation induced by a set-level map `f : X.carrier → Y.carrier`. -/
def graphRel (P : PCA) (X Y : EffObj P) (f : X.carrier → Y.carrier) :
    X.carrier → Y.carrier → Set P.A :=
  fun x y => {p | ∃ a b, a ∈ X.E x x ∧ b ∈ Y.E (f x) y ∧ p = pairComb P a b}

/-- A relation `F` is an isomorphism in `Eff(P)`. -/
def IsEffIso (P : PCA) (X Y : EffObj P) (F : X.carrier → Y.carrier → Set P.A) : Prop :=
  IsEffMorphism P X Y F ∧
  ∃ G : Y.carrier → X.carrier → Set P.A,
    IsEffMorphism P Y X G ∧
    EffRelEq P (effCompRel P F G) X.E ∧
    EffRelEq P (effCompRel P G F) Y.E

/-- A uniform directed system of objects in `Eff(P)` with equality-preserving injective
transition maps, as in the setup of mo-448131. -/
structure DirectedEffSystem (P : PCA) (I : Type) where
  le : I → I → Prop
  le_refl : ∀ i, le i i
  le_trans : ∀ {i j k}, le i j → le j k → le i k
  i0 : I
  directed : ∀ i j, ∃ k, le i k ∧ le j k
  X : I → Type
  E : ∀ i, X i → X i → Set P.A
  sym_uniform : ∃ s : P.A, ∀ i x y a, a ∈ E i x y → ∃ b, P.app s a = some b ∧ b ∈ E i y x
  trans_uniform : ∃ t : P.A, ∀ i x y z a b, a ∈ E i x y → b ∈ E i y z →
    ∃ ta c, P.app t a = some ta ∧ P.app ta b = some c ∧ c ∈ E i x z
  g : ∀ {i j}, le i j → X i → X j
  g_id : ∀ i x, g (le_refl i) x = x
  g_comp : ∀ {i j k} (hij : le i j) (hjk : le j k) x, g hjk (g hij x) = g (le_trans hij hjk) x
  g_inj : ∀ {i j} (hij : le i j) x y, g hij x = g hij y → x = y
  g_preserves_E : ∀ {i j} (hij : le i j) x y, E j (g hij x) (g hij y) = E i x y

/-- Carrier of the internal total object `Σ_0 = ∑_{i ∈ ∇I} (X_i, E_i)`. -/
abbrev Sigma0Carrier {P : PCA} {I : Type} (D : DirectedEffSystem P I) : Type :=
  Σ i : I, D.X i

/-- Carrier of the internal transition object `Σ_1 = ∑_{i ≤ j} (X_i, E_i)`. -/
abbrev Sigma1Carrier {P : PCA} {I : Type} (D : DirectedEffSystem P I) : Type :=
  Σ p : {q : I × I // D.le q.1 q.2}, D.X p.1.1

/-- Equivalence relation defining the set-theoretic filtered colimit `X_∞`. -/
def dirRel {P : PCA} {I : Type} (D : DirectedEffSystem P I)
    (p q : Sigma0Carrier D) : Prop :=
  ∃ k, ∃ (hik : D.le p.1 k) (hjk : D.le q.1 k), D.g hik p.2 = D.g hjk q.2

/-- Set-theoretic filtered colimit carrier `X_∞`. -/
def ColimCarrier {P : PCA} {I : Type} (D : DirectedEffSystem P I) : Type :=
  Quot (dirRel D)

/-- Canonical inclusion `g_{i,∞} : X_i → X_∞`. -/
def colimIncl {P : PCA} {I : Type} (D : DirectedEffSystem P I) (i : I) (x : D.X i) :
    ColimCarrier D :=
  Quot.mk (dirRel D) ⟨i, x⟩

/-- Extended equality-existence predicate `E_∞` on `X_∞`. -/
def colimE {P : PCA} {I : Type} (D : DirectedEffSystem P I)
    (z w : ColimCarrier D) : Set P.A :=
  {a | ∃ (i j k : I) (x : D.X i) (y : D.X j) (hik : D.le i k) (hjk : D.le j k),
    Quot.mk (dirRel D) ⟨i, x⟩ = z ∧
    Quot.mk (dirRel D) ⟨j, y⟩ = w ∧
    a ∈ D.E k (D.g hik x) (D.g hjk y)}

/-- The colimit object `(X_∞, E_∞)`. -/
def colimObj {P : PCA} {I : Type} (D : DirectedEffSystem P I) : EffObj P where
  carrier := ColimCarrier D
  E := colimE D

/-- The internal total object `Σ_0 = ∑_{i ∈ ∇I} (X_i, E_i)` in `Eff(P)`. -/
def sigma0Obj {P : PCA} {I : Type} (D : DirectedEffSystem P I) : EffObj P where
  carrier := Sigma0Carrier D
  E := fun p q => {a | ∃ h : p.1 = q.1, a ∈ D.E q.1 (h ▸ p.2) q.2}

/-- The internal transition object `Σ_1 = ∑_{i ≤ j} (X_i, E_i)` in `Eff(P)`. -/
def sigma1Obj {P : PCA} {I : Type} (D : DirectedEffSystem P I) : EffObj P where
  carrier := Sigma1Carrier D
  E := fun p q => {a | ∃ h : p.1 = q.1, a ∈ D.E q.1.1.1 (h ▸ p.2) q.2}

/-- First transition morphism `d_0 : Σ_1 → Σ_0`, sending `((i ≤ j), x)` to `(i, x)`. -/
def d0Rel {P : PCA} {I : Type} (D : DirectedEffSystem P I) :
    Sigma1Carrier D → Sigma0Carrier D → Set P.A :=
  graphRel P (sigma1Obj D) (sigma0Obj D) (fun p => ⟨p.1.1.1, p.2⟩)

/-- Second transition morphism `d_1 : Σ_1 → Σ_0`, sending `((i ≤ j), x)` to `(j, g_{i,j}(x))`. -/
def d1Rel {P : PCA} {I : Type} (D : DirectedEffSystem P I) :
    Sigma1Carrier D → Sigma0Carrier D → Set P.A :=
  graphRel P (sigma1Obj D) (sigma0Obj D) (fun p => ⟨p.1.1.2, D.g p.1.2 p.2⟩)

/-- Canonical projection `q : Σ_0 → (X_∞, E_∞)`. -/
def colimProjRel {P : PCA} {I : Type} (D : DirectedEffSystem P I) :
    Sigma0Carrier D → ColimCarrier D → Set P.A :=
  graphRel P (sigma0Obj D) (colimObj D) (fun p => Quot.mk (dirRel D) p)

/-- Example 1 object: the finite discrete assembly `X_m = Fin (2 * m)` with
`E_m(u, u) = {scottNum P u}` and `E_m(u, v) = ∅` for `u ≠ v`. -/
def finAsmObj (P : PCA) (m : Nat) : EffObj P where
  carrier := Fin (2 * m)
  E := fun u v => {a | u = v ∧ a = scottNum P u.val}

/-- Canonical inclusion `Fin (2 * m) → Fin (2 * n)` for `m ≤ n`. -/
def finIncl {m n : Nat} (hmn : m ≤ n) (u : Fin (2 * m)) : Fin (2 * n) :=
  ⟨u.val, Nat.lt_of_lt_of_le u.isLt (Nat.mul_le_mul_left 2 hmn)⟩

/-- The directed system of finite discrete assemblies from Example 1 & Remark of mo-448131. -/
def finAsmSystem (P : PCA) : DirectedEffSystem P Nat where
  le := Nat.le
  le_refl := Nat.le_refl
  le_trans := Nat.le_trans
  i0 := 0
  directed := fun i j => ⟨Nat.max i j, Nat.le_max_left i j, Nat.le_max_right i j⟩
  X := fun m => Fin (2 * m)
  E := fun m => (finAsmObj P m).E
  sym_uniform := ⟨idComb P, fun _ _ _ _ ⟨huv, ha⟩ =>
    ⟨_, P.app_s2 P.k P.k _ (P.k1 _) (P.k1 _) _ (P.app_k _) (P.app_k _) (P.app_k1 _ _),
      huv.symm, huv ▸ ha⟩⟩
  trans_uniform := ⟨P.k, fun _ _ _ _ _ _ ⟨huv, ha⟩ ⟨hvw, _⟩ =>
    ⟨P.k1 _, _, P.app_k _, P.app_k1 _ _, huv.trans hvw, ha⟩⟩
  g := fun hmn => finIncl hmn
  g_id := fun _ _ => rfl
  g_comp := fun _ _ _ => rfl
  g_inj := fun _ _ _ h => Fin.ext (by simpa [finIncl] using congrArg Fin.val h)
  g_preserves_E := fun _ _ _ => by
    ext a
    simp [finAsmObj, finIncl, Fin.ext_iff]

theorem main :
    (∀ (P : PCA), (∃ x y : P.A, x ≠ y) → (∃ enum : Nat → P.A, ∀ a, ∃ n, enum n = a) →
      ∃ (h : ∀ m : Nat, Fin (2 * m) → Fin (2 * m) → Set P.A),
        (∀ m, IsEffIso P (finAsmObj P m) (finAsmObj P m) (h m)) ∧
        (∀ (m n : Nat) (hmn : m ≤ n),
          EffRelEq P
            (effCompRel P (h m) (graphRel P (finAsmObj P m) (finAsmObj P n) (finIncl hmn)))
            (effCompRel P (graphRel P (finAsmObj P m) (finAsmObj P n) (finIncl hmn)) (h n))) ∧
        (¬ ∃ H : ColimCarrier (finAsmSystem P) → ColimCarrier (finAsmSystem P) → Set P.A,
          IsEffMorphism P (colimObj (finAsmSystem P)) (colimObj (finAsmSystem P)) H ∧
          ∀ m, EffRelEq P
            (effCompRel P (graphRel P (finAsmObj P m) (colimObj (finAsmSystem P)) (colimIncl (finAsmSystem P) m)) H)
            (effCompRel P (h m) (graphRel P (finAsmObj P m) (colimObj (finAsmSystem P)) (colimIncl (finAsmSystem P) m))))) ∧
    (∀ (P : PCA) (I : Type) (D : DirectedEffSystem P I),
      IsEffObj P (colimObj D) ∧
      IsEffMorphism P (sigma0Obj D) (colimObj D) (colimProjRel D) ∧
      EffRelEq P (effCompRel P (d0Rel D) (colimProjRel D)) (effCompRel P (d1Rel D) (colimProjRel D)) ∧
      (∀ (Y : EffObj P), IsEffObj P Y →
        ∀ (F : Sigma0Carrier D → Y.carrier → Set P.A),
          IsEffMorphism P (sigma0Obj D) Y F →
          EffRelEq P (effCompRel P (d0Rel D) F) (effCompRel P (d1Rel D) F) →
          (∃ Fbar : ColimCarrier D → Y.carrier → Set P.A,
            IsEffMorphism P (colimObj D) Y Fbar ∧
            EffRelEq P (effCompRel P (colimProjRel D) Fbar) F ∧
            ∀ G : ColimCarrier D → Y.carrier → Set P.A,
              IsEffMorphism P (colimObj D) Y G →
              EffRelEq P (effCompRel P (colimProjRel D) G) F →
              EffRelEq P G Fbar))) ∧
    (∀ (P : PCA) (I : Type) (D D' : DirectedEffSystem P I)
      (Phi : Sigma0Carrier D → Sigma0Carrier D' → Set P.A)
      (Phi1 : Sigma1Carrier D → Sigma1Carrier D' → Set P.A),
      IsEffIso P (sigma0Obj D) (sigma0Obj D') Phi →
      IsEffIso P (sigma1Obj D) (sigma1Obj D') Phi1 →
      EffRelEq P (effCompRel P (d0Rel D) Phi) (effCompRel P Phi1 (d0Rel D')) →
      EffRelEq P (effCompRel P (d1Rel D) Phi) (effCompRel P Phi1 (d1Rel D')) →
      ∃ PhiInf : ColimCarrier D → ColimCarrier D' → Set P.A,
        IsEffIso P (colimObj D) (colimObj D') PhiInf ∧
        EffRelEq P (effCompRel P (colimProjRel D) PhiInf) (effCompRel P Phi (colimProjRel D')) ∧
        ∀ Psi : ColimCarrier D → ColimCarrier D' → Set P.A,
          IsEffMorphism P (colimObj D) (colimObj D') Psi →
          EffRelEq P (effCompRel P (colimProjRel D) Psi) (effCompRel P Phi (colimProjRel D')) →
          EffRelEq P Psi PhiInf) := by
  sorry

end OMA.S_mo_448131
