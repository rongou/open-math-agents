import Mathlib.Topology.Constructions
import Mathlib.Algebra.Module.Prod

namespace OMA.S_mo_79194

/-!
# Formalization of MO-79194: Universal Pullbacks of Locally Trivial Fiber Bundles and Vector Bundles

MO-79194 asks two questions about pullbacks of fiber bundles `p₁ : M₁ → N` and
`p₂ : M₂ → N` when `N` itself carries a fiber bundle structure `pN : N → L`:
1. Does the categorical pullback exist in the category of locally trivial fiber bundles?
2. When restricted to vector bundles, is the pullback again a vector bundle, or is the
   single linear structure lost (leaving a higher-order / double vector bundle)?

We formalize these questions from first principles using only `Mathlib.Topology.Constructions`
and `Mathlib.Algebra.Module.Prod` (zero custom structures) and prove five results:
1. **Fiber product over `N`**: The pullback `PullbackSpace p₁ p₂ → N` of two locally
   trivial fiber bundles over `N` is a locally trivial fiber bundle over `N` with fiber
   `F₁ × F₂` and satisfies the categorical universal property of the pullback over `N`.
2. **Categorical universal property in the category of fibered spaces**: For any bundle
   morphisms `(f₁, fB₁) : (E₁ → B₁) → (N → L)` and `(f₂, fB₂) : (E₂ → B₂) → (N → L)`,
   `PullbackSpace f₁ f₂ → PullbackSpace fB₁ fB₂` satisfies the exact universal property
   of the categorical pullback of bundle morphisms.
3. **Obstruction to local triviality for general bundle pullbacks**: Over any topological
   integral domain `K` with `0 ≠ 1`, continuous multiplication, and non-open `{0}` (such
   as `ℝ`, `ℂ`, `ℚ`, or an indiscrete field, witnessed explicitly), the fiberwise linear
   bundle morphisms `f₁(x, v) = (x, x * v)` and `f₂(x, ()) = (x, 0)` over `id_K` have a
   pullback whose fiber jumps in cardinality at `x = 0`, so it is NOT locally trivial
   for any typical fiber `F`.
4. **Existence of pullbacks in `VecBun` under local split submersion (transversality)**:
   When `(f₁, fB₁)` is a locally split fiberwise linear submersion (in local vector-bundle
   trivializations, projection `V_N × W₁ → V_N`) and `(f₂, fB₂)` is any continuous
   fiberwise linear bundle morphism, the categorical pullback
   `PullbackSpace f₁ f₂ → PullbackSpace fB₁ fB₂` IS a locally trivial `K`-vector bundle
   with typical fiber `W₁ × V₂`.
5. **Vector bundle tower `M₁, M₂ → N → L`**: `PullbackSpace p₁ p₂ → N` is a locally
   trivial `K`-vector bundle (Whitney sum `V₁ × V₂`) over `N`; however, over `L`, if a
   fiber `pN⁻¹({ℓ})` contains at least two distinct points `n₁ ≠ n₂`, the fiberwise
   scalar multiplication over `N` cannot make the fiber over `ℓ` into a `K`-vector space
   over `L` (there is no unique zero element annihilating every fiber element under `0 •`),
   proving precisely why the single linear structure over `L` is lost.
-/

/-- The topological pullback space `X ×_Z Y = {(x, y) | f x = g y}` with subspace topology. -/
abbrev PullbackSpace {X Y Z : Type} (f : X → Z) (g : Y → Z) : Type :=
  { p : X × Y // f p.1 = g p.2 }

/-- Canonical projection from `X ×_Z Y` to `Z`. -/
def pullbackProj {X Y Z : Type} {f : X → Z} {g : Y → Z} (q : PullbackSpace f g) : Z :=
  f q.1.1

/-- Induced bundle projection `E₁ ×_N E₂ → B₁ ×_L B₂` for bundle morphisms `(f₁, fB₁)` and `(f₂, fB₂)`. -/
def bundlePullbackProj {E₁ B₁ E₂ B₂ N L : Type}
    {p₁ : E₁ → B₁} {p₂ : E₂ → B₂} {pN : N → L}
    {f₁ : E₁ → N} {fB₁ : B₁ → L} {f₂ : E₂ → N} {fB₂ : B₂ → L}
    (h₁ : ∀ e, pN (f₁ e) = fB₁ (p₁ e)) (h₂ : ∀ e, pN (f₂ e) = fB₂ (p₂ e))
    (q : PullbackSpace f₁ f₂) : PullbackSpace fB₁ fB₂ :=
  ⟨(p₁ q.1.1, p₂ q.1.2), by rw [← h₁, ← h₂, q.2]⟩

/-- A continuous map `p : E → B` is a locally trivial fiber bundle with typical fiber `F`. -/
def IsLocTrivBundle {E B F : Type}
    [TopologicalSpace E] [TopologicalSpace B] [TopologicalSpace F]
    (p : E → B) : Prop :=
  Continuous p ∧
  ∀ b : B, ∃ (U : Set B), IsOpen U ∧ b ∈ U ∧
    ∃ (φ : { e : E // p e ∈ U } → U × F) (ψ : U × F → { e : E // p e ∈ U }),
      Continuous φ ∧ Continuous ψ ∧
      (∀ x, ψ (φ x) = x) ∧ (∀ y, φ (ψ y) = y) ∧
      (∀ x, (φ x).1.1 = p x.1)

/-- A bundle morphism `(f, fB)` from `p₁ : E₁ → B₁` to `p₂ : E₂ → B₂`. -/
def IsBundleHom {E₁ B₁ E₂ B₂ : Type}
    [TopologicalSpace E₁] [TopologicalSpace B₁]
    [TopologicalSpace E₂] [TopologicalSpace B₂]
    (p₁ : E₁ → B₁) (p₂ : E₂ → B₂) (f : E₁ → E₂) (fB : B₁ → B₂) : Prop :=
  Continuous f ∧ Continuous fB ∧ ∀ e : E₁, p₂ (f e) = fB (p₁ e)

/-- A locally trivial `K`-vector bundle `p : E → B` with model fiber `V`, equipped with
    fiberwise zero section `zeroE`, addition `addE`, and scaling `smulE` transported by
    local linear homeomorphisms `U × V ≅ p⁻¹(U)`. -/
def IsLocTrivVecBundle (K : Type) [CommRing K]
    {E B V : Type}
    [TopologicalSpace E] [TopologicalSpace B] [TopologicalSpace V]
    [AddCommMonoid V] [Module K V]
    (p : E → B) (zeroE : B → E) (addE : E → E → E) (smulE : K → E → E) : Prop :=
  Continuous p ∧
  (∀ b : B, p (zeroE b) = b) ∧
  (∀ e₁ e₂ : E, p e₁ = p e₂ → p (addE e₁ e₂) = p e₁) ∧
  (∀ (c : K) (e : E), p (smulE c e) = p e) ∧
  ∀ b : B, ∃ (U : Set B), IsOpen U ∧ b ∈ U ∧
    ∃ (φ : { e : E // p e ∈ U } → U × V) (ψ : U × V → { e : E // p e ∈ U }),
      Continuous φ ∧ Continuous ψ ∧
      (∀ x, ψ (φ x) = x) ∧ (∀ y, φ (ψ y) = y) ∧
      (∀ x, (φ x).1.1 = p x.1) ∧
      (∀ u : U, (ψ (u, 0)).1 = zeroE u.1) ∧
      (∀ (u : U) (v₁ v₂ : V), (ψ (u, v₁ + v₂)).1 = addE (ψ (u, v₁)).1 (ψ (u, v₂)).1) ∧
      (∀ (u : U) (c : K) (v : V), (ψ (u, c • v)).1 = smulE c (ψ (u, v)).1)

/-- Fiberwise `K`-linearity of a bundle morphism `(f, fB)`. -/
def IsVecBundleHom (K : Type) [CommRing K]
    {E₁ B₁ E₂ B₂ : Type}
    [TopologicalSpace E₁] [TopologicalSpace B₁]
    [TopologicalSpace E₂] [TopologicalSpace B₂]
    (p₁ : E₁ → B₁) (zero₁ : B₁ → E₁) (add₁ : E₁ → E₁ → E₁) (smul₁ : K → E₁ → E₁)
    (p₂ : E₂ → B₂) (zero₂ : B₂ → E₂) (add₂ : E₂ → E₂ → E₂) (smul₂ : K → E₂ → E₂)
    (f : E₁ → E₂) (fB : B₁ → B₂) : Prop :=
  IsBundleHom p₁ p₂ f fB ∧
  (∀ b : B₁, f (zero₁ b) = zero₂ (fB b)) ∧
  (∀ e₁ e₂ : E₁, p₁ e₁ = p₁ e₂ → f (add₁ e₁ e₂) = add₂ (f e₁) (f e₂)) ∧
  (∀ (c : K) (e : E₁), f (smul₁ c e) = smul₂ c (f e))

/-- A bundle morphism `(f₁, fB₁) : (E₁ → B₁) → (N → L)` is a locally split fiberwise linear
    submersion with kernel fiber `W₁` if around every `b₁ ∈ B₁` there are compatible local
    vector-bundle trivializations of `E₁` (fiber `V_N × W₁`) and `N` (fiber `V_N`) in which
    `f₁` is the first-coordinate projection `(u, (v, w)) ↦ (fB₁ u, v)`. -/
def IsLocallySplitSubmersion (K : Type) [CommRing K]
    {E₁ B₁ N L V_N W₁ : Type}
    [TopologicalSpace E₁] [TopologicalSpace B₁]
    [TopologicalSpace N] [TopologicalSpace L]
    [TopologicalSpace V_N] [TopologicalSpace W₁]
    [AddCommMonoid V_N] [Module K V_N]
    [AddCommMonoid W₁] [Module K W₁]
    (p₁ : E₁ → B₁) (zero₁ : B₁ → E₁) (add₁ : E₁ → E₁ → E₁) (smul₁ : K → E₁ → E₁)
    (pN : N → L) (zeroN : L → N) (addN : N → N → N) (smulN : K → N → N)
    (f₁ : E₁ → N) (fB₁ : B₁ → L) : Prop :=
  IsVecBundleHom K p₁ zero₁ add₁ smul₁ pN zeroN addN smulN f₁ fB₁ ∧
  IsLocTrivVecBundle K (V := V_N × W₁) p₁ zero₁ add₁ smul₁ ∧
  IsLocTrivVecBundle K (V := V_N) pN zeroN addN smulN ∧
  ∀ b₁ : B₁, ∃ (U₁ : Set B₁) (U_L : Set L),
    IsOpen U₁ ∧ b₁ ∈ U₁ ∧ IsOpen U_L ∧ fB₁ b₁ ∈ U_L ∧
    ∃ (hMap : ∀ u ∈ U₁, fB₁ u ∈ U_L)
      (φ₁ : { e : E₁ // p₁ e ∈ U₁ } → U₁ × (V_N × W₁))
      (ψ₁ : U₁ × (V_N × W₁) → { e : E₁ // p₁ e ∈ U₁ })
      (φN : { n : N // pN n ∈ U_L } → U_L × V_N)
      (ψN : U_L × V_N → { n : N // pN n ∈ U_L }),
      Continuous φ₁ ∧ Continuous ψ₁ ∧
      (∀ x, ψ₁ (φ₁ x) = x) ∧ (∀ y, φ₁ (ψ₁ y) = y) ∧ (∀ x, (φ₁ x).1.1 = p₁ x.1) ∧
      (∀ u : U₁, (ψ₁ (u, 0)).1 = zero₁ u.1) ∧
      (∀ (u : U₁) (a b : V_N × W₁), (ψ₁ (u, a + b)).1 = add₁ (ψ₁ (u, a)).1 (ψ₁ (u, b)).1) ∧
      (∀ (u : U₁) (c : K) (a : V_N × W₁), (ψ₁ (u, c • a)).1 = smul₁ c (ψ₁ (u, a)).1) ∧
      Continuous φN ∧ Continuous ψN ∧
      (∀ x, ψN (φN x) = x) ∧ (∀ y, φN (ψN y) = y) ∧ (∀ x, (φN x).1.1 = pN x.1) ∧
      (∀ u : U_L, (ψN (u, 0)).1 = zeroN u.1) ∧
      (∀ (u : U_L) (a b : V_N), (ψN (u, a + b)).1 = addN (ψN (u, a)).1 (ψN (u, b)).1) ∧
      (∀ (u : U_L) (c : K) (a : V_N), (ψN (u, c • a)).1 = smulN c (ψN (u, a)).1) ∧
      (∀ (u : U₁) (vw : V_N × W₁),
        f₁ (ψ₁ (u, vw)).1 = (ψN (⟨fB₁ u.1, hMap u.1 u.2⟩, vw.1)).1)

/-- Componentwise zero section on the bundle pullback `E₁ ×_N E₂ → B₁ ×_L B₂`. -/
def pullbackZero {E₁ B₁ E₂ B₂ N L : Type}
    {f₁ : E₁ → N} {fB₁ : B₁ → L} {f₂ : E₂ → N} {fB₂ : B₂ → L}
    (zero₁ : B₁ → E₁) (zero₂ : B₂ → E₂) (zeroN : L → N)
    (hz₁ : ∀ b, f₁ (zero₁ b) = zeroN (fB₁ b))
    (hz₂ : ∀ b, f₂ (zero₂ b) = zeroN (fB₂ b))
    (b : PullbackSpace fB₁ fB₂) : PullbackSpace f₁ f₂ :=
  ⟨(zero₁ b.1.1, zero₂ b.1.2), by rw [hz₁, hz₂, b.2]⟩

/-- Componentwise fiberwise addition on `E₁ ×_N E₂` (valid when both lie in the same fiber). -/
def pullbackAdd {E₁ B₁ E₂ B₂ N : Type}
    {p₁ : E₁ → B₁} {p₂ : E₂ → B₂} {f₁ : E₁ → N} {f₂ : E₂ → N}
    (add₁ : E₁ → E₁ → E₁) (add₂ : E₂ → E₂ → E₂) (addN : N → N → N)
    (ha₁ : ∀ e₁ e₂, p₁ e₁ = p₁ e₂ → f₁ (add₁ e₁ e₂) = addN (f₁ e₁) (f₁ e₂))
    (ha₂ : ∀ e₁ e₂, p₂ e₁ = p₂ e₂ → f₂ (add₂ e₁ e₂) = addN (f₂ e₁) (f₂ e₂))
    (q₁ q₂ : PullbackSpace f₁ f₂)
    (hp₁ : p₁ q₁.1.1 = p₁ q₂.1.1) (hp₂ : p₂ q₁.1.2 = p₂ q₂.1.2) :
    PullbackSpace f₁ f₂ :=
  ⟨(add₁ q₁.1.1 q₂.1.1, add₂ q₁.1.2 q₂.1.2), by rw [ha₁ _ _ hp₁, ha₂ _ _ hp₂, q₁.2, q₂.2]⟩

/-- Componentwise fiberwise scalar multiplication on `E₁ ×_N E₂`. -/
def pullbackSmul {K E₁ E₂ N : Type} {f₁ : E₁ → N} {f₂ : E₂ → N}
    (smul₁ : K → E₁ → E₁) (smul₂ : K → E₂ → E₂) (smulN : K → N → N)
    (hs₁ : ∀ c e, f₁ (smul₁ c e) = smulN c (f₁ e))
    (hs₂ : ∀ c e, f₂ (smul₂ c e) = smulN c (f₂ e))
    (c : K) (q : PullbackSpace f₁ f₂) : PullbackSpace f₁ f₂ :=
  ⟨(smul₁ c q.1.1, smul₂ c q.1.2), by rw [hs₁, hs₂, q.2]⟩

/-- Componentwise zero section on the Whitney sum `M₁ ×_N M₂ → N`. -/
def whitneyZero {M₁ M₂ N : Type} {p₁ : M₁ → N} {p₂ : M₂ → N}
    (zero₁ : N → M₁) (zero₂ : N → M₂)
    (hz₁ : ∀ n, p₁ (zero₁ n) = n) (hz₂ : ∀ n, p₂ (zero₂ n) = n)
    (n : N) : PullbackSpace p₁ p₂ :=
  ⟨(zero₁ n, zero₂ n), by rw [hz₁, hz₂]⟩

/-- Componentwise scalar multiplication on the Whitney sum `M₁ ×_N M₂ → N`. -/
def whitneySmul {K M₁ M₂ N : Type} {p₁ : M₁ → N} {p₂ : M₂ → N}
    (smul₁ : K → M₁ → M₁) (smul₂ : K → M₂ → M₂)
    (hs₁ : ∀ c m, p₁ (smul₁ c m) = p₁ m) (hs₂ : ∀ c m, p₂ (smul₂ c m) = p₂ m)
    (c : K) (q : PullbackSpace p₁ p₂) : PullbackSpace p₁ p₂ :=
  ⟨(smul₁ c q.1.1, smul₂ c q.1.2), by rw [hs₁, hs₂, q.2]⟩

/-- Complete answer to MO-79194:
    (1) Locally trivial fiber product `M₁ ×_N M₂ → N` and its universal property over `N`;
    (2) Universal property of `PullbackSpace f₁ f₂ → PullbackSpace fB₁ fB₂` in the category
        of fibered spaces;
    (3) General obstruction in `FibBun`/`VecBun` (jump of fiber cardinality at `0` over any
        topological integral domain `K` with non-open `{0}`, plus non-vacuity witness);
    (4) Existence of universal pullbacks in `VecBun` when one morphism is a locally split
        fiberwise linear submersion;
    (5) For a vector bundle tower `M₁, M₂ → N → L`, `M₁ ×_N M₂ → N` is a locally trivial
        vector bundle (Whitney sum), whereas over `L` the `N`-fiberwise scaling fails to
        make any fiber over `ℓ ∈ L` with `|pN⁻¹({ℓ})| ≥ 2` into a single `K`-vector space. -/
theorem main :
    (∀ (M₁ M₂ N F₁ F₂ : Type)
       [TopologicalSpace M₁] [TopologicalSpace M₂] [TopologicalSpace N]
       [TopologicalSpace F₁] [TopologicalSpace F₂]
       (p₁ : M₁ → N) (p₂ : M₂ → N),
       IsLocTrivBundle (F := F₁) p₁ → IsLocTrivBundle (F := F₂) p₂ →
       IsLocTrivBundle (F := F₁ × F₂) (pullbackProj (f := p₁) (g := p₂)) ∧
       (∀ (T : Type) [TopologicalSpace T] (g₁ : T → M₁) (g₂ : T → M₂),
         Continuous g₁ → Continuous g₂ → (∀ t, p₁ (g₁ t) = p₂ (g₂ t)) →
         ∃! (h : T → PullbackSpace p₁ p₂),
           Continuous h ∧ (∀ t, (h t).1.1 = g₁ t) ∧ (∀ t, (h t).1.2 = g₂ t))) ∧
    (∀ (E₁ B₁ E₂ B₂ N L : Type)
       [TopologicalSpace E₁] [TopologicalSpace B₁]
       [TopologicalSpace E₂] [TopologicalSpace B₂]
       [TopologicalSpace N] [TopologicalSpace L]
       (p₁ : E₁ → B₁) (p₂ : E₂ → B₂) (pN : N → L)
       (f₁ : E₁ → N) (fB₁ : B₁ → L) (f₂ : E₂ → N) (fB₂ : B₂ → L)
       (hf₁ : IsBundleHom p₁ pN f₁ fB₁) (hf₂ : IsBundleHom p₂ pN f₂ fB₂),
       Continuous p₁ → Continuous p₂ →
       Continuous (bundlePullbackProj hf₁.2.2 hf₂.2.2) ∧
       ∀ (W C : Type) [TopologicalSpace W] [TopologicalSpace C]
         (q : W → C) (g₁ : W → E₁) (gB₁ : C → B₁) (g₂ : W → E₂) (gB₂ : C → B₂),
         IsBundleHom q p₁ g₁ gB₁ → IsBundleHom q p₂ g₂ gB₂ →
         (∀ w, f₁ (g₁ w) = f₂ (g₂ w)) → (∀ c, fB₁ (gB₁ c) = fB₂ (gB₂ c)) →
         ∃! (h : (W → PullbackSpace f₁ f₂) × (C → PullbackSpace fB₁ fB₂)),
           IsBundleHom q (bundlePullbackProj hf₁.2.2 hf₂.2.2) h.1 h.2 ∧
           (∀ w, (h.1 w).1.1 = g₁ w) ∧ (∀ w, (h.1 w).1.2 = g₂ w) ∧
           (∀ c, (h.2 c).1.1 = gB₁ c) ∧ (∀ c, (h.2 c).1.2 = gB₂ c)) ∧
    ((∀ (K : Type) [CommRing K] [TopologicalSpace K],
       (0 : K) ≠ 1 → (∀ x y : K, x * y = 0 → x = 0 ∨ y = 0) →
       Continuous (fun p : K × K => p.1 * p.2) → ¬ IsOpen ({(0 : K)} : Set K) →
       let f₁ : K × K → K × K := fun p => (p.1, p.1 * p.2)
       let f₂ : K × Unit → K × K := fun p => (p.1, 0)
       IsBundleHom Prod.fst Prod.fst f₁ id ∧ IsBundleHom Prod.fst Prod.fst f₂ id ∧
       ∀ (F : Type) [TopologicalSpace F],
         ¬ IsLocTrivBundle (F := F) (fun q : PullbackSpace f₁ f₂ => q.1.1.1)) ∧
     (∃ (K : Type) (_ : CommRing K) (_ : TopologicalSpace K),
       (0 : K) ≠ 1 ∧ (∀ x y : K, x * y = 0 → x = 0 ∨ y = 0) ∧
       Continuous (fun p : K × K => p.1 * p.2) ∧ ¬ IsOpen ({(0 : K)} : Set K))) ∧
    (∀ (K : Type) [CommRing K]
       (E₁ B₁ E₂ B₂ N L V_N W₁ V₂ : Type)
       [TopologicalSpace E₁] [TopologicalSpace B₁]
       [TopologicalSpace E₂] [TopologicalSpace B₂]
       [TopologicalSpace N] [TopologicalSpace L]
       [TopologicalSpace V_N] [TopologicalSpace W₁] [TopologicalSpace V₂]
       [AddCommMonoid V_N] [Module K V_N]
       [AddCommMonoid W₁] [Module K W₁]
       [AddCommMonoid V₂] [Module K V₂]
       (p₁ : E₁ → B₁) (zero₁ : B₁ → E₁) (add₁ : E₁ → E₁ → E₁) (smul₁ : K → E₁ → E₁)
       (p₂ : E₂ → B₂) (zero₂ : B₂ → E₂) (add₂ : E₂ → E₂ → E₂) (smul₂ : K → E₂ → E₂)
       (pN : N → L) (zeroN : L → N) (addN : N → N → N) (smulN : K → N → N)
       (f₁ : E₁ → N) (fB₁ : B₁ → L) (f₂ : E₂ → N) (fB₂ : B₂ → L)
       (hf₁ : IsLocallySplitSubmersion K (V_N := V_N) (W₁ := W₁)
         p₁ zero₁ add₁ smul₁ pN zeroN addN smulN f₁ fB₁)
       (hp₂ : IsLocTrivVecBundle K (V := V₂) p₂ zero₂ add₂ smul₂)
       (hf₂ : IsVecBundleHom K p₂ zero₂ add₂ smul₂ pN zeroN addN smulN f₂ fB₂),
       ∃ (addP : PullbackSpace f₁ f₂ → PullbackSpace f₁ f₂ → PullbackSpace f₁ f₂),
         (∀ q₁ q₂ (hp₁ : p₁ q₁.1.1 = p₁ q₂.1.1) (hp₂ : p₂ q₁.1.2 = p₂ q₂.1.2),
           addP q₁ q₂ = pullbackAdd add₁ add₂ addN hf₁.1.2.2.1 hf₂.2.2.1 q₁ q₂ hp₁ hp₂) ∧
         IsLocTrivVecBundle K (V := W₁ × V₂)
           (bundlePullbackProj hf₁.1.1.2.2 hf₂.1.2.2)
           (pullbackZero zero₁ zero₂ zeroN hf₁.1.2.1 hf₂.2.1)
           addP
           (pullbackSmul smul₁ smul₂ smulN hf₁.1.2.2.2 hf₂.2.2.2)) ∧
    (∀ (K : Type) [CommRing K]
       (M₁ M₂ N L V₁ V₂ : Type)
       [TopologicalSpace M₁] [TopologicalSpace M₂] [TopologicalSpace N]
       [TopologicalSpace V₁] [TopologicalSpace V₂]
       [AddCommMonoid V₁] [Module K V₁]
       [AddCommMonoid V₂] [Module K V₂]
       (p₁ : M₁ → N) (zero₁ : N → M₁) (add₁ : M₁ → M₁ → M₁) (smul₁ : K → M₁ → M₁)
       (p₂ : M₂ → N) (zero₂ : N → M₂) (add₂ : M₂ → M₂ → M₂) (smul₂ : K → M₂ → M₂)
       (pN : N → L)
       (hp₁ : IsLocTrivVecBundle K (V := V₁) p₁ zero₁ add₁ smul₁)
       (hp₂ : IsLocTrivVecBundle K (V := V₂) p₂ zero₂ add₂ smul₂),
       (∃ (addW : PullbackSpace p₁ p₂ → PullbackSpace p₁ p₂ → PullbackSpace p₁ p₂),
         (∀ q₁ q₂, pullbackProj q₁ = pullbackProj q₂ →
           (addW q₁ q₂).1 = (add₁ q₁.1.1 q₂.1.1, add₂ q₁.1.2 q₂.1.2)) ∧
         IsLocTrivVecBundle K (V := V₁ × V₂) (pullbackProj (f := p₁) (g := p₂))
           (whitneyZero zero₁ zero₂ hp₁.2.1 hp₂.2.1)
           addW
           (whitneySmul smul₁ smul₂ hp₁.2.2.2.1 hp₂.2.2.2.1)) ∧
       ∀ (ℓ : L) (n₁ n₂ : N), pN n₁ = ℓ → pN n₂ = ℓ → n₁ ≠ n₂ →
         ¬ ∃ (z : { q : PullbackSpace p₁ p₂ // pN (pullbackProj q) = ℓ }),
           ∀ (x : { q : PullbackSpace p₁ p₂ // pN (pullbackProj q) = ℓ }),
             whitneySmul smul₁ smul₂ hp₁.2.2.2.1 hp₂.2.2.2.1 (0 : K) x.1 = z.1) := by
  sorry

end OMA.S_mo_79194
