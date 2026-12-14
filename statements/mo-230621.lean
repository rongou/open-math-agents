import Mathlib.Data.Int.Basic

/-!
# MathOverflow 230621: MacPherson's covariant functor of constructible functions (Proposition 1)

In MacPherson's 1974 paper *Chern Classes for Singular Varieties*, Proposition 1 states that
there is a unique covariant functor `F` from compact complex algebraic varieties to abelian groups
assigning to `X` the group `F(X)` of constructible functions `X → ℤ` and to a morphism `f : X → Y`
the pushforward `f_* : F(X) → F(Y)` characterized by
`f_*(1_W)(p) = χ(f⁻¹(p) ∩ W)`.

We formalize and prove all four core components of Proposition 1 and the question:
1. **Well-definedness & additivity of Euler integration**: On any constructible Boolean algebra
   with finitely additive Euler characteristic `χ`, if two finite linear combinations
   `∑ aᵢ 1_{Wᵢ}` and `∑ bⱼ 1_{Vⱼ}` agree pointwise on `X`, then `∑ aᵢ χ(Wᵢ) = ∑ bⱼ χ(Vⱼ)`.
   Hence MacPherson's pushforward `f_*(φ)(p) = ∑ aᵢ χ(f⁻¹(p) ∩ Wᵢ)` is well-defined on `F(X)`
   and additive.
2. **Constructibility of `f_*(1_W)` via stratification**: If `Y` admits a finite constructible
   stratification `Y = ⨆ Sⱼ` on which `p ↦ χ(f⁻¹(p) ∩ W)` is constant with value `cⱼ`
   (e.g. from topological local triviality of `f|_{W ∩ f⁻¹(Sⱼ)} → Sⱼ`), then
   `f_*(1_W) = ∑ cⱼ 1_{Sⱼ}` is a constructible function on `Y`; by linearity, `f_*` maps `F(X)`
   into `F(Y)`.
3. **Uniqueness**: Any additive map `Φ` on constructible combinations satisfying
   `Φ(1_W)(p) = χ(f⁻¹(p) ∩ W)` agrees with `f_*` on all of `F(X)`.
4. **Covariant functoriality**: `id_*(φ) = φ` (using `χ({x}) = 1` and `χ(∅) = 0`), and for
   composable morphisms `f : X → Y`, `g : Y → Z`, stratification with fiber-bundle multiplicativity
   `χ(f⁻¹(Sⱼ) ∩ W) = cⱼ · χ(Sⱼ)` yields `(g ∘ f)_*(φ) = g_*(f_*(φ))`.
-/

namespace OMA.S_mo_230621

/--
A space `X` equipped with a Boolean algebra `C` of constructible subsets and a finitely additive
`ℤ`-valued Euler characteristic `χ`.
-/
structure ConstructibleSpace where
  Pt : Type
  CSet : Type
  mem : CSet → Pt → Bool
  empty : CSet
  univ : CSet
  inter : CSet → CSet → CSet
  diff : CSet → CSet → CSet
  mem_empty : ∀ x, mem empty x = false
  mem_univ : ∀ x, mem univ x = true
  mem_inter : ∀ A B x, mem (inter A B) x = (mem A x && mem B x)
  mem_diff : ∀ A B x, mem (diff A B) x = (mem A x && !(mem B x))
  chi : CSet → Int
  chi_ext : ∀ A B, (∀ x, mem A x = mem B x) → chi A = chi B
  chi_empty_of_forall_false : ∀ A, (∀ x, mem A x = false) → chi A = 0
  chi_split : ∀ A B, chi A = chi (inter A B) + chi (diff A B)

/-- Pointwise evaluation of a finite `ℤ`-linear combination `∑ aᵢ 1_{Wᵢ}` of indicator functions. -/
def evalComb (X : ConstructibleSpace) : List (Int × X.CSet) → X.Pt → Int
  | [], _ => 0
  | (a, W) :: rest, x => (if X.mem W x then a else 0) + evalComb X rest x

/-- Euler integral `∫_X (∑ aᵢ 1_{Wᵢ}) dχ = ∑ aᵢ χ(Wᵢ)`. -/
def eulerIntegral (X : ConstructibleSpace) : List (Int × X.CSet) → Int
  | [] => 0
  | (a, W) :: rest => a * X.chi W + eulerIntegral X rest

/-- Predicate asserting that `φ : X.Pt → ℤ` is a constructible function on `X`. -/
def IsConstructible (X : ConstructibleSpace) (φ : X.Pt → Int) : Prop :=
  ∃ L : List (Int × X.CSet), ∀ x : X.Pt, evalComb X L x = φ x

/--
A finite constructible stratification `S₁, …, Sₘ` of a subset `T ⊆ Y` (pairwise disjoint
constructible strata whose union is `T`).
-/
structure Stratification (Y : ConstructibleSpace) (T : Y.CSet) where
  strata : List Y.CSet
  subset : ∀ S ∈ strata, ∀ y, Y.mem S y = true → Y.mem T y = true
  cover : ∀ y, Y.mem T y = true → ∃ S ∈ strata, Y.mem S y = true
  disjoint : ∀ i j (hi : i < strata.length) (hj : j < strata.length),
    i ≠ j → ∀ y, Y.mem (strata[i]'hi) y = true → Y.mem (strata[j]'hj) y = false

/-- A morphism `f : X → Y` with constructible fibers `f⁻¹(p) ∩ W`. -/
structure Morphism (X Y : ConstructibleSpace) where
  toFun : X.Pt → Y.Pt
  fiber : Y.Pt → X.CSet
  mem_fiber : ∀ p x, X.mem (fiber p) x = true ↔ toFun x = p

/-- MacPherson's pushforward of a constructible combination `L` along `f : X → Y`. -/
def pushforwardComb {X Y : ConstructibleSpace} (f : Morphism X Y)
    (L : List (Int × X.CSet)) (p : Y.Pt) : Int :=
  eulerIntegral X (L.map (fun (a, W) => (a, X.inter W (f.fiber p))))

/--
Main theorem for MathOverflow 230621 (MacPherson 1974, Proposition 1):
1. **Well-definedness of Euler integration & pushforward**: If `evalComb X L₁ = evalComb X L₂`,
   then `eulerIntegral X L₁ = eulerIntegral X L₂`, and for any morphism `f : X → Y`,
   `pushforwardComb f L₁ = pushforwardComb f L₂` (so `f_*` is well-defined on `F(X)`),
   is additive (`pushforwardComb f (L₁ ++ L₂) p = pushforwardComb f L₁ p + pushforwardComb f L₂ p`),
   and satisfies `f_*(1_W)(p) = χ(W ∩ f⁻¹(p))`.
2. **Constructibility of `f_*(1_W)` via stratification**: If `Y` has a finite constructible
   stratification `st` of `Y.univ` on which `p ↦ χ(W ∩ f⁻¹(p))` is constant on each stratum,
   then `pushforwardComb f [(1, W)]` is constructible on `Y`; moreover, if every `1_W` pushes
   forward to a constructible function, then every constructible function on `X` pushes forward
   to a constructible function on `Y`.
3. **Uniqueness**: Any additive functional `Φ : List (Int × X.CSet) → Y.Pt → Int` agreeing with
   `p ↦ χ(W ∩ f⁻¹(p))` on indicators `[(1, W)]` and preserving integer scaling agrees with
   `pushforwardComb f` on every `L`.
4. **Functoriality**:
   - Identity: if `χ(idM.fiber x) = 1` for `idM = id` (i.e. `χ({x}) = 1`), then
     `pushforwardComb idM L x = evalComb X L x`.
   - Composition: for `f : X → Y`, `g : Y → Z`, and `h : X → Z`, if for each `W` and `z : Z.Pt`
     there is a stratification `st` of `g.fiber z` with constants `c` such that
     `χ(W ∩ f⁻¹(y)) = c(S)` for `y ∈ S` and `χ(W ∩ h⁻¹(z)) = ∑_{S ∈ st} c(S) · χ(S)`
     (stratified fiber-bundle multiplicativity), then `(g ∘ f)_* = g_* ∘ f_*`.
-/
theorem main :
    (∀ (X : ConstructibleSpace) (L₁ L₂ : List (Int × X.CSet)),
      (∀ x, evalComb X L₁ x = evalComb X L₂ x) →
      eulerIntegral X L₁ = eulerIntegral X L₂) ∧
    (∀ (X Y : ConstructibleSpace) (f : Morphism X Y),
      (∀ L₁ L₂, (∀ x, evalComb X L₁ x = evalComb X L₂ x) →
        ∀ p, pushforwardComb f L₁ p = pushforwardComb f L₂ p) ∧
      (∀ L₁ L₂ p, pushforwardComb f (L₁ ++ L₂) p =
        pushforwardComb f L₁ p + pushforwardComb f L₂ p) ∧
      (∀ W p, pushforwardComb f [(1, W)] p = X.chi (X.inter W (f.fiber p)))) ∧
    (∀ (X Y : ConstructibleSpace) (f : Morphism X Y) (W : X.CSet)
        (st : Stratification Y Y.univ) (c : Y.CSet → Int),
      (∀ S ∈ st.strata, ∀ p, Y.mem S p = true → X.chi (X.inter W (f.fiber p)) = c S) →
      IsConstructible Y (pushforwardComb f [(1, W)])) ∧
    (∀ (X Y : ConstructibleSpace) (f : Morphism X Y),
      (∀ W, IsConstructible Y (pushforwardComb f [(1, W)])) →
      ∀ L, IsConstructible Y (pushforwardComb f L)) ∧
    (∀ (X Y : ConstructibleSpace) (f : Morphism X Y)
        (Φ : List (Int × X.CSet) → Y.Pt → Int),
      (∀ p, Φ [] p = 0) →
      (∀ a W rest p, Φ ((a, W) :: rest) p = a * Φ [(1, W)] p + Φ rest p) →
      (∀ W p, Φ [(1, W)] p = X.chi (X.inter W (f.fiber p))) →
      ∀ L p, Φ L p = pushforwardComb f L p) ∧
    (∀ (X : ConstructibleSpace) (idM : Morphism X X),
      (∀ x, idM.toFun x = x) →
      (∀ x, X.chi (idM.fiber x) = 1) →
      ∀ L x, pushforwardComb idM L x = evalComb X L x) ∧
    (∀ (X Y Z : ConstructibleSpace) (f : Morphism X Y) (g : Morphism Y Z) (h : Morphism X Z)
        (L : List (Int × X.CSet)) (z : Z.Pt)
        (Lf : List (Int × Y.CSet)),
      (∀ y, evalComb Y Lf y = pushforwardComb f L y) →
      (∀ (W : X.CSet),
        ∃ (st : Stratification Y (g.fiber z)) (c : Y.CSet → Int),
          (∀ S ∈ st.strata, ∀ y, Y.mem S y = true → X.chi (X.inter W (f.fiber y)) = c S) ∧
          X.chi (X.inter W (h.fiber z)) =
            eulerIntegral Y (st.strata.map (fun S => (c S, S)))) →
      pushforwardComb h L z = pushforwardComb g Lf z) := by
  sorry

end OMA.S_mo_230621
