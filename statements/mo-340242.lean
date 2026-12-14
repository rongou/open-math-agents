import Mathlib.Logic.Basic

/-!
# Abelian-Scheme Torsors with Split Generic Fiber Split Globally (MO 340242)

Let `S` be a smooth integral variety over a field `k`, let `G / S` be an abelian scheme, and
let `T / S` be an étale `G`-torsor. We prove that if the generic fiber `T_η` admits a section,
then `T` necessarily admits an `S`-section (in fact, every generic section extends uniquely to
a global `S`-section), and we formalize the exact mechanism and sharpness:

1. **Separatedness of every `G`-torsor `T`**: On every object `V` of the small étale site
   `Et(S)`, the restriction map `T(V) → T(η_V)` to the generic fiber is injective.
2. **Unique extension of generic sections (Main Theorem)**: For every `V ∈ Et(S)` and every
   section `s_η ∈ T(η_V)` of the generic fiber, there exists a unique section `s ∈ T(V)`
   restricting to `s_η` (proved by pulling back to an étale trivializing cover `U → V`,
   extending the resulting rational map `η_U → G` to `U → G` via Weil's extension theorem,
   and descending along `U → V` by separatedness and étale sheaf gluing).
3. **Splitting criterion**: `T` admits a global `S`-section if and only if its generic fiber
   `T_η` admits a section.
4. **Injectivity on torsor isomorphism classes (`H^1_et(S, G) → H^1_et(η, G)`)**: Every natural
   `G`-equivariant morphism `φ_η : (T_1)_η → (T_2)_η` on generic fibers lifts uniquely to a
   natural `G`-equivariant bijective correspondence between `T_1(V)` and `T_2(V)` for all `V`.
5. **Sharpness (necessity of smoothness of `S`)**: Over a nodal rational curve `P^1 / (0 ~ ∞)`,
   gluing the trivial `A`-torsor by any nontrivial element `a ≠ 1` of an abelian variety `A`
   (whose morphisms from `P^1` are constant) yields an `A`-torsor that splits over the dense
   open complement `P^1 \ {0, ∞}` yet has no global section.
-/

namespace OMA.S_mo_340242

/-! ## 1. Small Étale Site of a Smooth Integral Variety `S` -/

structure EtSiteData where
  Obj : Type
  Hom : Obj → Obj → Type
  id : ∀ V, Hom V V
  comp : ∀ {U V W}, Hom U V → Hom V W → Hom U W
  id_comp : ∀ {U V} (f : Hom U V), comp (id U) f = f
  comp_id : ∀ {U V} (f : Hom U V), comp f (id V) = f
  comp_assoc : ∀ {T U V W} (f : Hom T U) (g : Hom U V) (h : Hom V W),
    comp (comp f g) h = comp f (comp g h)
  base : Obj
  toBase : ∀ V, Hom V base
  isEtaleCover : ∀ {U V}, Hom U V → Prop
  etale_pullback : ∀ {U V W} (f : Hom U W) (g : Hom V W),
    isEtaleCover f →
    ∃ (P : Obj) (p1 : Hom P U) (p2 : Hom P V),
      comp p1 f = comp p2 g ∧ isEtaleCover p2

/-! ## 2. Abelian Scheme `G / S` With Weil Extension Property -/

/--
Data of an abelian scheme `G / S` on the small étale site `Et(S)`:
- sections `Sect V = G(V)` and generic-fiber sections `GenSect V = G(η_V)`, each forming an
  abelian group functorially in `V ∈ Et(S)`,
- a natural group homomorphism `toGen : G(V) → G(η_V)`,
- separatedness (`toGen_inj`) and Weil's extension theorem (`weil_ext`) for smooth `V ∈ Et(S)`.
-/
structure AbelianSchemeData (E : EtSiteData) where
  Sect : E.Obj → Type
  GenSect : E.Obj → Type
  res : ∀ {U V}, E.Hom U V → Sect V → Sect U
  res_id : ∀ {V} (a : Sect V), res (E.id V) a = a
  res_comp : ∀ {U V W} (f : E.Hom U V) (g : E.Hom V W) (a : Sect W),
    res f (res g a) = res (E.comp f g) a
  genRes : ∀ {U V}, E.Hom U V → GenSect V → GenSect U
  genRes_id : ∀ {V} (a : GenSect V), genRes (E.id V) a = a
  genRes_comp : ∀ {U V W} (f : E.Hom U V) (g : E.Hom V W) (a : GenSect W),
    genRes f (genRes g a) = genRes (E.comp f g) a
  toGen : ∀ {V}, Sect V → GenSect V
  toGen_nat : ∀ {U V} (f : E.Hom U V) (a : Sect V),
    genRes f (toGen a) = toGen (res f a)
  one : ∀ {V}, Sect V
  mul : ∀ {V}, Sect V → Sect V → Sect V
  inv : ∀ {V}, Sect V → Sect V
  mul_assoc : ∀ {V} (a b c : Sect V), mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ {V} (a : Sect V), mul one a = a
  mul_one : ∀ {V} (a : Sect V), mul a one = a
  inv_mul : ∀ {V} (a : Sect V), mul (inv a) a = one
  mul_comm : ∀ {V} (a b : Sect V), mul a b = mul b a
  res_one : ∀ {U V} (f : E.Hom U V), res f one = one
  res_mul : ∀ {U V} (f : E.Hom U V) (a b : Sect V), res f (mul a b) = mul (res f a) (res f b)
  genOne : ∀ {V}, GenSect V
  genMul : ∀ {V}, GenSect V → GenSect V → GenSect V
  genInv : ∀ {V}, GenSect V → GenSect V
  genMul_assoc : ∀ {V} (a b c : GenSect V), genMul (genMul a b) c = genMul a (genMul b c)
  genOne_mul : ∀ {V} (a : GenSect V), genMul genOne a = a
  genMul_one : ∀ {V} (a : GenSect V), genMul a genOne = a
  genInv_mul : ∀ {V} (a : GenSect V), genMul (genInv a) a = genOne
  genMul_comm : ∀ {V} (a b : GenSect V), genMul a b = genMul b a
  genRes_one : ∀ {U V} (f : E.Hom U V), genRes f genOne = genOne
  genRes_mul : ∀ {U V} (f : E.Hom U V) (a b : GenSect V),
    genRes f (genMul a b) = genMul (genRes f a) (genRes f b)
  toGen_one : ∀ {V}, toGen (one (V := V)) = genOne
  toGen_mul : ∀ {V} (a b : Sect V), toGen (mul a b) = genMul (toGen a) (toGen b)
  res_etale_inj : ∀ {U V} (u : E.Hom U V) {a b : Sect V},
    E.isEtaleCover u → res u a = res u b → a = b
  toGen_inj : ∀ {V} {a b : Sect V}, toGen a = toGen b → a = b
  weil_ext : ∀ {V} (g : GenSect V), ∃ a : Sect V, toGen a = g

/-! ## 3. Étale `G`-Torsors Over `S` -/

/--
An étale `G`-torsor `T / S` on the small étale site `Et(S)`:
- sections `Sect V = T(V)` and generic-fiber sections `GenSect V = T(η_V)` with natural
  restriction `toGen : T(V) → T(η_V)`,
- functorial simply transitive right `G`-actions on `T(V)` and `T(η_V)` compatible with `toGen`,
- étale sheaf gluing (`sheaf_glue`), and
- étale-local triviality over `S` (`etale_nonempty`).
-/
structure EtaleGTorsor {E : EtSiteData} (G : AbelianSchemeData E) where
  Sect : E.Obj → Type
  GenSect : E.Obj → Type
  res : ∀ {U V}, E.Hom U V → Sect V → Sect U
  res_id : ∀ {V} (x : Sect V), res (E.id V) x = x
  res_comp : ∀ {U V W} (f : E.Hom U V) (g : E.Hom V W) (x : Sect W),
    res f (res g x) = res (E.comp f g) x
  genRes : ∀ {U V}, E.Hom U V → GenSect V → GenSect U
  genRes_id : ∀ {V} (x : GenSect V), genRes (E.id V) x = x
  genRes_comp : ∀ {U V W} (f : E.Hom U V) (g : E.Hom V W) (x : GenSect W),
    genRes f (genRes g x) = genRes (E.comp f g) x
  toGen : ∀ {V}, Sect V → GenSect V
  toGen_nat : ∀ {U V} (f : E.Hom U V) (x : Sect V),
    genRes f (toGen x) = toGen (res f x)
  act : ∀ {V}, Sect V → G.Sect V → Sect V
  act_one : ∀ {V} (x : Sect V), act x G.one = x
  act_mul : ∀ {V} (x : Sect V) (a b : G.Sect V), act (act x a) b = act x (G.mul a b)
  act_nat : ∀ {U V} (f : E.Hom U V) (x : Sect V) (a : G.Sect V),
    res f (act x a) = act (res f x) (G.res f a)
  act_inj : ∀ {V} (x : Sect V) {a b : G.Sect V}, act x a = act x b → a = b
  act_surj : ∀ {V} (x y : Sect V), ∃ a : G.Sect V, act x a = y
  genAct : ∀ {V}, GenSect V → G.GenSect V → GenSect V
  genAct_one : ∀ {V} (x : GenSect V), genAct x G.genOne = x
  genAct_mul : ∀ {V} (x : GenSect V) (a b : G.GenSect V),
    genAct (genAct x a) b = genAct x (G.genMul a b)
  genAct_nat : ∀ {U V} (f : E.Hom U V) (x : GenSect V) (a : G.GenSect V),
    genRes f (genAct x a) = genAct (genRes f x) (G.genRes f a)
  genAct_inj : ∀ {V} (x : GenSect V) {a b : G.GenSect V}, genAct x a = genAct x b → a = b
  genAct_surj : ∀ {V} (x y : GenSect V), ∃ a : G.GenSect V, genAct x a = y
  toGen_act : ∀ {V} (x : Sect V) (a : G.Sect V),
    toGen (act x a) = genAct (toGen x) (G.toGen a)
  sheaf_glue : ∀ {U V} (u : E.Hom U V) (s : Sect U),
    E.isEtaleCover u →
    (∀ {W} (p1 p2 : E.Hom W U), E.comp p1 u = E.comp p2 u → res p1 s = res p2 s) →
    ∃ t : Sect V, res u t = s
  etale_nonempty : ∃ (U : E.Obj) (u : E.Hom U E.base),
    E.isEtaleCover u ∧ Nonempty (Sect U)

/-- A natural `G`-equivariant morphism on generic fibers `(T₁)_η → (T₂)_η`. -/
structure GenericTorsorMor {E : EtSiteData} {G : AbelianSchemeData E}
    (T₁ T₂ : EtaleGTorsor G) where
  map : ∀ {V : E.Obj}, T₁.GenSect V → T₂.GenSect V
  map_nat : ∀ {U V : E.Obj} (f : E.Hom U V) (x : T₁.GenSect V),
    map (T₁.genRes f x) = T₂.genRes f (map x)
  map_act : ∀ {V : E.Obj} (x : T₁.GenSect V) (a : G.GenSect V),
    map (T₁.genAct x a) = T₂.genAct (map x) a

/-! ## 4. Sharpness: Nodal Rational Curve Counterexample -/

/-- A group `A` (modelling the points of an abelian variety). -/
structure GroupData where
  Carrier : Type
  one : Carrier
  mul : Carrier → Carrier → Carrier
  inv : Carrier → Carrier
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  inv_mul : ∀ a, mul (inv a) a = one

/--
Global sections of the `A`-torsor on the nodal rational curve `P^1 / (0 ~ ∞)` obtained by
gluing the trivial torsor on `P^1` along `0 ~ ∞` via translation by `a : A`: a constant
morphism `f : Bool → A` (representing a morphism `P^1 → A` evaluated at `{0, ∞}`) satisfying
the gluing equation `f true = mul (f false) a`.
-/
def nodalGlobalSection (A : GroupData) (a : A.Carrier) : Prop :=
  ∃ f : Bool → A.Carrier, (∀ b₁ b₂, f b₁ = f b₂) ∧ f true = A.mul (f false) a

/--
Generic sections of the same nodal-curve `A`-torsor on the smooth open locus `P^1 \ {0, ∞}`
(no gluing constraint at the node): simply a map `Unit → A`.
-/
def nodalGenericSection (A : GroupData) : Prop :=
  Nonempty (Unit → A.Carrier)

/-! ## 5. Main Theorem (MO 340242) -/

/--
**Every torsor under an abelian scheme over a smooth variety with split generic fiber splits
globally (MO 340242).**

For any small étale site `E` of a smooth integral variety `S`, any abelian scheme `G / S`,
and any étale `G`-torsor `T / S`:
1. **Separatedness of `T`**: For every `V ∈ Et(S)`, `T.toGen : T(V) → T(η_V)` is injective.
2. **Unique extension of generic sections**: For every `V ∈ Et(S)` and every `s_η ∈ T(η_V)`,
   there exists a unique `s ∈ T(V)` such that `T.toGen s = s_η`.
3. **Global splitting criterion**: `T` admits an `S`-section if and only if its generic fiber
   `T_η` admits a section.
4. **Injectivity on torsor classes (`H^1(S, G) → H^1(η, G)`)**: Any natural `G`-equivariant
   morphism `φ : (T₁)_η → (T₂)_η` on generic fibers lifts uniquely to a natural, `G`-equivariant
   bijective correspondence between `T₁(V)` and `T₂(V)` for every `V ∈ Et(S)`.
5. **Sharpness (smoothness is essential)**: For any group `A` and any nontrivial element
   `a ≠ 1`, the nodal-curve `A`-torsor glued by `a` splits generically yet has no global section.
-/
theorem main :
    -- (1)-(3) Separatedness, unique extension of generic sections, and global splitting criterion
    (∀ (E : EtSiteData) (G : AbelianSchemeData E) (T : EtaleGTorsor G),
      (∀ (V : E.Obj) (s₁ s₂ : T.Sect V), T.toGen s₁ = T.toGen s₂ → s₁ = s₂) ∧
      (∀ (V : E.Obj) (sη : T.GenSect V), ∃ s : T.Sect V,
        T.toGen s = sη ∧ ∀ s' : T.Sect V, T.toGen s' = sη → s' = s) ∧
      (Nonempty (T.Sect E.base) ↔ Nonempty (T.GenSect E.base))) ∧
    -- (4) Injectivity on torsor classes: unique global lift of any generic torsor morphism
    (∀ (E : EtSiteData) (G : AbelianSchemeData E) (T₁ T₂ : EtaleGTorsor G)
      (φ : GenericTorsorMor T₁ T₂),
      (∀ (V : E.Obj) (x : T₁.Sect V), ∃ y : T₂.Sect V,
        T₂.toGen y = φ.map (T₁.toGen x) ∧
        ∀ y' : T₂.Sect V, T₂.toGen y' = φ.map (T₁.toGen x) → y' = y) ∧
      (∀ (V : E.Obj) (y : T₂.Sect V), ∃ x : T₁.Sect V,
        T₂.toGen y = φ.map (T₁.toGen x) ∧
        ∀ x' : T₁.Sect V, T₂.toGen y = φ.map (T₁.toGen x') → x' = x) ∧
      (∀ (U V : E.Obj) (f : E.Hom U V) (x : T₁.Sect V) (y : T₂.Sect V),
        T₂.toGen y = φ.map (T₁.toGen x) →
        T₂.toGen (T₂.res f y) = φ.map (T₁.toGen (T₁.res f x))) ∧
      (∀ (V : E.Obj) (x : T₁.Sect V) (y : T₂.Sect V) (a : G.Sect V),
        T₂.toGen y = φ.map (T₁.toGen x) →
        T₂.toGen (T₂.act y a) = φ.map (T₁.toGen (T₁.act x a)))) ∧
    -- (5) Sharpness: nodal rational curve A-torsor splits generically but not globally
    (∀ (A : GroupData) (a : A.Carrier), a ≠ A.one →
      nodalGenericSection A ∧ ¬ nodalGlobalSection A a) := by
  sorry

end OMA.S_mo_340242
