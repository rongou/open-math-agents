import Mathlib.Algebra.Group.Hom.Defs

/-!
# MathOverflow 487506: Morphisms of classifying stacks

Formalizes the equivalence $\mathrm{Mor}(BH, BG) \simeq [\mathrm{Hom}(H, G)/G]$ (Alper,
*Stacks and Moduli*, Exercise 2.4.43) and answers how the conjugation action of $G(T)$ on
$\mathrm{Hom}(H_T, G_T)$ is defined and why the fiber of the quotient prestack over a test
scheme $T$ is the action groupoid $[\mathrm{Hom}(H_T, G_T)/G(T)]$:
1. At a single fiber (discrete groups $H, G$), conjugation `g • φ = (h ↦ g * φ h * g⁻¹)` is
   a left group action of $G$ on $\mathrm{Hom}(H, G)$, and natural isomorphisms $BH \to BG$
   between functors $\varphi_1, \varphi_2$ correspond bijectively and composition-compatibly to
   elements $g \in G$ with $g \cdot \varphi_1 = \varphi_2$.
2. For contravariant group-valued functors (group schemes via functor of points) $H, G$ on a
   base category $(\mathrm{Obj}, \mathrm{Mor})$, each $g \in G(T)$ acts on any group-scheme
   homomorphism $\Phi \in \mathrm{Hom}(H_T, G_T)$ by pulling back $g$ along $f : U \to T$ and
   conjugating $\Phi_{U, f}$ by $\mathrm{res}_G(f)(g) \in G(U)$. This preserves naturality,
   defines a left action of $G(T)$ on $\mathrm{Hom}(H_T, G_T)$, and is functorial in $T$
   (equivariant under pullback along $v : T' \to T$).
3. Over any $T$, 2-morphisms $\eta : \Phi_1 \Rightarrow \Phi_2$ in the prestack
   $\mathrm{Mor}(BH_T, BG_T)$ are in canonical, composition-preserving bijection (via Yoneda
   evaluation at $\mathrm{id}_T$) with morphisms $\{g \in G(T) \mid g \cdot \Phi_1 = \Phi_2\}$
   in the quotient prestack $[\mathrm{Hom}(H_T, G_T)/G(T)]$.
-/

namespace OMA.S_mo_487506

/-- Conjugation of a group homomorphism `φ : H →* G` by `g : G`: `h ↦ g * φ h * g⁻¹`. -/
def conjHom {H G : Type*} [Group H] [Group G] (g : G) (φ : H →* G) : H →* G where
  toFun h := g * φ h * g⁻¹
  map_one' := by rw [map_one, mul_one, mul_inv_cancel]
  map_mul' a b := by
    rw [map_mul, mul_assoc (g * φ a) g⁻¹, mul_assoc g (φ b) g⁻¹, ← mul_assoc g⁻¹ g,
      inv_mul_cancel, one_mul, ← mul_assoc, ← mul_assoc]

/-- Naturality condition for a 2-morphism `η : BH → BG` with single component `g : G`. -/
def isNatIsoBH {H G : Type*} [Group H] [Group G] (φ₁ φ₂ : H →* G) (g : G) : Prop :=
  ∀ h : H, g * φ₁ h = φ₂ h * g

/-- Naturality of a morphism `Φ : H_T → G_T` of group-valued functors on the slice over `T`. -/
def isPresheafHom {Obj : Type*} {Mor : Obj → Obj → Type*}
    (comp : ∀ a b c : Obj, Mor b c → Mor a b → Mor a c)
    {H G : Obj → Type*} [∀ t, Group (H t)] [∀ t, Group (G t)]
    (resH : ∀ a b : Obj, Mor a b → H b →* H a)
    (resG : ∀ a b : Obj, Mor a b → G b →* G a)
    (T : Obj) (Φ : ∀ (U : Obj), Mor U T → (H U →* G U)) : Prop :=
  ∀ (U V : Obj) (f : Mor U T) (u : Mor V U) (h : H U),
    resG V U u (Φ U f h) = Φ V (comp V U T f u) (resH V U u h)

/-- Conjugation action of `g : G T` on `Φ ∈ Hom(H_T, G_T)` by pulling back `g` along `f : U → T`. -/
def presheafConj {Obj : Type*} {Mor : Obj → Obj → Type*}
    {H G : Obj → Type*} [∀ t, Group (H t)] [∀ t, Group (G t)]
    (resG : ∀ a b : Obj, Mor a b → G b →* G a)
    (T : Obj) (g : G T) (Φ : ∀ (U : Obj), Mor U T → (H U →* G U)) :
    ∀ (U : Obj), Mor U T → (H U →* G U) :=
  fun U f => conjHom (resG U T f g) (Φ U f)

/-- A 2-morphism `η : Φ₁ ⇒ Φ₂` in the prestack `Mor(BH_T, BG_T)` over `T`. -/
def isPrestackMor2 {Obj : Type*} {Mor : Obj → Obj → Type*}
    (comp : ∀ a b c : Obj, Mor b c → Mor a b → Mor a c)
    {H G : Obj → Type*} [∀ t, Group (H t)] [∀ t, Group (G t)]
    (resG : ∀ a b : Obj, Mor a b → G b →* G a)
    (T : Obj) (Φ₁ Φ₂ : ∀ (U : Obj), Mor U T → (H U →* G U))
    (η : ∀ (U : Obj), Mor U T → G U) : Prop :=
  (∀ (U V : Obj) (f : Mor U T) (u : Mor V U), resG V U u (η U f) = η V (comp V U T f u)) ∧
  (∀ (U : Obj) (f : Mor U T), isNatIsoBH (Φ₁ U f) (Φ₂ U f) (η U f))

/-- Restriction (pullback) of `Φ ∈ Hom(H_T, G_T)` along a base morphism `v : T' → T`. -/
def restrictPresheafHom {Obj : Type*} {Mor : Obj → Obj → Type*}
    (comp : ∀ a b c : Obj, Mor b c → Mor a b → Mor a c)
    {H G : Obj → Type*} [∀ t, Group (H t)] [∀ t, Group (G t)]
    {T T' : Obj} (v : Mor T' T) (Φ : ∀ (U : Obj), Mor U T → (H U →* G U)) :
    ∀ (U : Obj), Mor U T' → (H U →* G U) :=
  fun U f => Φ U (comp U T' T v f)

/-- Equivalence of morphism prestacks `Mor(BH, BG) ≃ [Hom(H, G)/G]` at a single fiber and
    functorially over any base category of test schemes. -/
theorem main :
    -- (1) Single-fiber classifying groupoid equivalence Fun(BH, BG) ≅ [Hom(H, G)/G]
    (∀ {H G : Type} [Group H] [Group G],
      (∀ φ : H →* G, conjHom (1 : G) φ = φ) ∧
      (∀ (g₁ g₂ : G) (φ : H →* G), conjHom (g₁ * g₂) φ = conjHom g₁ (conjHom g₂ φ)) ∧
      (∀ (φ₁ φ₂ : H →* G) (g : G), isNatIsoBH φ₁ φ₂ g ↔ conjHom g φ₁ = φ₂) ∧
      (∀ (φ : H →* G), isNatIsoBH φ φ 1) ∧
      (∀ (φ₁ φ₂ φ₃ : H →* G) (g₁ g₂ : G),
        isNatIsoBH φ₁ φ₂ g₁ → isNatIsoBH φ₂ φ₃ g₂ → isNatIsoBH φ₁ φ₃ (g₂ * g₁)) ∧
      (∀ (φ₁ φ₂ : H →* G) (g : G), isNatIsoBH φ₁ φ₂ g → isNatIsoBH φ₂ φ₁ g⁻¹)) ∧
    -- (2) Conjugation action of G(T) on Hom(H_T, G_T), functoriality, and prestack equivalence over T
    (∀ {Obj : Type} {Mor : Obj → Obj → Type}
      (idM : ∀ a : Obj, Mor a a)
      (comp : ∀ a b c : Obj, Mor b c → Mor a b → Mor a c)
      (_id_comp : ∀ (a b : Obj) (f : Mor a b), comp a b b (idM b) f = f)
      {H G : Obj → Type} [∀ t, Group (H t)] [∀ t, Group (G t)]
      (resH : ∀ a b : Obj, Mor a b → H b →* H a)
      (resG : ∀ a b : Obj, Mor a b → G b →* G a)
      (_resG_id : ∀ (a : Obj) (x : G a), resG a a (idM a) x = x)
      (_resG_comp : ∀ (a b c : Obj) (f : Mor b c) (u : Mor a b) (x : G c),
        resG a b u (resG b c f x) = resG a c (comp a b c f u) x),
      -- (2a) G(T) acts on Hom(H_T, G_T) preserving naturality
      (∀ (T : Obj) (g : G T) (Φ : ∀ (U : Obj), Mor U T → (H U →* G U)),
        isPresheafHom comp resH resG T Φ →
        isPresheafHom comp resH resG T (presheafConj resG T g Φ)) ∧
      -- (2b) Left group action laws of G(T) on Hom(H_T, G_T)
      (∀ (T : Obj) (Φ : ∀ (U : Obj), Mor U T → (H U →* G U)),
        presheafConj resG T 1 Φ = Φ) ∧
      (∀ (T : Obj) (g₁ g₂ : G T) (Φ : ∀ (U : Obj), Mor U T → (H U →* G U)),
        presheafConj resG T (g₁ * g₂) Φ = presheafConj resG T g₁ (presheafConj resG T g₂ Φ)) ∧
      -- (2c) Functoriality (group-scheme equivariance) under pullback v : T' → T
      (∀ {T T' : Obj} (v : Mor T' T) (g : G T) (Φ : ∀ (U : Obj), Mor U T → (H U →* G U)),
        restrictPresheafHom comp v (presheafConj resG T g Φ) =
          presheafConj resG T' (resG T' T v g) (restrictPresheafHom comp v Φ)) ∧
      -- (2d) Yoneda bijection between 2-morphisms in Mor(BH_T, BG_T) and [Hom(H_T, G_T)/G(T)]
      (∀ (T : Obj) (Φ₁ Φ₂ : ∀ (U : Obj), Mor U T → (H U →* G U)),
        (∀ g : G T, presheafConj resG T g Φ₁ = Φ₂ →
          isPrestackMor2 comp resG T Φ₁ Φ₂ (fun U f => resG U T f g)) ∧
        (∀ η : ∀ (U : Obj), Mor U T → G U, isPrestackMor2 comp resG T Φ₁ Φ₂ η →
          presheafConj resG T (η T (idM T)) Φ₁ = Φ₂) ∧
        (∀ g : G T, (fun U f => resG U T f g) T (idM T) = g) ∧
        (∀ η : ∀ (U : Obj), Mor U T → G U, isPrestackMor2 comp resG T Φ₁ Φ₂ η →
          ∀ (U : Obj) (f : Mor U T), resG U T f (η T (idM T)) = η U f)) ∧
      -- (2e) Composition compatibility of the Yoneda bijection
      (∀ (T : Obj) (Φ₁ Φ₂ Φ₃ : ∀ (U : Obj), Mor U T → (H U →* G U))
        (η₁ η₂ : ∀ (U : Obj), Mor U T → G U),
        isPrestackMor2 comp resG T Φ₁ Φ₂ η₁ →
        isPrestackMor2 comp resG T Φ₂ Φ₃ η₂ →
        isPrestackMor2 comp resG T Φ₁ Φ₃ (fun U f => η₂ U f * η₁ U f))) := by
  sorry

end OMA.S_mo_487506
