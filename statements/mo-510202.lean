import Mathlib.Algebra.Group.Defs

/-!
# The right adjoint of `Mod_{End_C(1)}(V) → C` and identification of `F ≅ F'`, `G ≅ G'`

Formalization of `mo-510202`: for `C ∈ CAlg(Pr^L)_{V/}` and the counit functor
`F : Mod_{End_C(1)}(V) → C` (versus the enriched Yoneda extension
`F' : P_V(BEnd_C(1)) ≃ LMod_{End_C(1)}(V) → C`), we answer Questions 1, 2, 3
and the presheaf Remark constructively from first principles:

1. **Question 1 (Explicit right adjoint `G(c) = Hom_C(1, c)` as an `End_C(1)`-module)**:
   when `End_C(1)` is commutative (as for `C ∈ CAlg(Pr^L)_{V/}`), precomposition
   `a · h := h ∘ a` equips each `Hom_C(1, c)` with a left `End_C(1)`-module
   structure, postcomposition makes `G : C → LMod_{End_C(1)}` a functor, and
   evaluation at `id_1` identifies `Hom_{LMod}(End_C(1), M) ≃ M` while
   transporting precomposition by right multiplication `ρ_a` to the module
   action `a · (-)`.
2. **Question 2 (Rigorous identification of the module structure on `G'(c)`)**:
   for any right adjoint candidate `(G'(c), actG)` equipped with a natural
   adjunction bijection `Hom_{LMod}(End_C(1), G'(c)) ≃ Hom_C(1, c)` commuting
   with `ρ_a`, the induced underlying bijection `G'(c) ≃ Hom_C(1, c)` is
   automatically an isomorphism of left `End_C(1)`-modules with the
   precomposition action `a · h = h ∘ a`.
3. **Question 3 (Uniqueness `G ≅ G'` and `F ≅ F'` via Yoneda)**:
   any two such right adjoint candidates at `c` are isomorphic as
   `End_C(1)`-modules (`G(c) ≅ G'(c)`), and any two objects `x₁, x₂ ∈ C`
   (such as `F(M)` and `F'(M)`) with naturally isomorphic corepresentable
   functors `Hom_C(x₁, -) ≃ Hom_C(x₂, -)` are canonically isomorphic in `C`.
4. **Remark (Presheaf case `C = P(C₀)`)**:
   restricting any presheaf `P` along `BEnd(1) ↪ C₀` produces a left
   `End(1)`-module on `P(1)`, and for a representable presheaf `y(c₀) = Hom(-, c₀)`
   any presheaf natural transformation `y(c₀) → P` restricts at `1` to a left
   `End(1)`-module homomorphism `(Hom(1, c₀), homAct) → P(1)`.
-/

namespace OMA.S_mo_510202

/-- Category axioms for a morphism family `Hom` with identities `cid` and
composition `ccomp g f` representing `g ∘ f`. -/
def IsCategory {Ob : Type} (Hom : Ob → Ob → Type)
    (cid : ∀ x : Ob, Hom x x)
    (ccomp : ∀ {x y z : Ob}, Hom y z → Hom x y → Hom x z) : Prop :=
  (∀ {x y : Ob} (f : Hom x y), ccomp (cid y) f = f) ∧
  (∀ {x y : Ob} (f : Hom x y), ccomp f (cid x) = f) ∧
  (∀ {w x y z : Ob} (h : Hom y z) (g : Hom x y) (f : Hom w x),
    ccomp (ccomp h g) f = ccomp h (ccomp g f))

/-- Left `End_C(u)`-module axioms for an action `act : Hom u u → M → M`. -/
def IsEndModule {Ob : Type} (Hom : Ob → Ob → Type)
    (cid : ∀ x : Ob, Hom x x)
    (ccomp : ∀ {x y z : Ob}, Hom y z → Hom x y → Hom x z)
    (u : Ob) {M : Type} (act : Hom u u → M → M) : Prop :=
  (∀ m : M, act (cid u) m = m) ∧
  (∀ (a b : Hom u u) (m : M), act (ccomp a b) m = act a (act b m))

/-- Equivariance condition for a left `A`-module homomorphism. -/
def IsEndModHom {A M N : Type} (actM : A → M → M) (actN : A → N → N)
    (f : M → N) : Prop :=
  ∀ (a : A) (m : M), f (actM a m) = actN a (f m)

/-- Precomposition action `a · h := h ∘ a` of `End_C(u)` on `Hom u c`. -/
def homAct {Ob : Type} (Hom : Ob → Ob → Type)
    (ccomp : ∀ {x y z : Ob}, Hom y z → Hom x y → Hom x z)
    (u c : Ob) (a : Hom u u) (h : Hom u c) : Hom u c :=
  ccomp h a

/-- Right multiplication `ρ_a(x) := x ∘ a` on the free rank-1 module `End_C(u)`. -/
def rightMul {Ob : Type} (Hom : Ob → Ob → Type)
    (ccomp : ∀ {x y z : Ob}, Hom y z → Hom x y → Hom x z)
    (u : Ob) (a x : Hom u u) : Hom u u :=
  ccomp x a

/-- Adjunction bijection `Hom_{LMod}(End_C(u), Gc) ≃ Hom_C(u, c)` at an object `c`,
natural with respect to right multiplication `ρ_a` on `End_C(u)`. -/
def IsRightAdjointAt {Ob : Type} (Hom : Ob → Ob → Type)
    (ccomp : ∀ {x y z : Ob}, Hom y z → Hom x y → Hom x z)
    (u c : Ob) {Gc : Type} (actG : Hom u u → Gc → Gc)
    (toHom : { φ : Hom u u → Gc // IsEndModHom (fun a b => ccomp a b) actG φ } → Hom u c)
    (ofHom : Hom u c → { φ : Hom u u → Gc // IsEndModHom (fun a b => ccomp a b) actG φ }) :
    Prop :=
  (∀ φ, ofHom (toHom φ) = φ) ∧
  (∀ h : Hom u c, toHom (ofHom h) = h) ∧
  (∀ (φ : { φ : Hom u u → Gc // IsEndModHom (fun a b => ccomp a b) actG φ })
     (a : Hom u u)
     (hφa : IsEndModHom (fun r x => ccomp r x) actG (fun x => φ.1 (rightMul Hom ccomp u a x))),
     toHom ⟨fun x => φ.1 (rightMul Hom ccomp u a x), hφa⟩ = ccomp (toHom φ) a)

/-- Contravariant presheaf axioms for `P : Ob → Type` with pullback `Pmap`. -/
def IsPresheaf {Ob : Type} (Hom : Ob → Ob → Type)
    (cid : ∀ x : Ob, Hom x x)
    (ccomp : ∀ {x y z : Ob}, Hom y z → Hom x y → Hom x z)
    (P : Ob → Type) (Pmap : ∀ {x y : Ob}, Hom x y → P y → P x) : Prop :=
  (∀ (x : Ob) (s : P x), Pmap (cid x) s = s) ∧
  (∀ {x y z : Ob} (g : Hom y z) (f : Hom x y) (s : P z),
    Pmap (ccomp g f) s = Pmap f (Pmap g s))

theorem main :
    -- Part 1 (Question 1): Explicit left End_C(1)-module structure on Hom_C(1, c),
    -- functoriality of G, and free rank-1 module evaluation isomorphism.
    (∀ {Ob : Type} (Hom : Ob → Ob → Type)
      (cid : ∀ x : Ob, Hom x x)
      (ccomp : ∀ {x y z : Ob}, Hom y z → Hom x y → Hom x z)
      (u : Ob),
      IsCategory Hom cid ccomp →
      (∀ a b : Hom u u, ccomp a b = ccomp b a) →
      (∀ c : Ob, IsEndModule Hom cid ccomp u (homAct Hom ccomp u c)) ∧
      (∀ {c1 c2 : Ob} (f : Hom c1 c2),
        IsEndModHom (homAct Hom ccomp u c1) (homAct Hom ccomp u c2)
          (fun h => ccomp f h)) ∧
      (∀ {M : Type} (actM : Hom u u → M → M),
        IsEndModule Hom cid ccomp u actM →
        (∀ m : M, IsEndModHom (fun a b => ccomp a b) actM (fun a => actM a m)) ∧
        (∀ φ : Hom u u → M,
          IsEndModHom (fun a b => ccomp a b) actM φ →
          (∀ a : Hom u u, actM a (φ (cid u)) = φ a) ∧
          (∀ a : Hom u u, φ (rightMul Hom ccomp u a (cid u)) = actM a (φ (cid u)))))) ∧
    -- Part 2 (Question 2): Rigorous identification of any right adjoint G'(c) as a
    -- left End_C(1)-module isomorphic to (Hom_C(1, c), homAct).
    (∀ {Ob : Type} (Hom : Ob → Ob → Type)
      (cid : ∀ x : Ob, Hom x x)
      (ccomp : ∀ {x y z : Ob}, Hom y z → Hom x y → Hom x z)
      (u c : Ob) {Gc : Type} (actG : Hom u u → Gc → Gc)
      (toHom : { φ : Hom u u → Gc // IsEndModHom (fun a b => ccomp a b) actG φ } → Hom u c)
      (ofHom : Hom u c → { φ : Hom u u → Gc // IsEndModHom (fun a b => ccomp a b) actG φ }),
      IsCategory Hom cid ccomp →
      IsEndModule Hom cid ccomp u actG →
      IsRightAdjointAt Hom ccomp u c actG toHom ofHom →
      ∃ (psi : Gc → Hom u c) (psiInv : Hom u c → Gc),
        (∀ g : Gc, psiInv (psi g) = g) ∧
        (∀ h : Hom u c, psi (psiInv h) = h) ∧
        IsEndModHom actG (homAct Hom ccomp u c) psi ∧
        IsEndModHom (homAct Hom ccomp u c) actG psiInv) ∧
    -- Part 3 (Question 3): Uniqueness G(c) ≅ G'(c) as End_C(1)-modules and
    -- Yoneda uniqueness F(M) ≅ F'(M) from naturally isomorphic corepresentables.
    (∀ {Ob : Type} (Hom : Ob → Ob → Type)
      (cid : ∀ x : Ob, Hom x x)
      (ccomp : ∀ {x y z : Ob}, Hom y z → Hom x y → Hom x z)
      (u c : Ob) {G1 G2 : Type}
      (act1 : Hom u u → G1 → G1) (act2 : Hom u u → G2 → G2)
      (to1 : { φ : Hom u u → G1 // IsEndModHom (fun a b => ccomp a b) act1 φ } → Hom u c)
      (of1 : Hom u c → { φ : Hom u u → G1 // IsEndModHom (fun a b => ccomp a b) act1 φ })
      (to2 : { φ : Hom u u → G2 // IsEndModHom (fun a b => ccomp a b) act2 φ } → Hom u c)
      (of2 : Hom u c → { φ : Hom u u → G2 // IsEndModHom (fun a b => ccomp a b) act2 φ }),
      IsCategory Hom cid ccomp →
      IsEndModule Hom cid ccomp u act1 →
      IsEndModule Hom cid ccomp u act2 →
      IsRightAdjointAt Hom ccomp u c act1 to1 of1 →
      IsRightAdjointAt Hom ccomp u c act2 to2 of2 →
      ∃ (iso : G1 → G2) (isoInv : G2 → G1),
        (∀ g : G1, isoInv (iso g) = g) ∧
        (∀ g : G2, iso (isoInv g) = g) ∧
        IsEndModHom act1 act2 iso ∧
        IsEndModHom act2 act1 isoInv) ∧
    (∀ {Ob : Type} (Hom : Ob → Ob → Type)
      (cid : ∀ x : Ob, Hom x x)
      (ccomp : ∀ {x y z : Ob}, Hom y z → Hom x y → Hom x z)
      (x1 x2 : Ob)
      (e : ∀ c : Ob, Hom x1 c → Hom x2 c)
      (eInv : ∀ c : Ob, Hom x2 c → Hom x1 c),
      IsCategory Hom cid ccomp →
      (∀ (c : Ob) (h : Hom x1 c), eInv c (e c h) = h) →
      (∀ (c : Ob) (h : Hom x2 c), e c (eInv c h) = h) →
      (∀ {c1 c2 : Ob} (f : Hom c1 c2) (h : Hom x1 c1), e c2 (ccomp f h) = ccomp f (e c1 h)) →
      (∀ {c1 c2 : Ob} (f : Hom c1 c2) (h : Hom x2 c1), eInv c2 (ccomp f h) = ccomp f (eInv c1 h)) →
      ∃ (iso : Hom x1 x2) (isoInv : Hom x2 x1),
        ccomp isoInv iso = cid x1 ∧ ccomp iso isoInv = cid x2) ∧
    -- Part 4 (Remark): Restriction of presheaves along BEnd(1) ↪ C₀ yields a left
    -- End(1)-module, and natural transformations y(c₀) → P restrict to End(1)-module homs.
    (∀ {Ob : Type} (Hom : Ob → Ob → Type)
      (cid : ∀ x : Ob, Hom x x)
      (ccomp : ∀ {x y z : Ob}, Hom y z → Hom x y → Hom x z)
      (u : Ob),
      IsCategory Hom cid ccomp →
      (∀ a b : Hom u u, ccomp a b = ccomp b a) →
      (∀ (P : Ob → Type) (Pmap : ∀ {x y : Ob}, Hom x y → P y → P x),
        IsPresheaf Hom cid ccomp P Pmap →
        IsEndModule Hom cid ccomp u (fun a s => Pmap a s)) ∧
      (∀ c0 : Ob,
        IsPresheaf Hom cid ccomp (fun x => Hom x c0) (fun f h => ccomp h f) ∧
        ∀ (P : Ob → Type) (Pmap : ∀ {x y : Ob}, Hom x y → P y → P x)
          (eta : ∀ x : Ob, Hom x c0 → P x),
          (∀ {x y : Ob} (f : Hom x y) (h : Hom y c0), eta x (ccomp h f) = Pmap f (eta y h)) →
          IsEndModHom (homAct Hom ccomp u c0) (fun a s => Pmap a s) (eta u))) := by
  sorry

end OMA.S_mo_510202
