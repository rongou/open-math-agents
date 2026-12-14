import Mathlib.Logic.Equiv.Defs
import Mathlib.Order.Zorn

namespace OMA.S_mo_358124

/-!
# Infinite Galois Theory for Schemes (MO 358124)

Formalization of infinite Galois coverings via profinite continuous G-sets
(pro-finite-etale coverings) for the etale fundamental group G = pi_1(X, x-bar):

1. Failure of discrete continuous G-sets: every point stabilizer in a discrete
   continuous G-set is open, whereas the concrete profinite group prod_N (Z/2Z)
   has a non-open closed normal trivial subgroup.
2. Infinite Galois correspondence for pro-finite-etale coverings (ProFinGSet G):
   connectedness is equivalent to transitivity of the G-action; connected
   pointed coverings correspond bijectively up to unique pointed isomorphism
   with closed subgroups H <=_c G; pointed morphisms exist uniquely iff
   H_1 <= H_2; general morphisms biject with H_1-fixed points; finite
   coverings correspond precisely to open subgroups.
3. Automorphism groups and infinite Galois coverings: Aut_G(Y) is isomorphic
   to N_G(H)/H; Y is Galois (connected with transitive Aut_G(Y)-action) iff
   H is closed normal in G, in which case G/H is a profinite group isomorphic
   to Aut_G(Y); the universal pro-etale covering corresponds to {1} with
   Aut_G isomorphic to G.
4. Milne's X_{k^sep} -> X: for any continuous surjective homomorphism
   p : G -> G_k, the pullback of the universal covering of Spec(k) along p
   is an infinite Galois covering of X corresponding to ker(p) <=_c G, with
   automorphism group isomorphic to G_k.
-/

/-- A profinite group: a group equipped with its canonical filter of open normal
    subgroups of finite index, separated and complete for its projective system. -/
structure ProfiniteGrp where
  carrier : Type
  one : carrier
  mul : carrier → carrier → carrier
  inv : carrier → carrier
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  inv_mul_cancel : ∀ a, mul (inv a) a = one
  IsOpenNormal : (carrier → Prop) → Prop
  openNormal_one : ∀ {N}, IsOpenNormal N → N one
  openNormal_mul : ∀ {N}, IsOpenNormal N → ∀ {a b}, N a → N b → N (mul a b)
  openNormal_inv : ∀ {N}, IsOpenNormal N → ∀ {a}, N a → N (inv a)
  openNormal_conj : ∀ {N}, IsOpenNormal N → ∀ g {a}, N a → N (mul (mul g a) (inv g))
  openNormal_finIndex : ∀ {N}, IsOpenNormal N →
    ∃ (n : Nat) (q : carrier → Fin n),
      Function.Surjective q ∧ ∀ a b, q a = q b ↔ N (mul (inv a) b)
  openNormal_univ : IsOpenNormal (fun _ => True)
  openNormal_inter : ∀ {N₁ N₂}, IsOpenNormal N₁ → IsOpenNormal N₂ →
    IsOpenNormal (fun x => N₁ x ∧ N₂ x)
  openNormal_superset : ∀ {N M : carrier → Prop}, IsOpenNormal N →
    (∀ x, N x → M x) →
    M one →
    (∀ {a b}, M a → M b → M (mul a b)) →
    (∀ {a}, M a → M (inv a)) →
    (∀ g {a}, M a → M (mul (mul g a) (inv g))) →
    IsOpenNormal M
  separated : ∀ g, (∀ N, IsOpenNormal N → N g) → g = one
  complete : ∀ (f : (N : carrier → Prop) → IsOpenNormal N → carrier),
    (∀ N₁ (h₁ : IsOpenNormal N₁) N₂ (h₂ : IsOpenNormal N₂),
      (∀ x, N₁ x → N₂ x) → N₂ (mul (inv (f N₁ h₁)) (f N₂ h₂))) →
    ∃ g : carrier, ∀ N (h : IsOpenNormal N), N (mul (inv g) (f N h))

/-- A subgroup of a profinite group. -/
def IsSubgroup (G : ProfiniteGrp) (H : G.carrier → Prop) : Prop :=
  H G.one ∧
  (∀ a b, H a → H b → H (G.mul a b)) ∧
  (∀ a, H a → H (G.inv a))

/-- An open subgroup contains some open normal subgroup. -/
def IsOpenSubgroup (G : ProfiniteGrp) (U : G.carrier → Prop) : Prop :=
  IsSubgroup G U ∧ ∃ N, G.IsOpenNormal N ∧ ∀ x, N x → U x

/-- A closed subgroup equals the intersection of H * N over all open normal N. -/
def IsClosedSubgroup (G : ProfiniteGrp) (H : G.carrier → Prop) : Prop :=
  IsSubgroup G H ∧
  ∀ g, (∀ N, G.IsOpenNormal N → ∃ h, H h ∧ N (G.mul (G.inv g) h)) → H g

/-- A closed normal subgroup of a profinite group. -/
def IsClosedNormalSubgroup (G : ProfiniteGrp) (H : G.carrier → Prop) : Prop :=
  IsClosedSubgroup G H ∧ ∀ g a, H a → H (G.mul (G.mul g a) (G.inv g))

/-- The normalizer N_G(H) of a subgroup H in G. -/
def Normalizer (G : ProfiniteGrp) (H : G.carrier → Prop) (g : G.carrier) : Prop :=
  ∀ h, H h ↔ H (G.mul (G.mul g h) (G.inv g))

/-- A continuous homomorphism of profinite groups. -/
structure ProfiniteGrpHom (G₁ G₂ : ProfiniteGrp) where
  toFun : G₁.carrier → G₂.carrier
  map_mul : ∀ a b, toFun (G₁.mul a b) = G₂.mul (toFun a) (toFun b)
  continuous : ∀ N, G₂.IsOpenNormal N → G₁.IsOpenNormal (fun g => N (toFun g))

/-- A discrete continuous G-set (locally finite etale covering). -/
structure DiscreteGSet (G : ProfiniteGrp) where
  carrier : Type
  act : G.carrier → carrier → carrier
  act_one : ∀ y, act G.one y = y
  act_mul : ∀ g₁ g₂ y, act (G.mul g₁ g₂) y = act g₁ (act g₂ y)
  continuous : ∀ y, ∃ N, G.IsOpenNormal N ∧ ∀ g, N g → act g y = y

/-- A profinite continuous G-set (pro-finite-etale covering of X):
    a left G-set equipped with its canonical filter of G-invariant finite-index
    clopen equivalence relations, separated and complete. -/
structure ProFinGSet (G : ProfiniteGrp) where
  carrier : Type
  act : G.carrier → carrier → carrier
  act_one : ∀ y, act G.one y = y
  act_mul : ∀ g₁ g₂ y, act (G.mul g₁ g₂) y = act g₁ (act g₂ y)
  IsOpenRel : (carrier → carrier → Prop) → Prop
  openRel_refl : ∀ {R}, IsOpenRel R → ∀ y, R y y
  openRel_symm : ∀ {R}, IsOpenRel R → ∀ {y₁ y₂}, R y₁ y₂ → R y₂ y₁
  openRel_trans : ∀ {R}, IsOpenRel R → ∀ {y₁ y₂ y₃}, R y₁ y₂ → R y₂ y₃ → R y₁ y₃
  openRel_equivariant : ∀ {R}, IsOpenRel R → ∀ g {y₁ y₂}, R y₁ y₂ → R (act g y₁) (act g y₂)
  openRel_finQuot : ∀ {R}, IsOpenRel R →
    ∃ (n : Nat) (q : carrier → Fin n),
      Function.Surjective q ∧ ∀ y₁ y₂, q y₁ = q y₂ ↔ R y₁ y₂
  openRel_contAct : ∀ {R}, IsOpenRel R →
    ∃ N, G.IsOpenNormal N ∧ ∀ g y, N g → R (act g y) y
  openRel_univ : IsOpenRel (fun _ _ => True)
  openRel_inter : ∀ {R₁ R₂}, IsOpenRel R₁ → IsOpenRel R₂ →
    IsOpenRel (fun y₁ y₂ => R₁ y₁ y₂ ∧ R₂ y₁ y₂)
  openRel_superset : ∀ {R S : carrier → carrier → Prop}, IsOpenRel R →
    (∀ y₁ y₂, R y₁ y₂ → S y₁ y₂) →
    (∀ y, S y y) →
    (∀ {y₁ y₂}, S y₁ y₂ → S y₂ y₁) →
    (∀ {y₁ y₂ y₃}, S y₁ y₂ → S y₂ y₃ → S y₁ y₃) →
    (∀ g {y₁ y₂}, S y₁ y₂ → S (act g y₁) (act g y₂)) →
    IsOpenRel S
  separated : ∀ y₁ y₂, (∀ R, IsOpenRel R → R y₁ y₂) → y₁ = y₂
  complete : ∀ (f : (R : carrier → carrier → Prop) → IsOpenRel R → carrier),
    (∀ R₁ (h₁ : IsOpenRel R₁) R₂ (h₂ : IsOpenRel R₂),
      (∀ y₁ y₂, R₁ y₁ y₂ → R₂ y₁ y₂) → R₂ (f R₁ h₁) (f R₂ h₂)) →
    ∃ y : carrier, ∀ R (h : IsOpenRel R), R y (f R h)

/-- A continuous G-equivariant map of profinite G-sets. -/
structure ProFinGMap {G : ProfiniteGrp} (Y₁ Y₂ : ProFinGSet G) where
  toFun : Y₁.carrier → Y₂.carrier
  map_act : ∀ g y, toFun (Y₁.act g y) = Y₂.act g (toFun y)
  continuous : ∀ R₂, Y₂.IsOpenRel R₂ →
    Y₁.IsOpenRel (fun y₁ y₁' => R₂ (toFun y₁) (toFun y₁'))

/-- An isomorphism of profinite G-sets. -/
structure ProFinGIso {G : ProfiniteGrp} (Y₁ Y₂ : ProFinGSet G) where
  toFun : ProFinGMap Y₁ Y₂
  invFun : ProFinGMap Y₂ Y₁
  left_inv : ∀ y, invFun.toFun (toFun.toFun y) = y
  right_inv : ∀ y, toFun.toFun (invFun.toFun y) = y

/-- The automorphism group Aut_G(Y) of a profinite G-set Y. -/
abbrev ProFinGAut (G : ProfiniteGrp) (Y : ProFinGSet G) : Type := ProFinGIso Y Y

/-- Composition of morphisms of profinite G-sets. -/
def proFinGMapComp {G : ProfiniteGrp} {Y₁ Y₂ Y₃ : ProFinGSet G}
    (f : ProFinGMap Y₂ Y₃) (h : ProFinGMap Y₁ Y₂) : ProFinGMap Y₁ Y₃ where
  toFun := fun y => f.toFun (h.toFun y)
  map_act := fun g y => (congrArg f.toFun (h.map_act g y)).trans (f.map_act g (h.toFun y))
  continuous := fun R₃ hR₃ => h.continuous _ (f.continuous R₃ hR₃)

/-- Group multiplication on Aut_G(Y) given by composition. -/
def autComp {G : ProfiniteGrp} {Y : ProFinGSet G}
    (f h : ProFinGAut G Y) : ProFinGAut G Y where
  toFun := proFinGMapComp f.toFun h.toFun
  invFun := proFinGMapComp h.invFun f.invFun
  left_inv := fun y =>
    (congrArg h.invFun.toFun (f.left_inv (h.toFun.toFun y))).trans (h.left_inv y)
  right_inv := fun y =>
    (congrArg f.toFun.toFun (h.right_inv (f.invFun.toFun y))).trans (f.right_inv y)

/-- Point stabilizer of y in a profinite G-set Y. -/
def Stab (G : ProfiniteGrp) (Y : ProFinGSet G) (y : Y.carrier) : G.carrier → Prop :=
  fun g => Y.act g y = y

/-- A profinite G-set Y is connected if it is nonempty and every finite quotient Y/R
    has a transitive G-action. -/
def IsConnected {G : ProfiniteGrp} (Y : ProFinGSet G) : Prop :=
  Nonempty Y.carrier ∧ ∀ R, Y.IsOpenRel R → ∀ y₁ y₂, ∃ g, R (Y.act g y₁) y₂

/-- An infinite Galois covering is a connected profinite G-set whose automorphism
    group Aut_G(Y) acts transitively on Y. -/
def IsGaloisCovering (G : ProfiniteGrp) (Y : ProFinGSet G) : Prop :=
  IsConnected Y ∧ ∀ y₁ y₂ : Y.carrier, ∃ φ : ProFinGAut G Y, φ.toFun.toFun y₁ = y₂

/-- Main theorem establishing infinite Galois theory for schemes via pro-finite-etale
    coverings (profinite continuous G-sets) and realizing Milne's X_{k^sep} -> X. -/
theorem main :
    -- Part 1: Failure of discrete G-sets to realize non-open closed subgroups
    (∀ (G : ProfiniteGrp) (D : DiscreteGSet G) (y : D.carrier),
      IsOpenSubgroup G (fun g => D.act g y = y)) ∧
    (∃ (G : ProfiniteGrp) (e : G.carrier ≃ (Nat → Bool)),
      e G.one = (fun _ => false) ∧
      (∀ a b n, e (G.mul a b) n = xor (e a n) (e b n)) ∧
      IsClosedNormalSubgroup G (fun g => g = G.one) ∧
      ¬ IsOpenSubgroup G (fun g => g = G.one) ∧
      (∀ (D : DiscreteGSet G) (y : D.carrier),
        (fun g => D.act g y = y) ≠ (fun g => g = G.one))) ∧
    -- Part 2: Infinite Galois correspondence for pro-finite-etale coverings
    (∀ (G : ProfiniteGrp),
      -- 2a. Connectedness is equivalent to transitivity of the G-action
      (∀ Y : ProFinGSet G,
        IsConnected Y ↔ Nonempty Y.carrier ∧ ∀ y₁ y₂, ∃ g, Y.act g y₁ = y₂) ∧
      -- 2b. Every closed subgroup is realized as the stabilizer of a connected pointed covering
      (∀ H : G.carrier → Prop, IsClosedSubgroup G H →
        ∃ (Y : ProFinGSet G) (y₀ : Y.carrier), IsConnected Y ∧ Stab G Y y₀ = H) ∧
      -- 2c. Every connected pointed covering has a closed stabilizer
      (∀ (Y : ProFinGSet G) (y₀ : Y.carrier),
        IsConnected Y → IsClosedSubgroup G (Stab G Y y₀)) ∧
      -- 2d. Pointed morphisms between connected coverings exist uniquely iff H_1 <= H_2
      (∀ (Y₁ Y₂ : ProFinGSet G) (y₁ : Y₁.carrier) (y₂ : Y₂.carrier),
        IsConnected Y₁ → IsConnected Y₂ →
        ((∃ f : ProFinGMap Y₁ Y₂, f.toFun y₁ = y₂) ↔
          (∀ g, Stab G Y₁ y₁ g → Stab G Y₂ y₂ g)) ∧
        (∀ f₁ f₂ : ProFinGMap Y₁ Y₂,
          f₁.toFun y₁ = y₂ → f₂.toFun y₁ = y₂ → f₁.toFun = f₂.toFun) ∧
        (Stab G Y₁ y₁ = Stab G Y₂ y₂ →
          ∃ φ : ProFinGIso Y₁ Y₂, φ.toFun.toFun y₁ = y₂)) ∧
      -- 2e. General morphisms biject with Stab(y_1)-fixed points of Y_2
      (∀ (Y₁ Y₂ : ProFinGSet G) (y₁ : Y₁.carrier),
        IsConnected Y₁ →
        ∃ e : ProFinGMap Y₁ Y₂ ≃
            { y : Y₂.carrier // ∀ h, Stab G Y₁ y₁ h → Y₂.act h y = y },
          ∀ f, (e f).1 = f.toFun y₁) ∧
      -- 2f. Finite coverings correspond precisely to open subgroups
      (∀ (Y : ProFinGSet G) (y₀ : Y.carrier),
        IsConnected Y →
        ((∃ n : Nat, Nonempty (Y.carrier ≃ Fin n)) ↔
          IsOpenSubgroup G (Stab G Y y₀)))) ∧
    -- Part 3: Automorphism groups, Galois coverings, and universal covering
    (∀ (G : ProfiniteGrp),
      -- 3a. Aut_G(Y) is isomorphic to N_G(H)/H via a surjective homomorphism with kernel H
      (∀ (Y : ProFinGSet G) (y₀ : Y.carrier), IsConnected Y →
        ∃ ψ : { g : G.carrier // Normalizer G (Stab G Y y₀) g } → ProFinGAut G Y,
          Function.Surjective ψ ∧
          (∀ g₁ g₂, ∃ h₁₂ : Normalizer G (Stab G Y y₀) (G.mul g₁.1 g₂.1),
            ψ ⟨G.mul g₁.1 g₂.1, h₁₂⟩ = autComp (ψ g₁) (ψ g₂)) ∧
          (∀ g₁ g₂, ψ g₁ = ψ g₂ ↔ Stab G Y y₀ (G.mul (G.inv g₁.1) g₂.1))) ∧
      -- 3b. Y is a Galois covering iff Stab(y_0) is closed normal in G
      (∀ (Y : ProFinGSet G) (y₀ : Y.carrier), IsConnected Y →
        (IsGaloisCovering G Y ↔ IsClosedNormalSubgroup G (Stab G Y y₀))) ∧
      -- 3c. For closed normal H, G/H is a profinite group isomorphic to Aut_G(Y)
      (∀ (Y : ProFinGSet G) (y₀ : Y.carrier),
        IsGaloisCovering G Y →
        ∃ (Q : ProfiniteGrp) (q : ProfiniteGrpHom G Q) (e : Q.carrier ≃ ProFinGAut G Y),
          Function.Surjective q.toFun ∧
          (∀ g, q.toFun g = Q.one ↔ Stab G Y y₀ g) ∧
          (∀ a b, e (Q.mul a b) = autComp (e a) (e b))) ∧
      -- 3d. Universal pro-etale covering corresponds to {1} with Aut_G isomorphic to G
      (∃ (Y_univ : ProFinGSet G) (y₀ : Y_univ.carrier)
          (e : G.carrier ≃ ProFinGAut G Y_univ),
        IsGaloisCovering G Y_univ ∧
        Stab G Y_univ y₀ = (fun g => g = G.one) ∧
        (∀ a b, e (G.mul a b) = autComp (e a) (e b)))) ∧
    -- Part 4: Milne's X_{k^sep} -> X as an infinite Galois covering with Aut_G isomorphic to G_k
    (∀ (G Gk : ProfiniteGrp) (p : ProfiniteGrpHom G Gk),
      Function.Surjective p.toFun →
      IsClosedNormalSubgroup G (fun g => p.toFun g = Gk.one) ∧
      ∃ (Y_sep : ProFinGSet G) (e_carrier : Y_sep.carrier ≃ Gk.carrier)
        (e_aut : Gk.carrier ≃ ProFinGAut G Y_sep),
        (∀ g y, e_carrier (Y_sep.act g y) = Gk.mul (p.toFun g) (e_carrier y)) ∧
        IsGaloisCovering G Y_sep ∧
        Stab G Y_sep (e_carrier.symm Gk.one) = (fun g => p.toFun g = Gk.one) ∧
        (∀ a b, e_aut (Gk.mul a b) = autComp (e_aut a) (e_aut b))) := by
  sorry

end OMA.S_mo_358124
