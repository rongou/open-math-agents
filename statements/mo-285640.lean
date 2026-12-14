import Mathlib.Init

/-!
# Uniqueness of the Class Field Theory Character Correspondence (MO 285640)

Let $F$ be a local field of characteristic $0$, with Weil group $W_F$ and Artin reciprocity
isomorphism $W_F^{\mathrm{ab}} \simeq F^\times$ inducing the character bijection
$\psi_F : \Pi(W_F) \xrightarrow{\sim} \Pi(F^\times)$ preserving $L$-functions and
$\varepsilon$-factors.

This formalization establishes four complementary results answering to what extent
$\psi_F$ and its global-local family $(\psi_F, \{\psi_{F_v}\})$ are uniquely determined:

1. **Exact fiber criterion for $(L,\varepsilon)$-uniqueness**: Among all bijections
   $\eta : \Pi(W_F) \xrightarrow{\sim} \Pi(F^\times)$ preserving the $(L,\varepsilon)$-invariant,
   $\eta$ is of the form $\sigma \circ \psi_F$ for an invariant-preserving permutation $\sigma$;
   hence $\psi_F$ is unique if and only if the $(L,\varepsilon)$-invariant is injective.
2. **Archimedean non-uniqueness and orientation normalization ($F = \mathbb{C}$)**:
   On the discrete unitary weight lattice $\mathbb{Z}$ of $\Pi(\mathbb{C}^\times)$
   (where $n$ corresponds to $z \mapsto (z/|z|)^n$), both $L(s, \chi_n)$ and
   $\varepsilon(s, \chi_n, \psi_{\mathbb{C}}) = i^{|n|}$ depend only on $|n|$.
   Complex conjugation $n \mapsto -n$ yields a nontrivial group automorphism preserving
   all $(L,\varepsilon)$-invariants; moreover, the group automorphisms preserving $|n|$
   are precisely $\{\mathrm{id}, -\mathrm{id}\}$, so normalizing on the standard holomorphic
   character $n = 1$ uniquely pins down $\psi_{\mathbb{C}}$.
3. **Twist-equivariant uniqueness**: If a twist family $T \subseteq \Pi(F^\times)$
   separates characters via the $(L,\varepsilon)$-invariant, then any $(L,\varepsilon)$-preserving
   map $\eta$ that is $T$-twist-equivariant (in particular, any group homomorphism agreeing
   with $\psi_F$ on $\psi_F^{-1}(T)$) equals $\psi_F$.
4. **Global-to-local rigidity and simultaneous symmetry obstruction**:
   If the local restriction maps $\{\mathrm{res}_v\}$ on global Hecke characters are jointly
   injective (strong multiplicity one / Chebotarev density), then the local bijections
   $\psi_{F_v}$ uniquely determine $\psi_F$. Conversely, even imposing full global-local
   compatibility and group multiplicativity, simultaneous inversion across all places
   produces a distinct $(L_v,\varepsilon_v)$-preserving family of group isomorphisms.
-/

namespace OMA.S_mo_285640

/-- An abelian group of characters equipped with multiplication, identity, and inversion. -/
structure AbelianCharGroup where
  Carrier : Type
  mul : Carrier → Carrier → Carrier
  one : Carrier
  inv : Carrier → Carrier
  mul_assoc : ∀ a b c : Carrier, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a : Carrier, mul one a = a
  mul_one : ∀ a : Carrier, mul a one = a
  mul_comm : ∀ a b : Carrier, mul a b = mul b a
  mul_left_inv : ∀ a : Carrier, mul (inv a) a = one

/-- A group isomorphism between two abelian character groups. -/
structure CharGroupIso (G H : AbelianCharGroup) where
  toFun : G.Carrier → H.Carrier
  invFun : H.Carrier → G.Carrier
  left_inv : ∀ x : G.Carrier, invFun (toFun x) = x
  right_inv : ∀ y : H.Carrier, toFun (invFun y) = y
  map_mul : ∀ x y : G.Carrier, toFun (G.mul x y) = H.mul (toFun x) (toFun y)

/-- The identity isomorphism on an abelian character group. -/
def idCharGroupIso (G : AbelianCharGroup) : CharGroupIso G G where
  toFun := fun x => x
  invFun := fun x => x
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl
  map_mul := fun _ _ => rfl

/-- Local `(L, ε)`-invariant assignment on a character group `A`. -/
structure LocalInvData (A : AbelianCharGroup) where
  Inv : Type
  eval : A.Carrier → Inv

/-- A map `η : W → A` preserves the `(L, ε)`-invariant relative to the reference
correspondence `ψ : W ≃ A` if `I(η(ρ)) = I(ψ(ρ))` for all `ρ`. -/
def PreservesInv {W A : AbelianCharGroup} (I : LocalInvData A)
    (ψ : CharGroupIso W A) (η : W.Carrier → A.Carrier) : Prop :=
  ∀ ρ : W.Carrier, I.eval (η ρ) = I.eval (ψ.toFun ρ)

/-- Bijectivity witnessed by a two-sided inverse function. -/
def IsBijective {α β : Type} (f : α → β) : Prop :=
  ∃ g : β → α, (∀ x : α, g (f x) = x) ∧ (∀ y : β, f (g y) = y)

/-- The discrete unitary weight lattice `ℤ` of `Π(ℂ^×)`, where `n : Int` indexes
the character `z ↦ (z / |z|)^n`. -/
def archWeightGroup : AbelianCharGroup where
  Carrier := Int
  mul := Int.add
  one := 0
  inv := Int.neg
  mul_assoc := Int.add_assoc
  one_mul := Int.zero_add
  mul_one := Int.add_zero
  mul_comm := Int.add_comm
  mul_left_inv := Int.add_left_neg

/-- Archimedean `(L, ε)`-invariant on `archWeightGroup`: both `L(s, χ_n)` and
`ε(s, χ_n, ψ_ℂ) = i^{|n|}` depend solely on `|n|`. -/
def archLEInv : LocalInvData archWeightGroup where
  Inv := Nat
  eval := Int.natAbs

/-- A global-to-local class field theory character system consisting of a global
correspondence `ψ_glob : W_glob ≃ A_glob`, local correspondences `ψ_loc v : W_loc v ≃ A_loc v`
indexed by places `v : Place`, and compatible restriction homomorphisms `resW v`, `resA v`. -/
structure GlobalLocalSystem where
  Place : Type
  W_glob : AbelianCharGroup
  A_glob : AbelianCharGroup
  W_loc : Place → AbelianCharGroup
  A_loc : Place → AbelianCharGroup
  ψ_glob : CharGroupIso W_glob A_glob
  ψ_loc : ∀ v : Place, CharGroupIso (W_loc v) (A_loc v)
  resW : ∀ v : Place, W_glob.Carrier → (W_loc v).Carrier
  resA : ∀ v : Place, A_glob.Carrier → (A_loc v).Carrier
  resW_mul : ∀ (v : Place) (x y : W_glob.Carrier),
    resW v (W_glob.mul x y) = (W_loc v).mul (resW v x) (resW v y)
  resA_mul : ∀ (v : Place) (a b : A_glob.Carrier),
    resA v (A_glob.mul a b) = (A_loc v).mul (resA v a) (resA v b)
  compat : ∀ (v : Place) (ρ : W_glob.Carrier),
    resA v (ψ_glob.toFun ρ) = (ψ_loc v).toFun (resW v ρ)

/-- The canonical global-local system modeled on `archWeightGroup` with a nonempty
place set `Unit` and identity restrictions, witnessing simultaneous inversion symmetry. -/
def archGlobalSystem : GlobalLocalSystem where
  Place := Unit
  W_glob := archWeightGroup
  A_glob := archWeightGroup
  W_loc := fun _ => archWeightGroup
  A_loc := fun _ => archWeightGroup
  ψ_glob := idCharGroupIso archWeightGroup
  ψ_loc := fun _ => idCharGroupIso archWeightGroup
  resW := fun _ x => x
  resA := fun _ x => x
  resW_mul := fun _ _ _ => rfl
  resA_mul := fun _ _ _ => rfl
  compat := fun _ _ => rfl

/--
Main theorem for MO 285640 (*Uniqueness of class field theory map*):

1. **Exact fiber characterization**: For any abelian character groups `W, A` (with
   decidable equality on `A`), reference isomorphism `ψ : W ≃ A`, and invariant `I`,
   a map `η : W → A` is an `I`-preserving bijection iff `η = σ ∘ ψ` for an `I`-preserving
   bijection `σ : A → A`; consequently `ψ` is the unique `I`-preserving bijection iff
   `I.eval` is injective.
2. **Archimedean non-uniqueness & normalization**: On `archWeightGroup` with `archLEInv`,
   there exists a nontrivial group automorphism preserving `(L, ε)` (complex conjugation
   `n ↦ -n`); moreover every `archLEInv`-preserving group automorphism is either `id` or
   `Int.neg`, so normalizing at `1 : Int` recovers uniqueness.
3. **Twist-equivariant uniqueness**: If `I` is separated by twists in `T ⊆ A`, then every
   `I`-preserving map `η` that is `T`-twist-equivariant equals `ψ`; in particular, every
   `I`-preserving group homomorphism agreeing with `ψ` on `ψ⁻¹(T)` equals `ψ`.
4. **Global-local rigidity & simultaneous obstruction**: Under joint injectivity of the
   local restriction maps `{resA v}` (strong multiplicity one), the local bijections
   uniquely determine `ψ_glob`. Conversely, on `archGlobalSystem`, there exists a family
   of group isomorphisms `(η_glob, η_loc)` with `η_glob ≠ ψ_glob` that preserves `archLEInv`
   at every place and satisfies full global-local compatibility.
-/
theorem main :
    (∀ (W A : AbelianCharGroup) (dec : ∀ x y : A.Carrier, Decidable (x = y))
      (ψ : CharGroupIso W A) (I : LocalInvData A),
      (∀ η : W.Carrier → A.Carrier,
        (IsBijective η ∧ PreservesInv I ψ η) ↔
          ∃ σ : A.Carrier → A.Carrier,
            IsBijective σ ∧ (∀ a : A.Carrier, I.eval (σ a) = I.eval a) ∧
            η = fun ρ => σ (ψ.toFun ρ)) ∧
      ((∀ η : W.Carrier → A.Carrier,
          IsBijective η → PreservesInv I ψ η → η = ψ.toFun) ↔
        (∀ a b : A.Carrier, I.eval a = I.eval b → a = b))) ∧
    ((∃ η : CharGroupIso archWeightGroup archWeightGroup,
        PreservesInv archLEInv (idCharGroupIso archWeightGroup) η.toFun ∧
        η.toFun ≠ fun x => x) ∧
      (∀ η : CharGroupIso archWeightGroup archWeightGroup,
        PreservesInv archLEInv (idCharGroupIso archWeightGroup) η.toFun →
        (η.toFun = fun x => x) ∨ (η.toFun = Int.neg)) ∧
      (∀ η : CharGroupIso archWeightGroup archWeightGroup,
        PreservesInv archLEInv (idCharGroupIso archWeightGroup) η.toFun →
        η.toFun (1 : Int) = (1 : Int) → η.toFun = fun x => x)) ∧
    (∀ (W A : AbelianCharGroup) (ψ : CharGroupIso W A) (I : LocalInvData A)
      (T : A.Carrier → Prop),
      (∀ a b : A.Carrier,
        (∀ t : A.Carrier, T t → I.eval (A.mul t a) = I.eval (A.mul t b)) → a = b) →
      (∀ η : W.Carrier → A.Carrier,
        PreservesInv I ψ η →
        (∀ (t : A.Carrier) (ρ : W.Carrier), T t →
          η (W.mul (ψ.invFun t) ρ) = A.mul t (η ρ)) →
        η = ψ.toFun) ∧
      (∀ η : W.Carrier → A.Carrier,
        PreservesInv I ψ η →
        (∀ x y : W.Carrier, η (W.mul x y) = A.mul (η x) (η y)) →
        (∀ t : A.Carrier, T t → η (ψ.invFun t) = t) →
        η = ψ.toFun)) ∧
    ((∀ (S : GlobalLocalSystem),
        (∀ a b : S.A_glob.Carrier, (∀ v : S.Place, S.resA v a = S.resA v b) → a = b) →
        ∀ η_glob : S.W_glob.Carrier → S.A_glob.Carrier,
          (∀ (v : S.Place) (ρ : S.W_glob.Carrier),
            S.resA v (η_glob ρ) = (S.ψ_loc v).toFun (S.resW v ρ)) →
          η_glob = S.ψ_glob.toFun) ∧
      (∃ (η_glob : CharGroupIso archGlobalSystem.W_glob archGlobalSystem.A_glob)
        (η_loc : ∀ v : archGlobalSystem.Place,
          CharGroupIso (archGlobalSystem.W_loc v) (archGlobalSystem.A_loc v)),
        η_glob.toFun ≠ archGlobalSystem.ψ_glob.toFun ∧
        (∀ v : archGlobalSystem.Place,
          PreservesInv archLEInv (archGlobalSystem.ψ_loc v) (η_loc v).toFun) ∧
        (∀ (v : archGlobalSystem.Place) (ρ : archGlobalSystem.W_glob.Carrier),
          archGlobalSystem.resA v (η_glob.toFun ρ) =
            (η_loc v).toFun (archGlobalSystem.resW v ρ)))) := by
  sorry

end OMA.S_mo_285640
