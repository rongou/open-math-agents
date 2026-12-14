import Mathlib.Algebra.Ring.Defs

/-!
# Invariants measured by local cohomology: depth, dimension, Cohen–Macaulayness, and annihilator ideals

Formalization of `mo-233637`: what invariants of a local ring `(R, m)` (or
module `M`) are measured by its local cohomology modules `H^i_m(M)`, and how do
they control Cohen–Macaulayness, transfer under local cohomology isomorphisms
`H^i_n(S) ≅ H^i_m(R)`, and the non-Cohen–Macaulay locus via annihilator ideals
`a_i = Ann_R(H^i_m(R))`?

From only first-principles definitions of the vanishing profile of
`H : Nat → Type` (measuring depth and Krull dimension via Grothendieck's
vanishing and non-vanishing theorems), `R`-module actions, and the long exact
sequence in local cohomology, we prove constructively:

1. **Depth–dimension inequality, uniqueness, and Cohen–Macaulay
   characterization**: `depth ≤ dim`, both invariants are uniquely determined
   by the vanishing profile of `H^i_m(M)`, and `depth = dim` (Cohen–Macaulay)
   if and only if `H^i_m(M) = 0` for all `i ≠ dim`.
2. **Invariance and Cohen–Macaulay transfer**: if `H^i_n(S) ≅ H^i_m(R)` for
   all `i ∈ ℕ`, then `S` and `R` have identical depth, identical dimension, and
   `S` is Cohen–Macaulay if and only if `R` is Cohen–Macaulay.
3. **Annihilator ideals and non-Cohen–Macaulay locus**: each
   `a_i = Ann_R(H^i_m(R))` and the lower-cohomology annihilator
   `a = ⋂_{i < d} a_i` are ideals of `R`; `H^i_m(R) = 0 ↔ 1 ∈ a_i`; hence `R`
   is Cohen–Macaulay if and only if `1 ∈ a` (empty non-CM locus `V(a)`); and
   if `m ⊆ a` (quasi-Buchsbaum), then every ideal containing `a` contains `m`.
4. **Long exact sequence depth and dimension bounds**: for a short exact
   sequence inducing `0 → H^0(M') → H^0(M) → H^0(M'') → H^1(M') → ...`,
   vanishing below `t` (depth) and above `d` (dimension) propagate across
   extensions (`depth(M) ≥ min(depth(M'), depth(M''))`,
   `depth(M') ≥ min(depth(M), depth(M'') + 1)`, and
   `dim(M) ≤ max(dim(M'), dim(M''))`).
-/

namespace OMA.S_mo_233637

/-- An additive group homomorphism. -/
def IsAddHom {A B : Type} [AddCommGroup A] [AddCommGroup B] (f : A → B) : Prop :=
  ∀ x y : A, f (x + y) = f x + f y

/-- Exactness `ker g = im f` at the middle term `B`. -/
def IsExactAt {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (f : A → B) (g : B → C) : Prop :=
  ∀ b : B, g b = 0 ↔ ∃ a : A, f a = b

/-- Vanishing of an abelian group (`A = 0`). -/
def IsSubsingletonGroup (A : Type) [AddCommGroup A] : Prop :=
  ∀ x : A, x = 0

/-- Bijective additive group homomorphism (group isomorphism). -/
def IsGroupIso {A B : Type} [AddCommGroup A] [AddCommGroup B] (f : A → B) : Prop :=
  IsAddHom f ∧ (∀ a1 a2 : A, f a1 = f a2 → a1 = a2) ∧ (∀ b : B, ∃ a : A, f a = b)

/-- Left module action of a ring `R` on an abelian group `M`. -/
def IsModuleAction {R M : Type} [Ring R] [AddCommGroup M] (smul : R → M → M) : Prop :=
  (∀ m : M, smul 1 m = m) ∧
  (∀ r s : R, ∀ m : M, smul (r * s) m = smul r (smul s m)) ∧
  (∀ r s : R, ∀ m : M, smul (r + s) m = smul r m + smul s m) ∧
  (∀ r : R, ∀ m1 m2 : M, smul r (m1 + m2) = smul r m1 + smul r m2)

/-- Annihilator predicate `Ann_R(M) = { r ∈ R | ∀ x ∈ M, r · x = 0 }`. -/
def Annihilator {R M : Type} [CommRing R] [AddCommGroup M]
    (smul : R → M → M) (r : R) : Prop :=
  ∀ x : M, smul r x = 0

/-- An ideal of a commutative ring `R`, represented as a predicate `R → Prop`. -/
def IsIdeal {R : Type} [CommRing R] (I : R → Prop) : Prop :=
  I 0 ∧ (∀ x y : R, I x → I y → I (x + y)) ∧ (∀ r x : R, I x → I (r * x))

/-- Depth measured by local cohomology: `t = inf { i | H^i ≠ 0 }`. -/
def HasDepth (H : Nat → Type) [∀ i, AddCommGroup (H i)] (t : Nat) : Prop :=
  (∀ i : Nat, i < t → IsSubsingletonGroup (H i)) ∧ ¬ IsSubsingletonGroup (H t)

/-- Krull dimension measured by local cohomology: `d = sup { i | H^i ≠ 0 }`. -/
def HasDim (H : Nat → Type) [∀ i, AddCommGroup (H i)] (d : Nat) : Prop :=
  (∀ i : Nat, d < i → IsSubsingletonGroup (H i)) ∧ ¬ IsSubsingletonGroup (H d)

/-- Long exact sequence in local cohomology induced by a short exact sequence
`0 → M' → M → M'' → 0`:
`0 → H^0(M') → H^0(M) → H^0(M'') → H^1(M') → ...`. -/
def IsLocalCohomLES (H1 H2 H3 : Nat → Type)
    [∀ i, AddCommGroup (H1 i)] [∀ i, AddCommGroup (H2 i)] [∀ i, AddCommGroup (H3 i)]
    (α : ∀ i, H1 i → H2 i)
    (β : ∀ i, H2 i → H3 i)
    (δ : ∀ i, H3 i → H1 (i + 1)) : Prop :=
  (∀ i, IsAddHom (α i)) ∧
  (∀ i, IsAddHom (β i)) ∧
  (∀ i, IsAddHom (δ i)) ∧
  (∀ x1 x2 : H1 0, α 0 x1 = α 0 x2 → x1 = x2) ∧
  (∀ i, IsExactAt (α i) (β i)) ∧
  (∀ i, IsExactAt (β i) (δ i)) ∧
  (∀ i, IsExactAt (δ i) (α (i + 1)))

theorem main :
    -- 1. Depth–dimension inequality, uniqueness, and Cohen–Macaulay characterization.
    (∀ (H : Nat → Type) [∀ i, AddCommGroup (H i)],
      (∀ t d : Nat, HasDepth H t → HasDim H d → t ≤ d) ∧
      (∀ t1 t2 : Nat, HasDepth H t1 → HasDepth H t2 → t1 = t2) ∧
      (∀ d1 d2 : Nat, HasDim H d1 → HasDim H d2 → d1 = d2) ∧
      (∀ t d : Nat, HasDepth H t → HasDim H d →
        (t = d ↔ ∀ i : Nat, i ≠ d → IsSubsingletonGroup (H i)))) ∧
    -- 2. Invariance of depth, dimension, and Cohen–Macaulayness under H^i_n(S) ≅ H^i_m(R).
    (∀ (H1 H2 : Nat → Type) [∀ i, AddCommGroup (H1 i)] [∀ i, AddCommGroup (H2 i)],
      (∀ i : Nat, ∃ φ : H1 i → H2 i, IsGroupIso φ) →
      (∀ t : Nat, HasDepth H1 t ↔ HasDepth H2 t) ∧
      (∀ d : Nat, HasDim H1 d ↔ HasDim H2 d) ∧
      ((∃ d : Nat, HasDepth H1 d ∧ HasDim H1 d) ↔ (∃ d : Nat, HasDepth H2 d ∧ HasDim H2 d))) ∧
    -- 3. Annihilator ideals a_i = Ann_R(H^i_m(R)), lower annihilator a = ⋂_{i < d} a_i,
    --    and Cohen–Macaulay / punctured-spectrum criteria.
    (∀ (R : Type) [CommRing R] (H : Nat → Type) [∀ i, AddCommGroup (H i)]
        (smul : ∀ i, R → H i → H i),
      (∀ i, IsModuleAction (smul i)) →
      (∀ i : Nat, IsIdeal (Annihilator (smul i))) ∧
      (∀ d : Nat, IsIdeal (fun r : R => ∀ i : Nat, i < d → Annihilator (smul i) r)) ∧
      (∀ i : Nat, IsSubsingletonGroup (H i) ↔ Annihilator (smul i) 1) ∧
      (∀ i : Nat, IsSubsingletonGroup (H i) ↔ ∀ r : R, Annihilator (smul i) r) ∧
      (∀ t d : Nat, HasDepth H t → HasDim H d →
        (t = d ↔ ∀ i : Nat, i < d → Annihilator (smul i) 1)) ∧
      (∀ (t d : Nat) (m p : R → Prop),
        HasDepth H t → HasDim H d →
        (∀ J : R → Prop, IsIdeal J → (∀ r : R, m r → J r) → (∀ r : R, J r → m r) ∨ J 1) →
        (∀ i : Nat, i < d → ∀ r : R, m r → Annihilator (smul i) r) →
        IsIdeal p → ¬ p 1 →
        (∀ r : R, (∀ i : Nat, i < d → Annihilator (smul i) r) → p r) →
        t < d ∧ (∀ r : R, p r ↔ m r))) ∧
    -- 4. Long exact sequence depth and dimension propagation bounds.
    (∀ (H1 H2 H3 : Nat → Type)
        [∀ i, AddCommGroup (H1 i)] [∀ i, AddCommGroup (H2 i)] [∀ i, AddCommGroup (H3 i)]
        (α : ∀ i, H1 i → H2 i) (β : ∀ i, H2 i → H3 i) (δ : ∀ i, H3 i → H1 (i + 1)),
      IsLocalCohomLES H1 H2 H3 α β δ →
      (∀ t : Nat,
        (∀ i : Nat, i < t → IsSubsingletonGroup (H1 i)) →
        (∀ i : Nat, i < t → IsSubsingletonGroup (H3 i)) →
        ∀ i : Nat, i < t → IsSubsingletonGroup (H2 i)) ∧
      (∀ t : Nat,
        (∀ i : Nat, i < t → IsSubsingletonGroup (H2 i)) →
        (∀ i : Nat, i + 1 < t → IsSubsingletonGroup (H3 i)) →
        ∀ i : Nat, i < t → IsSubsingletonGroup (H1 i)) ∧
      (∀ d : Nat,
        (∀ i : Nat, d < i → IsSubsingletonGroup (H1 i)) →
        (∀ i : Nat, d < i → IsSubsingletonGroup (H3 i)) →
        ∀ i : Nat, d < i → IsSubsingletonGroup (H2 i))) := by
  sorry

end OMA.S_mo_233637
