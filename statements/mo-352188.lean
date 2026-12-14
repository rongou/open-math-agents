import Mathlib.Algebra.Ring.Defs

/-!
# Artin's "On isolated rational singularities of surfaces" (MO 352188)

In Theorem 4 (p. 133) of M. Artin's *On isolated rational singularities of
surfaces*, given a local normal 2-dimensional ring `(A, 𝔪)` and a resolution
`π : V → Spec A` with fundamental cycle `Z`, Artin proves the surjectivity of
all transition maps
`(*)  H⁰(Z, 𝒪_{(n+1)Z}) → H⁰(Z, 𝒪_{nZ})`
and deduces directly that the canonical map `A / 𝔪ⁿ → H⁰(nZ, 𝒪_{nZ})` is
surjective for every `n ≥ 1` (including `n = 1`, `A / 𝔪 → H⁰(Z, 𝒪_Z)`).

We formalize the exact algebraic mechanism behind Artin's deduction (which
bypasses the OP's obstructed induction on `K_n = ker(𝒪_{(n+1)Z} → 𝒪_{nZ})` via
the Theorem on Formal Functions and inverse-limit surjectivity) together with
the diagram-chase comparison:

1. **Cofinal filtrations have isomorphic inverse limits**:
   If two descending ideal filtrations `(M_n)` and `(I_n)` of a ring `R` are
   cofinal (`∀ n, ∃ k, M_k ⊆ I_n` and `∀ n, ∃ k, I_k ⊆ M_n`, as for `𝔪ⁿ 𝒪_V`
   and `I_Zⁿ`), then `lim← (R / M_n) ≅ lim← (R / I_n)`.
2. **Exact surjectivity criterion for inverse limits (`(*)`)**:
   For any inverse system `(H_n, p_n : H_{n+1} → H_n)_{n ∈ ℕ}`, every
   projection `pr_n : lim← H_k → H_n` is surjective *if and only if* every
   transition map `p_n : H_{n+1} → H_n` is surjective; and we exhibit a
   concrete inverse system where a single non-surjective transition map breaks
   surjectivity of `pr_0`.
3. **Artin's Theorem 4 surjectivity deduction (`A / M_n ↠ H_n`)**:
   Given a ring `A` with a descending ideal filtration `(M_n)` and an inverse
   system `(H_n, p_n)` with compatible maps `φ_n : A → H_n` vanishing on `M_n`
   (matching `𝔪ⁿ 𝒪_V ⊆ I_{nZ}`), whenever the induced completion map
   `φ̂ : lim← (A / M_k) → lim← H_k` is surjective (Theorem on Formal Functions)
   and every transition map `p_n : H_{n+1} → H_n` is surjective (condition `(*)`),
   the induced quotient map `A / M_n → H_n` is **surjective for every `n`**
   (in particular `n = 0` / `A / 𝔪 → H⁰(Z, 𝒪_Z)`).
4. **Diagram-chase comparison on the OP's exact sequence**:
   For the OP's commutative diagram of abelian groups relating
   `K_A → A_{n+1} → A_n` and `K_H → H_{n+1} → H_n`, surjectivity of `a` and `c`
   (with exact bottom row) implies surjectivity of `b`; conversely, knowing `b`
   is surjective (from Part 3) with exact top row and injective `i_H` forces
   `a` to be surjective whenever `ker c ⊆ q_A(ker b)`.
-/

namespace OMA.S_mo_352188

/-- An ideal of a commutative ring `R`, given as a subset closed under `0`,
addition, negation, and arbitrary multiplication. -/
structure RingIdeal (R : Type) [CommRing R] where
  mem : R → Prop
  zero_mem : mem 0
  add_mem : ∀ {x y}, mem x → mem y → mem (x + y)
  neg_mem : ∀ {x}, mem x → mem (-x)
  mul_mem : ∀ (r : R) {x}, mem x → mem (r * x)

/-- Congruence modulo an ideal `I`: `x ≡ y (mod I)` iff `x - y ∈ I`. -/
def idealRel {R : Type} [CommRing R] (I : RingIdeal R) (x y : R) : Prop :=
  I.mem (x - y)

/-- Quotient type `R / I` constructed via `Quot (idealRel I)`. -/
def RingQuot {R : Type} [CommRing R] (I : RingIdeal R) : Type :=
  Quot (idealRel I)

/-- Canonical quotient map `R → R / I`. -/
def toQuot {R : Type} [CommRing R] (I : RingIdeal R) (x : R) : RingQuot I :=
  Quot.mk (idealRel I) x

/-- A descending filtration of ideals `I_0 ⊇ I_1 ⊇ I_2 ⊇ ⋯` in a ring `R`. -/
structure IdealFiltration (R : Type) [CommRing R] where
  ideal : Nat → RingIdeal R
  antitone : ∀ n x, (ideal (n + 1)).mem x → (ideal n).mem x

/-- An inverse system `(H_n, p_n : H_{n+1} → H_n)_{n ∈ ℕ}` of types. -/
structure InvSystem where
  obj : Nat → Type
  trans : ∀ n, obj (n + 1) → obj n

/-- The inverse limit `lim←_n H_n` of an inverse system `S`. -/
def InvLimit (S : InvSystem) : Type :=
  { seq : ∀ n, S.obj n // ∀ n, S.trans n (seq (n + 1)) = seq n }

/-- Canonical projection `pr_n : lim←_k H_k → H_n`. -/
def invLimProj {S : InvSystem} (n : Nat) (x : InvLimit S) : S.obj n :=
  x.1 n

/-- Transition map `R / I_{n+1} → R / I_n` induced by `I_{n+1} ⊆ I_n`. -/
def filtrTrans {R : Type} [CommRing R] (F : IdealFiltration R) (n : Nat) :
    RingQuot (F.ideal (n + 1)) → RingQuot (F.ideal n) :=
  Quot.lift (toQuot (F.ideal n)) (fun _ _ h => Quot.sound (F.antitone n _ h))

/-- The inverse system `(R / F_n)_{n ∈ ℕ}` associated to an ideal filtration `F`,
whose inverse limit is the `F`-adic completion `R̂ = lim← (R / F_n)`. -/
def filtrInvSystem {R : Type} [CommRing R] (F : IdealFiltration R) : InvSystem where
  obj := fun n => RingQuot (F.ideal n)
  trans := filtrTrans F

/-- Two descending ideal filtrations `M` and `I` are cofinal if each eventually
contains the other (`∀ n, ∃ k, M_k ⊆ I_n` and `∀ n, ∃ k, I_k ⊆ M_n`). -/
def CofinalFiltr {R : Type} [CommRing R] (M I : IdealFiltration R) : Prop :=
  (∀ n, ∃ k, ∀ x, (M.ideal k).mem x → (I.ideal n).mem x) ∧
  (∀ n, ∃ k, ∀ x, (I.ideal k).mem x → (M.ideal n).mem x)

/-- Concrete inverse system where `H_0 = Bool`, `H_{n+1} = Unit`, and `p_0`
maps `() ↦ false` (failing condition `(*)` at `n = 0`). -/
def nonSurjSystem : InvSystem where
  obj
    | 0 => Bool
    | _ + 1 => Unit
  trans
    | 0, _ => false
    | _ + 1, _ => ()

/-- Compatible family of maps `φ_n : A → H_n` from a ring `A` to an inverse
system `S` such that `φ_n` is constant on `M_n`-cosets (`x - y ∈ M_n → φ_n x = φ_n y`). -/
structure CompatibleQuotMaps {A : Type} [CommRing A]
    (M : IdealFiltration A) (S : InvSystem) where
  map : ∀ n, A → S.obj n
  compat : ∀ n a, S.trans n (map (n + 1) a) = map n a
  factors : ∀ n x y, (M.ideal n).mem (x - y) → map n x = map n y

/-- Induced map `φ̄_n : A / M_n → S.obj n` at level `n`. -/
def inducedQuotMap {A : Type} [CommRing A] {M : IdealFiltration A} {S : InvSystem}
    (Φ : CompatibleQuotMaps M S) (n : Nat) :
    RingQuot (M.ideal n) → S.obj n :=
  Quot.lift (Φ.map n) (fun x y h => Φ.factors n x y h)

/-- Induced completion morphism `φ̂ : lim← (A / M_k) → lim← S.obj k`. -/
def inducedCompletionMap {A : Type} [CommRing A] {M : IdealFiltration A} {S : InvSystem}
    (Φ : CompatibleQuotMaps M S) (x : InvLimit (filtrInvSystem M)) : InvLimit S :=
  ⟨fun n => inducedQuotMap Φ n (x.1 n), fun n => by
    have hx : filtrTrans M n (x.1 (n + 1)) = x.1 n := x.2 n
    dsimp only
    rw [← hx]
    refine Quot.ind (β := fun q =>
      S.trans n (inducedQuotMap Φ (n + 1) q) =
        inducedQuotMap Φ n (filtrTrans M n q)) (fun a => Φ.compat n a) (x.1 (n + 1))⟩

/-- Complete formalization of MO 352188 (*Artin's "On isolated rational
singularities of surfaces"*):
1. Cofinal ideal filtrations have canonically isomorphic completions
   `lim← (R / M_n) ≃ lim← (R / I_n)`.
2. Inverse-limit surjectivity equivalence: all projections `pr_n : lim← S → S_n`
   are surjective iff all transition maps `S.trans n` are surjective, with
   explicit counterexample `nonSurjSystem` when `(*)` fails.
3. Artin's Theorem 4 deduction: if the completion map `φ̂ : Â → lim← H_k` is
   surjective and every transition map `p_n : H_{n+1} → H_n` is surjective,
   then `φ̄_n : A / M_n → H_n` is surjective for every `n`.
4. Exact diagram-chase criteria on the OP's commutative diagram
   `(K_A → A_{n+1} → A_n) → (K_H → H_{n+1} → H_n)`. -/
theorem main :
    -- Part 1: Cofinal ideal filtrations yield isomorphic inverse limits
    (∀ (R : Type) [CommRing R] (M I : IdealFiltration R),
      CofinalFiltr M I →
      ∃ (toI : InvLimit (filtrInvSystem M) → InvLimit (filtrInvSystem I))
        (toM : InvLimit (filtrInvSystem I) → InvLimit (filtrInvSystem M)),
        (∀ x, toM (toI x) = x) ∧ (∀ y, toI (toM y) = y)) ∧
    -- Part 2: Exact surjectivity equivalence for inverse systems + counterexample
    ((∀ (S : InvSystem),
        (∀ n y, ∃ x : InvLimit S, invLimProj n x = y) ↔
        (∀ n y, ∃ z : S.obj (n + 1), S.trans n z = y)) ∧
      (¬ ∀ y : nonSurjSystem.obj 0, ∃ x : InvLimit nonSurjSystem, invLimProj 0 x = y)) ∧
    -- Part 3: Artin's Theorem 4 surjectivity deduction A / M_n ↠ H_n
    (∀ (A : Type) [CommRing A] (M : IdealFiltration A) (S : InvSystem)
       (Φ : CompatibleQuotMaps M S),
      (∀ y : InvLimit S, ∃ x : InvLimit (filtrInvSystem M), inducedCompletionMap Φ x = y) →
      (∀ n y, ∃ z : S.obj (n + 1), S.trans n z = y) →
      ∀ n y, ∃ q : RingQuot (M.ideal n), inducedQuotMap Φ n q = y) ∧
    -- Part 4: Diagram chase on the OP's commutative diagram of abelian groups
    (∀ (KA A1 A0 KH H1 H0 : Type)
       [AddCommGroup KA] [AddCommGroup A1] [AddCommGroup A0]
       [AddCommGroup KH] [AddCommGroup H1] [AddCommGroup H0]
       (iA : KA → A1) (qA : A1 → A0) (iH : KH → H1) (qH : H1 → H0)
       (a : KA → KH) (b : A1 → H1) (c : A0 → H0),
      (∀ x y, qA (x - y) = qA x - qA y) →
      (∀ x y, b (x - y) = b x - b y) →
      (∀ x y, qH (x - y) = qH x - qH y) →
      (∀ x, b (iA x) = iH (a x)) →
      (∀ x, c (qA x) = qH (b x)) →
      -- (4a) Forward diagram chase: a, c surjective + qA surjective + exact bottom ⇒ b surjective
      ((∀ y, ∃ x, qA x = y) →
        (∀ h, qH h = 0 → ∃ k, iH k = h) →
        (∀ k, ∃ x, a x = k) →
        (∀ y, ∃ x, c x = y) →
        ∀ h, ∃ x, b x = h) ∧
      -- (4b) Reverse criterion: b surjective + exact top + iH injective + ker c ⊆ qA(ker b) ⇒ a surjective
      ((∀ x, qA x = 0 → ∃ k, iA k = x) →
        (∀ k₁ k₂, iH k₁ = iH k₂ → k₁ = k₂) →
        (∀ k, qH (iH k) = 0) →
        (∀ h, ∃ x, b x = h) →
        (∀ y, c y = 0 → ∃ x, b x = 0 ∧ qA x = y) →
        ∀ k, ∃ x, a x = k)) := by
  sorry

end OMA.S_mo_352188
