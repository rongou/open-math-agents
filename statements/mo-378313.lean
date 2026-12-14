import Mathlib.RingTheory.Ideal.Maps
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.Field.Basic

namespace OMA.S_mo_378313

/-!
# Gluing two affine schemes along a different intersection (`mo-378313`)

Given a scheme $X = U \cup V$ covered by two affine opens $U = \operatorname{Spec}(A)$ and
$V = \operatorname{Spec}(B)$ meeting in $W = \operatorname{Spec}(C)$, and an element $f \in C$,
let $Y = U \cup_{W_f} V$ be the scheme obtained by gluing $U$ and $V$ along the distinguished
open $W_f = \operatorname{Spec}(C_f) \subseteq W$.

We formalize the complete answer to all three parts of the problem:
1. **The glued space $Y = U \cup_{W_f} V$ and its relation to $X = U \cup_W V$**:
   - There is a canonical continuous surjective projection $\pi : Y \to X$ (going from $Y$ to $X$,
     not from $X$ to $Y$) whose fibers have cardinality $1$ outside $V_W(f)$ and cardinality $2$
     at every point of $V_W(f)$.
   - Whenever $V_W(f)$ meets the Zariski closure of $D(f)$ (i.e., some $Q \in D(f)$ specializes to
     $P \in V_W(f)$), the two distinct points in $\pi^{-1}(x_P)$ have no disjoint open
     neighborhoods in $Y$, so $Y$ is non-separated.
   - **Sections $X \to Y$ and Edit 1**: If $V_W(f)$ is closed in $U$ (so $U^f = U \setminus V_W(f)$
     is Zariski-open in $U$), then a continuous section $s_V : X \to Y$ exists and gluing $U^f$
     to $V$ along $W_f$ recovers $X$ homeomorphically (and symmetrically if $V_W(f)$ is closed in
     $V$). Conversely, if some $P \in V_W(f)$ generalizes a point in $U \setminus W$ AND a point
     in $V \setminus W$, then NO continuous section $s : X \to Y$ exists at all.
2. **Edit 2 — Karl Schwede's pinching ring $R = A_{f'} \times_{(A/gA)_{f'}} (A/gA)$**:
   For $A = K[x, y]$, $g = x$, $C = A_x = K[x, x^{-1}, y]$, $f = f' = y$ over any field $K$,
   inside $L = K[x, x^{-1}, y, y^{-1}] = \operatorname{AddMonoidAlgebra} K (\mathbb{Z} \times \mathbb{Z})$,
   Schwede's fiber product ring is $R = K[y] + x \cdot K[x, y, y^{-1}]$.
   - Its localization $R_x$ equals $C_f = L$ and its global sections on
     $Z = \operatorname{Spec}(R) \cup_{\operatorname{Spec}(C_f)} \operatorname{Spec}(C)$ equal
     $R \cap C = A$.
   - Nevertheless, $Z \to \operatorname{Spec}(A)$ is NOT an isomorphism of schemes:
     (i) the image of $\operatorname{Spec}(R) \to \operatorname{Spec}(A)$ is contained in
     $D(y) \cup V(x)$, omitting the prime ideal $(y)$ while containing its specialization $(x, y)$,
     hence is not Zariski-open in $\operatorname{Spec}(A)$;
     (ii) $y^n \mid x$ in $R$ for every $n \in \mathbb{N}$ whereas $y \nmid x$ in the stalk
     $A_{(x, y)}$;
     (iii) $R$ is not Noetherian, as the ascending chain of ideals
     $I_n = (x, x y^{-1}, \dots, x y^{-n}) \subset R$ is strictly increasing.
-/

/-- The prime spectrum $\operatorname{Spec}(R)$ of a commutative ring $R$. -/
abbrev PrimeSpec (R : Type*) [CommRing R] : Type _ :=
  { P : Ideal R // P.IsPrime }

/-- The distinguished open $D(s) = \{ \mathfrak{p} \in \operatorname{Spec}(R) \mid s \notin \mathfrak{p} \}$. -/
def distOpen {R : Type*} [CommRing R] (s : R) : Set (PrimeSpec R) :=
  { P | s ∉ P.1 }

/-- A subset of $\operatorname{Spec}(R)$ is Zariski-open iff it is a union of distinguished opens. -/
def IsZariskiOpen {R : Type*} [CommRing R] (S : Set (PrimeSpec R)) : Prop :=
  ∀ P ∈ S, ∃ s : R, P ∈ distOpen s ∧ distOpen s ⊆ S

/-- The pullback map $\varphi^* : \operatorname{Spec}(S) \to \operatorname{Spec}(R)$ induced by a ring homomorphism $\varphi : R \to S$. -/
def specMap {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (P : PrimeSpec S) :
    PrimeSpec R :=
  ⟨Ideal.comap φ P.1, by have := P.2; exact Ideal.comap_isPrime φ P.1⟩

/-- A ring homomorphism $\varphi : R \to S$ induces a Zariski open immersion on spectra. -/
def IsSpecOpenImmersion {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) : Prop :=
  Function.Injective (specMap φ) ∧
  (∀ O : Set (PrimeSpec S), IsZariskiOpen O → IsZariskiOpen (specMap φ '' O)) ∧
  (∀ U : Set (PrimeSpec R), IsZariskiOpen U → IsZariskiOpen (specMap φ ⁻¹' U))

/-- Data for gluing two affine schemes $\operatorname{Spec}(A)$ and $\operatorname{Spec}(B)$ along a common affine open $\operatorname{Spec}(C)$. -/
structure AffineGluingDatum (A B C : Type*) [CommRing A] [CommRing B] [CommRing C] where
  α : A →+* C
  β : B →+* C
  α_open : IsSpecOpenImmersion α
  β_open : IsSpecOpenImmersion β

/-- The gluing equivalence relation on $\operatorname{Spec}(A) \sqcup \operatorname{Spec}(B)$ along a subset $O \subseteq \operatorname{Spec}(C)$. -/
def GluingRel {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]
    (D : AffineGluingDatum A B C) (O : Set (PrimeSpec C)) :
    PrimeSpec A ⊕ PrimeSpec B → PrimeSpec A ⊕ PrimeSpec B → Prop
  | Sum.inl p₁, Sum.inl p₂ => p₁ = p₂
  | Sum.inr q₁, Sum.inr q₂ => q₁ = q₂
  | Sum.inl p, Sum.inr q => ∃ r ∈ O, specMap D.α r = p ∧ specMap D.β r = q
  | Sum.inr q, Sum.inl p => ∃ r ∈ O, specMap D.α r = p ∧ specMap D.β r = q

/-- The glued space $\operatorname{Spec}(A) \cup_O \operatorname{Spec}(B)$. -/
def GluedSpace {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]
    (D : AffineGluingDatum A B C) (O : Set (PrimeSpec C)) : Type _ :=
  Quot (GluingRel D O)

/-- The canonical open inclusion $i_U : \operatorname{Spec}(A) \to \operatorname{Spec}(A) \cup_O \operatorname{Spec}(B)$. -/
def glueInl {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]
    (D : AffineGluingDatum A B C) (O : Set (PrimeSpec C)) (p : PrimeSpec A) :
    GluedSpace D O :=
  Quot.mk (GluingRel D O) (Sum.inl p)

/-- The canonical open inclusion $i_V : \operatorname{Spec}(B) \to \operatorname{Spec}(A) \cup_O \operatorname{Spec}(B)$. -/
def glueInr {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]
    (D : AffineGluingDatum A B C) (O : Set (PrimeSpec C)) (q : PrimeSpec B) :
    GluedSpace D O :=
  Quot.mk (GluingRel D O) (Sum.inr q)

/-- Quotient Zariski topology on the glued space $\operatorname{Spec}(A) \cup_O \operatorname{Spec}(B)$. -/
def IsGluedOpen {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]
    (D : AffineGluingDatum A B C) (O : Set (PrimeSpec C)) (S : Set (GluedSpace D O)) : Prop :=
  IsZariskiOpen (glueInl D O ⁻¹' S) ∧ IsZariskiOpen (glueInr D O ⁻¹' S)

/-- Continuity between two glued spaces. -/
def IsGluedContinuous {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]
    (D : AffineGluingDatum A B C) (O₁ O₂ : Set (PrimeSpec C))
    (φ : GluedSpace D O₁ → GluedSpace D O₂) : Prop :=
  ∀ S : Set (GluedSpace D O₂), IsGluedOpen D O₂ S → IsGluedOpen D O₁ (φ ⁻¹' S)

/-- The canonical projection $\pi : Y = U \cup_{D(f)} V \to X = U \cup_W V$. -/
def glueProj {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]
    (D : AffineGluingDatum A B C) (f : C) :
    GluedSpace D (distOpen f) → GluedSpace D Set.univ :=
  Quot.lift (fun x => Quot.mk (GluingRel D Set.univ) x) (by
    intro x y h
    apply Quot.sound
    cases x <;> cases y
    · exact h
    · rcases h with ⟨r, _, h1, h2⟩; exact ⟨r, Set.mem_univ r, h1, h2⟩
    · rcases h with ⟨r, _, h1, h2⟩; exact ⟨r, Set.mem_univ r, h1, h2⟩
    · exact h)

/-- The Laurent polynomial ring $L = K[x, x^{-1}, y, y^{-1}]$. -/
abbrev Laurent2 (K : Type*) [CommRing K] : Type _ :=
  AddMonoidAlgebra K (ℤ × ℤ)

/-- The polynomial subring $A = K[x, y] \subset K[x, x^{-1}, y, y^{-1}]$. -/
def polyCarrier (K : Type*) [CommRing K] : Set (Laurent2 K) :=
  { p | ∀ i j : ℤ, p.coeff (i, j) ≠ 0 → 0 ≤ i ∧ 0 ≤ j }

/-- The localization subring $C = A_x = K[x, x^{-1}, y] \subset K[x, x^{-1}, y, y^{-1}]$. -/
def locXCarrier (K : Type*) [CommRing K] : Set (Laurent2 K) :=
  { p | ∀ i j : ℤ, p.coeff (i, j) ≠ 0 → 0 ≤ j }

/-- The localization subring $A_y = K[x, y, y^{-1}] \subset K[x, x^{-1}, y, y^{-1}]$. -/
def locYCarrier (K : Type*) [CommRing K] : Set (Laurent2 K) :=
  { p | ∀ i j : ℤ, p.coeff (i, j) ≠ 0 → 0 ≤ i }

/-- Karl Schwede's pinching ring $R = A_y \times_{(A/xA)_y} (A/xA) = K[y] + x \cdot K[x, y, y^{-1}] \subset L$. -/
def schwedeCarrier (K : Type*) [CommRing K] : Set (Laurent2 K) :=
  { p | ∀ i j : ℤ, p.coeff (i, j) ≠ 0 → 0 ≤ i ∧ (i = 0 → 0 ≤ j) }

/-- The monomial $x^i y^j$ in $L = K[x, x^{-1}, y, y^{-1}]$. -/
noncomputable def monom2 (K : Type*) [CommRing K] (i j : ℤ) : Laurent2 K :=
  AddMonoidAlgebra.single (i, j) (1 : K)

theorem main :
    -- Part 1: General gluing of two affines U = Spec(A), V = Spec(B) along W_f = Spec(C_f) vs W = Spec(C)
    (∀ {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
      (D : AffineGluingDatum A B C) (f : C),
      -- (1a) Canonical projection π : Y → X is continuous and surjective, with exact 1-vs-2 fiber dichotomy
      IsGluedContinuous D (distOpen f) Set.univ (glueProj D f) ∧
      Function.Surjective (glueProj D f) ∧
      (∀ x : GluedSpace D Set.univ,
        (¬ ∃ r : PrimeSpec C, f ∈ r.1 ∧ glueInl D Set.univ (specMap D.α r) = x) →
        ∃! y : GluedSpace D (distOpen f), glueProj D f y = x) ∧
      (∀ r : PrimeSpec C, f ∈ r.1 →
        glueInl D (distOpen f) (specMap D.α r) ≠ glueInr D (distOpen f) (specMap D.β r) ∧
        ∀ y : GluedSpace D (distOpen f),
          glueProj D f y = glueInl D Set.univ (specMap D.α r) ↔
            (y = glueInl D (distOpen f) (specMap D.α r) ∨
             y = glueInr D (distOpen f) (specMap D.β r))) ∧
      -- (1b) Non-separatedness of Y whenever V_W(f) meets the closure of D(f)
      (∀ P Q : PrimeSpec C, f ∈ P.1 → Q ∈ distOpen f → Q.1 ≤ P.1 →
        ∀ O₁ O₂ : Set (GluedSpace D (distOpen f)),
          IsGluedOpen D (distOpen f) O₁ →
          IsGluedOpen D (distOpen f) O₂ →
          glueInl D (distOpen f) (specMap D.α P) ∈ O₁ →
          glueInr D (distOpen f) (specMap D.β P) ∈ O₂ →
          (O₁ ∩ O₂).Nonempty) ∧
      -- (1c) Sufficient condition for sections X → Y (Edit 1: when V_W(f) is closed in U or V)
      (IsZariskiOpen { p : PrimeSpec A | ¬ ∃ r : PrimeSpec C, f ∈ r.1 ∧ specMap D.α r = p } →
        ∃ s : GluedSpace D Set.univ → GluedSpace D (distOpen f),
          IsGluedContinuous D Set.univ (distOpen f) s ∧
          (∀ x, glueProj D f (s x) = x) ∧
          (∀ r : PrimeSpec C, f ∈ r.1 →
            s (glueInl D Set.univ (specMap D.α r)) = glueInr D (distOpen f) (specMap D.β r))) ∧
      (IsZariskiOpen { q : PrimeSpec B | ¬ ∃ r : PrimeSpec C, f ∈ r.1 ∧ specMap D.β r = q } →
        ∃ s : GluedSpace D Set.univ → GluedSpace D (distOpen f),
          IsGluedContinuous D Set.univ (distOpen f) s ∧
          (∀ x, glueProj D f (s x) = x) ∧
          (∀ r : PrimeSpec C, f ∈ r.1 →
            s (glueInl D Set.univ (specMap D.α r)) = glueInl D (distOpen f) (specMap D.α r))) ∧
      -- (1d) Exact obstruction: if V_W(f) has boundary specializations in both U \ W and V \ W, NO continuous section X → Y exists
      (∀ r : PrimeSpec C, ∀ pU : PrimeSpec A, ∀ pV : PrimeSpec B,
        f ∈ r.1 →
        (∀ r' : PrimeSpec C, specMap D.α r' ≠ pU) →
        (∀ r' : PrimeSpec C, specMap D.β r' ≠ pV) →
        (specMap D.α r).1 ≤ pU.1 →
        (specMap D.β r).1 ≤ pV.1 →
        ¬ ∃ s : GluedSpace D Set.univ → GluedSpace D (distOpen f),
          IsGluedContinuous D Set.univ (distOpen f) s ∧
          (∀ x, glueProj D f (s x) = x))) ∧
    -- Part 2: Concrete Edit 2 witness — Karl Schwede's pinching ring R = K[y] + x K[x, y, y⁻¹] over any field K
    (∀ (K : Type) [Field K],
      ∃ (subA subC subAy subR : Subring (Laurent2 K)),
        (subA : Set (Laurent2 K)) = polyCarrier K ∧
        (subC : Set (Laurent2 K)) = locXCarrier K ∧
        (subAy : Set (Laurent2 K)) = locYCarrier K ∧
        (subR : Set (Laurent2 K)) = schwedeCarrier K ∧
        -- (2a) Global sections of Spec(R) ∪_{Spec(C_f)} Spec(C) match A: R ∩ C = A
        (∀ p : Laurent2 K, (p ∈ subR ∧ p ∈ subC) ↔ p ∈ subA) ∧
        -- (2b) Open immersion Spec(C_f) = D(x) ↪ Spec(R): inverting x in R yields all of L = C_f
        (∀ p : Laurent2 K, ∃ n : ℕ, monom2 K (n : ℤ) 0 * p ∈ subR) ∧
        -- (2c) Image of Spec(R) → Spec(A) misses (y) while containing (x, y), so it is NOT Zariski-open in Spec(A)
        (∃ incl : subA →+* subR,
          (∀ a : subA, (incl a : Laurent2 K) = (a : Laurent2 K)) ∧
          (∃ qy mxy : PrimeSpec subA,
            qy.1 ≤ mxy.1 ∧
            (¬ ∃ P : PrimeSpec subR, specMap incl P = qy) ∧
            (∃ M : PrimeSpec subR, specMap incl M = mxy) ∧
            ¬ IsZariskiOpen (Set.range (specMap incl))) ∧
          -- (2d) Stalk non-isomorphism at (x, y): y^n | x in R for all n, whereas y ∤ x in A_{(x, y)}
          (∃ xA yA : subA,
            (xA : Laurent2 K) = monom2 K 1 0 ∧
            (yA : Laurent2 K) = monom2 K 0 1 ∧
            (∀ n : ℕ, ∃ r : subR, (incl yA) ^ n * r = incl xA) ∧
            (∀ p q : subA, (q : Laurent2 K).coeff (0, 0) ≠ 0 → xA * q ≠ yA * p))) ∧
        -- (2e) R is NOT Noetherian: the ideals I_n = (x, x y⁻¹, ..., x y⁻ⁿ) ⊂ R are strictly ascending
        (∃ f_seq : ℕ → subR,
          (∀ n : ℕ, (f_seq n : Laurent2 K) = monom2 K 1 (-(n : ℤ))) ∧
          (∀ n : ℕ, f_seq (n + 1) ∉ Ideal.span { r : subR | ∃ k ≤ n, r = f_seq k }))) := by
  sorry

end OMA.S_mo_378313
