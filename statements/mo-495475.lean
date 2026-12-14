import Mathlib.Algebra.Ring.Defs

/-!
# MathOverflow 495475: Complete Linear System vs. Proj of the Section Ring

Formalizes the precise algebraic-geometric relationship between:
- the rational map `varphi_L : X ---> P(H^0(X, L)^*) = Proj(Sym(R_1))` induced by the
  complete linear system of a line bundle `L`, and
- the rational map `psi_L : X ---> Proj(R(X, L))` into the `Proj` of the section ring
  `R(X, L) = bigoplus_{n >= 0} H^0(X, L^{otimes n})`.

Given a graded ring homomorphism `Phi : A -> R` where `A` is generated in degree `1`
(modelling `Sym(R_1) -> R(X, L)`):
1. **Factorization and Base Loci**: The domain of definition of `pi = Proj(Phi) : Proj(R) ---> Proj(A)`
   is precisely the complement of the degree-1 base locus `V_+(Phi(A_1) R)`. The stable base locus
   `B(L)` is contained in the base locus `Bs(|L|)`, and on `X \ Bs(|L|)` the complete linear system
   map factors as `varphi_L = pi o psi_L`.
2. **Radical Generation in Degree 1**: If `R_+ subseteq sqrt(R_1 R)`, then `pi : Proj(R) -> Proj(A)`
   is an everywhere-defined morphism and `B(L) = Bs(|L|)`.
3. **Generation in Degree 1**: If `Phi : A -> R` is surjective, then `pi : Proj(R) -> Proj(A)` is
   an everywhere-defined closed immersion: injective on `Proj(R)` with image `V_+(ker Phi)`, and
   surjective on every affine structure-sheaf map `A_{(f)} -> R_{(Phi(f))}`. If in addition `Phi`
   is injective in all positive degrees, then `pi` is bijective on `Proj` and every `A_{(f)} -> R_{(Phi(f))}`
   is bijective.
4. **Strict Separation (Non-Radically-Generated)**: There exist graded rings `A, R` with `A`
   generated in degree `1` and `Phi : A -> R` bijective in degrees `0` and `1` (e.g. weighted `P(1, 2)`)
   such that `pi` has nonempty indeterminacy locus and fails to be surjective on `A_{(s)} -> R_{(Phi(s))}`.
5. **Strict Separation (Radically Generated but Not Generated in Degree 1)**: There exist graded
   rings `A, R` with `A` generated in degree `1`, `R` radically generated in degree `1`, and
   `Phi : A -> R` bijective in degrees `0` and `1` (e.g. a hyperelliptic double cover `E -> P^1`)
   such that `pi` is everywhere defined yet fails to be injective on `Proj(R)` and fails to be
   surjective on `A_{(s)} -> R_{(Phi(s))}`.
-/

namespace OMA.S_mo_495475

/-- Finite sum `f 0 + f 1 + ... + f (n - 1)` in a commutative ring. -/
def finSum {R : Type*} [CommRing R] : Nat → (Nat → R) → R
  | 0, _ => 0
  | n + 1, f => finSum n f + f n

/-- An `N`-graded commutative ring `R = bigoplus_{d >= 0} R_d`, specified by its
    homogeneous component projections `comp d : R -> R`. -/
structure NatGradedRing (R : Type*) [CommRing R] where
  comp : Nat → R → R
  exists_degBound : ∀ x : R,
    ∃ N : Nat, (∀ d, N ≤ d → comp d x = 0) ∧ finSum N (fun d => comp d x) = x
  comp_zero : ∀ d, comp d 0 = 0
  comp_one : ∀ d, comp d 1 = if d = 0 then 1 else 0
  comp_add : ∀ d x y, comp d (x + y) = comp d x + comp d y
  comp_neg : ∀ d x, comp d (-x) = -comp d x
  comp_mul : ∀ d x y,
    comp d (x * y) = finSum (d + 1) (fun i => comp i x * comp (d - i) y)
  comp_comp : ∀ d e x, comp d (comp e x) = if d = e then comp e x else 0

/-- An element `x : R` is homogeneous of degree `d` iff `comp d x = x`. -/
def IsHomog {R : Type*} [CommRing R] (G : NatGradedRing R) (d : Nat) (x : R) : Prop :=
  G.comp d x = x

/-- A homogeneous prime ideal of an `N`-graded commutative ring. -/
structure HomogPrime {R : Type*} [CommRing R] (G : NatGradedRing R) where
  mem : R → Prop
  zero_mem : mem 0
  add_mem : ∀ {x y}, mem x → mem y → mem (x + y)
  neg_mem : ∀ {x}, mem x → mem (-x)
  mul_mem_left : ∀ (r : R) {x}, mem x → mem (r * x)
  one_not_mem : ¬ mem 1
  prime : ∀ {x y}, mem (x * y) → mem x ∨ mem y
  homog : ∀ {x}, mem x → ∀ d, mem (G.comp d x)

/-- A point of `Proj(R)`: a homogeneous prime ideal not containing the irrelevant ideal `R_+`. -/
structure ProjPoint {R : Type*} [CommRing R] (G : NatGradedRing R) where
  ideal : HomogPrime G
  not_irrelevant : ∃ d, 1 ≤ d ∧ ∃ f, IsHomog G d f ∧ ¬ ideal.mem f

/-- A graded ring homomorphism between `N`-graded commutative rings. -/
structure GradedRingHom {R S : Type*} [CommRing R] [CommRing S]
    (G₁ : NatGradedRing R) (G₂ : NatGradedRing S) where
  toFun : R → S
  map_zero : toFun 0 = 0
  map_one : toFun 1 = 1
  map_add : ∀ x y, toFun (x + y) = toFun x + toFun y
  map_mul : ∀ x y, toFun (x * y) = toFun x * toFun y
  map_comp : ∀ d x, G₂.comp d (toFun x) = toFun (G₁.comp d x)

/-- Pullback of a homogeneous prime ideal along a graded ring homomorphism. -/
def pullbackPrime {R S : Type*} [CommRing R] [CommRing S]
    {G₁ : NatGradedRing R} {G₂ : NatGradedRing S}
    (φ : GradedRingHom G₁ G₂) (q : HomogPrime G₂) : HomogPrime G₁ where
  mem x := q.mem (φ.toFun x)
  zero_mem := by rw [φ.map_zero]; exact q.zero_mem
  add_mem hx hy := by rw [φ.map_add]; exact q.add_mem hx hy
  neg_mem {x} hx := by
    have h0 : φ.toFun (-x) + φ.toFun x = 0 := by
      rw [← φ.map_add, neg_add_cancel, φ.map_zero]
    have hneg : φ.toFun (-x) = -(φ.toFun x) := eq_neg_of_add_eq_zero_left h0
    rw [hneg]
    exact q.neg_mem hx
  mul_mem_left r {x} hx := by rw [φ.map_mul]; exact q.mul_mem_left (φ.toFun r) hx
  one_not_mem h := by rw [φ.map_one] at h; exact q.one_not_mem h
  prime h := by rw [φ.map_mul] at h; exact q.prime h
  homog hx d := by rw [← φ.map_comp]; exact q.homog hx d

/-- Domain of definition `U_phi = Proj(S) \ V_+(phi(R_+) S)` of the induced rational map
    `Proj(phi) : Proj(S) ---> Proj(R)`. -/
def InProjDom {R S : Type*} [CommRing R] [CommRing S]
    {G₁ : NatGradedRing R} {G₂ : NatGradedRing S}
    (φ : GradedRingHom G₁ G₂) (q : ProjPoint G₂) : Prop :=
  ∃ d, 1 ≤ d ∧ ∃ f, IsHomog G₁ d f ∧ ¬ q.ideal.mem (φ.toFun f)

/-- Induced rational map `pi = Proj(phi) : U_phi -> Proj(R)` on its domain of definition. -/
def projMap {R S : Type*} [CommRing R] [CommRing S]
    {G₁ : NatGradedRing R} {G₂ : NatGradedRing S}
    (φ : GradedRingHom G₁ G₂) (q : ProjPoint G₂) (hq : InProjDom φ q) : ProjPoint G₁ :=
  ⟨pullbackPrime φ q.ideal, hq⟩

/-- Subalgebra of `R` generated by `R_0` and `R_1`. -/
inductive InDegOneSubalg {R : Type*} [CommRing R] (G : NatGradedRing R) : R → Prop
  | deg0 {x : R} : IsHomog G 0 x → InDegOneSubalg G x
  | deg1 {x : R} : IsHomog G 1 x → InDegOneSubalg G x
  | add {x y : R} : InDegOneSubalg G x → InDegOneSubalg G y → InDegOneSubalg G (x + y)
  | mul {x y : R} : InDegOneSubalg G x → InDegOneSubalg G y → InDegOneSubalg G (x * y)

/-- A graded ring is generated in degree `1` (over `R_0`) if every element lies in the
    subalgebra generated by `R_0` and `R_1`. -/
def GenInDegOne {R : Type*} [CommRing R] (G : NatGradedRing R) : Prop :=
  ∀ x : R, InDegOneSubalg G x

/-- Membership in the ideal `R_1 R` generated by degree-1 homogeneous elements. -/
def InDegOneIdeal {R : Type*} [CommRing R] (G : NatGradedRing R) (x : R) : Prop :=
  ∃ (k : Nat) (s c : Nat → R),
    (∀ i, i < k → IsHomog G 1 (s i)) ∧ finSum k (fun i => s i * c i) = x

/-- Radical generation in degree `1`: `R_+ subseteq sqrt(R_1 R)`. -/
def RadGenInDegOne {R : Type*} [CommRing R] (G : NatGradedRing R) : Prop :=
  ∀ d, 1 ≤ d → ∀ g, IsHomog G d g → ∃ m, 1 ≤ m ∧ InDegOneIdeal G (g ^ m)

/-- Surjectivity of the induced ring homomorphism `phi_{(f)} : A_{(f)} -> R_{(phi(f))}`
    on degree-0 homogeneous localizations for a homogeneous `f in A_d` (`d >= 1`). -/
def IsLocSurj {A R : Type*} [CommRing A] [CommRing R]
    {G₁ : NatGradedRing A} {G₂ : NatGradedRing R}
    (φ : GradedRingHom G₁ G₂) (d : Nat) (f : A) : Prop :=
  ∀ (k : Nat) (b : R), IsHomog G₂ (k * d) b →
    ∃ (j m : Nat) (a : A), IsHomog G₁ (j * d) a ∧
      (φ.toFun f) ^ m * ((φ.toFun f) ^ k * φ.toFun a - (φ.toFun f) ^ j * b) = 0

/-- Injectivity of the induced ring homomorphism `phi_{(f)} : A_{(f)} -> R_{(phi(f))}`
    on degree-0 homogeneous localizations for a homogeneous `f in A_d` (`d >= 1`). -/
def IsLocInj {A R : Type*} [CommRing A] [CommRing R]
    {G₁ : NatGradedRing A} {G₂ : NatGradedRing R}
    (φ : GradedRingHom G₁ G₂) (d : Nat) (f : A) : Prop :=
  ∀ (j₁ j₂ : Nat) (a₁ a₂ : A),
    IsHomog G₁ (j₁ * d) a₁ → IsHomog G₁ (j₂ * d) a₂ →
    (∃ m : Nat, (φ.toFun f) ^ m * ((φ.toFun f) ^ j₂ * φ.toFun a₁ - (φ.toFun f) ^ j₁ * φ.toFun a₂) = 0) →
    ∃ m' : Nat, f ^ m' * (f ^ j₂ * a₁ - f ^ j₁ * a₂) = 0

/-- Surjectivity of a graded homomorphism on degree-`d` homogeneous components. -/
def SurjOnDeg {A R : Type*} [CommRing A] [CommRing R]
    {G₁ : NatGradedRing A} {G₂ : NatGradedRing R}
    (φ : GradedRingHom G₁ G₂) (d : Nat) : Prop :=
  ∀ y : R, IsHomog G₂ d y → ∃ x : A, IsHomog G₁ d x ∧ φ.toFun x = y

/-- Bijectivity of a graded homomorphism on degree-`d` homogeneous components. -/
def BijOnDeg {A R : Type*} [CommRing A] [CommRing R]
    {G₁ : NatGradedRing A} {G₂ : NatGradedRing R}
    (φ : GradedRingHom G₁ G₂) (d : Nat) : Prop :=
  SurjOnDeg φ d ∧ ∀ x₁ x₂ : A, IsHomog G₁ d x₁ → IsHomog G₁ d x₂ → φ.toFun x₁ = φ.toFun x₂ → x₁ = x₂

/-- Evaluation data of a section ring `R(X, L)` on a space `X`: each point `x in X`
    determines the homogeneous prime ideal `vanish x` of sections vanishing at `x`. -/
structure SectionRingEval (X : Type*) {R : Type*} [CommRing R] (G : NatGradedRing R) where
  vanish : X → HomogPrime G

/-- Base locus `Bs(|L|)` of the complete linear system (degree-1 sections). -/
def InBaseLocus {X R : Type*} [CommRing R] {G : NatGradedRing R}
    (E : SectionRingEval X G) (x : X) : Prop :=
  ∀ s : R, IsHomog G 1 s → (E.vanish x).mem s

/-- Stable base locus `B(L)` of all positive powers `L^{otimes d}` (`d >= 1`). -/
def InStableBaseLocus {X R : Type*} [CommRing R] {G : NatGradedRing R}
    (E : SectionRingEval X G) (x : X) : Prop :=
  ∀ d, 1 ≤ d → ∀ s : R, IsHomog G d s → (E.vanish x).mem s

/-- Complete linear system vs. `Proj` of the section ring:
    1. Exact domain characterization of `pi = Proj(Phi)`, base-locus inclusion `B(L) subseteq Bs(|L|)`,
       and exact factorization `varphi_L = pi o psi_L` on `X \ Bs(|L|)`.
    2. Radical generation in degree 1 implies `pi` is an everywhere-defined morphism and
       `B(L) = Bs(|L|)`.
    3. Generation in degree 1 (surjective `Phi`) implies `pi` is an everywhere-defined closed
       immersion (injective on `Proj`, image `V_+(ker Phi)`, surjective on every `A_{(f)} -> R_{(Phi(f))}`),
       and an isomorphism on `Proj` and every `A_{(f)}` when `Phi` is injective in positive degrees.
    4. Strict separation: non-radically-generated ring with nonempty indeterminacy locus of `pi`.
    5. Strict separation: radically generated but non-degree-1-generated ring where `pi` is
       everywhere defined yet neither injective on `Proj` nor surjective on `A_{(s)}`. -/
theorem main :
    (∀ (X A R : Type) [CommRing A] [CommRing R]
        (GA : NatGradedRing A) (GR : NatGradedRing R)
        (Φ : GradedRingHom GA GR) (E : SectionRingEval X GR),
        GenInDegOne GA → SurjOnDeg Φ 1 →
        (∀ q : ProjPoint GR,
          InProjDom Φ q ↔ ∃ s : A, IsHomog GA 1 s ∧ ¬ q.ideal.mem (Φ.toFun s)) ∧
        (∀ x : X, InStableBaseLocus E x → InBaseLocus E x) ∧
        (∀ (x : X) (hx : ∃ s : R, IsHomog GR 1 s ∧ ¬ (E.vanish x).mem s),
          ∃ (hstable : ∃ d, 1 ≤ d ∧ ∃ s : R, IsHomog GR d s ∧ ¬ (E.vanish x).mem s)
            (hdom : InProjDom Φ ⟨E.vanish x, hstable⟩)
            (hphi : ∃ d, 1 ≤ d ∧ ∃ a : A, IsHomog GA d a ∧ ¬ (pullbackPrime Φ (E.vanish x)).mem a),
            projMap Φ ⟨E.vanish x, hstable⟩ hdom = ⟨pullbackPrime Φ (E.vanish x), hphi⟩) ∧
        (∀ x : X,
          (∃ s : R, IsHomog GR 1 s ∧ ¬ (E.vanish x).mem s) ↔
          ∃ hstable : (∃ d, 1 ≤ d ∧ ∃ s : R, IsHomog GR d s ∧ ¬ (E.vanish x).mem s),
            InProjDom Φ ⟨E.vanish x, hstable⟩)) ∧
    (∀ (X A R : Type) [CommRing A] [CommRing R]
        (GA : NatGradedRing A) (GR : NatGradedRing R)
        (Φ : GradedRingHom GA GR) (E : SectionRingEval X GR),
        SurjOnDeg Φ 1 → RadGenInDegOne GR →
        (∀ q : ProjPoint GR, InProjDom Φ q) ∧
        (∀ x : X, InStableBaseLocus E x ↔ InBaseLocus E x)) ∧
    (∀ (A R : Type) [CommRing A] [CommRing R]
        (GA : NatGradedRing A) (GR : NatGradedRing R)
        (Φ : GradedRingHom GA GR),
        (∀ y : R, ∃ x : A, Φ.toFun x = y) →
        (∀ q : ProjPoint GR, InProjDom Φ q) ∧
        (∀ (q₁ q₂ : ProjPoint GR) (h₁ : InProjDom Φ q₁) (h₂ : InProjDom Φ q₂),
          projMap Φ q₁ h₁ = projMap Φ q₂ h₂ → q₁ = q₂) ∧
        (∀ p : ProjPoint GA,
          (∃ (q : ProjPoint GR) (hq : InProjDom Φ q), projMap Φ q hq = p) ↔
          (∀ a : A, Φ.toFun a = 0 → p.ideal.mem a)) ∧
        (∀ (d : Nat) (hd : 1 ≤ d) (f : A), IsHomog GA d f → IsLocSurj Φ d f) ∧
        ((∀ d, 1 ≤ d → ∀ a : A, IsHomog GA d a → Φ.toFun a = 0 → a = 0) →
          (∀ p : ProjPoint GA, ∃ (q : ProjPoint GR) (hq : InProjDom Φ q), projMap Φ q hq = p) ∧
          (∀ (d : Nat) (hd : 1 ≤ d) (f : A), IsHomog GA d f → IsLocSurj Φ d f ∧ IsLocInj Φ d f))) ∧
    (∃ (A R : Type) (_ : CommRing A) (_ : CommRing R)
        (GA : NatGradedRing A) (GR : NatGradedRing R)
        (Φ : GradedRingHom GA GR),
        GenInDegOne GA ∧ BijOnDeg Φ 0 ∧ BijOnDeg Φ 1 ∧
        (∃ q : ProjPoint GR, ¬ InProjDom Φ q) ∧
        (∃ s : A, IsHomog GA 1 s ∧ ¬ IsLocSurj Φ 1 s)) ∧
    (∃ (A R : Type) (_ : CommRing A) (_ : CommRing R)
        (GA : NatGradedRing A) (GR : NatGradedRing R)
        (Φ : GradedRingHom GA GR),
        GenInDegOne GA ∧ RadGenInDegOne GR ∧ BijOnDeg Φ 0 ∧ BijOnDeg Φ 1 ∧
        (∀ q : ProjPoint GR, InProjDom Φ q) ∧
        (∃ (q₁ q₂ : ProjPoint GR) (h₁ : InProjDom Φ q₁) (h₂ : InProjDom Φ q₂),
          q₁ ≠ q₂ ∧ projMap Φ q₁ h₁ = projMap Φ q₂ h₂) ∧
        (∃ s : A, IsHomog GA 1 s ∧ ¬ IsLocSurj Φ 1 s)) := by
  sorry

end OMA.S_mo_495475
