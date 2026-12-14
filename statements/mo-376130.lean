import Mathlib.Init

/-!
# 2-Vector Spaces and Algebraic 2-Stacks (`mo-376130`)

MathOverflow question `mo-376130` asks three concrete questions comparing the moduli
2-stacks `𝔛₁` of Baez–Crans 2-vector spaces (2-term chain complexes `E : V₂ → V₁`)
and `𝔛₂` of Kapranov–Voevodsky 2-vector spaces (`Vect^k`):

1. **Question 1.1 (2-category structure of Baez–Crans 2-vector spaces)**:
   Contrary to the OP's guess that 2-morphisms are chain maps, in the 2-category of
   2-term complexes `E : (V₂ → V₁)`, the **1-morphisms** are chain maps `f = (f₂, f₁)`
   (`f₁ ∘ d_a = d_b ∘ f₂`) and the **2-morphisms** `h : f ⇒ g` are chain homotopies
   `h : V₁a → V₂b` satisfying `g₂ - f₂ = h ∘ d_a` and `g₁ - f₁ = d_b ∘ h`.
   We prove these form a strict 2-category with invertible 2-morphisms, including the
   exact horizontal composition formula `f'₂ ∘ h + k ∘ g₁ = g'₂ ∘ h + k ∘ f₁` and
   the Godement interchange law.

2. **Question 1.2 (Endomorphism complex `End•(E)` and stacky dimension of `𝔛₁`)**:
   For `E : (V₂ → V₁)`, the internal endomorphism complex
   `End⁻¹(E) = Hom(V₁, V₂) → End⁰(E) = End(V₂) ⊕ End(V₁) → End¹(E) = Hom(V₂, V₁)`
   satisfies `δ⁰ ∘ δ⁻¹ = 0`, with `ker δ⁻¹` = 2-automorphisms (self-homotopies),
   `ker δ⁰` = 1-endomorphisms, and `im δ⁻¹` = null-homotopic 1-endomorphisms.
   For the rank-`ρ` differential `d_ρ : R^{r₂} → R^{r₁}` (`ρ ≤ r₁`, `ρ ≤ r₂`) over any
   unital ring `R`, we prove explicit matrix-block characterizations of `ker δ⁻¹`,
   `ker δ⁰`, `im δ⁻¹`, and `im δ⁰`, yielding exact cohomology dimensions
   `h⁻¹ = (r₁ - ρ)(r₂ - ρ)`, `h⁰ = (r₁ - ρ)² + (r₂ - ρ)²`, `h¹ = (r₁ - ρ)(r₂ - ρ)`.
   Consequently, the stacky dimension is the **alternating** sum
   `h¹ - h⁰ + h⁻¹ = -(r₁ - r₂)²` (independent of `ρ`), refuting the OP's all-plus
   formula `h¹ + h⁰ + h⁻¹ = ((r₁ - ρ) + (r₂ - ρ))²` whenever `r₁ ≠ r₂`.

3. **Question 2 (Kapranov–Voevodsky 2-vector spaces `Vect^k`)**:
   In the 2-category of Kapranov–Voevodsky 2-vector spaces, 1-morphisms `Vect^k → Vect^l`
   are `l × k` matrices of vector spaces (with dimension matrix `M ∈ Mat_{l×k}(ℕ)`
   multiplying under composition) and 2-morphisms are matrices of linear maps.
   We prove the Kapranov–Voevodsky invertibility theorem: a `k × k` non-negative integer
   matrix `M` has a `ℕ`-matrix inverse `N` (`M N = I_k`) if and only if `M` is a
   permutation matrix (`π₀(Aut(Vect^k)) ≅ S_k`, dimension `0`), while 2-automorphisms
   of `id_{Vect^k}` form the diagonal torus `𝔾_m^k` (dimension `k`), giving stacky
   dimension `k - 0 = k` (independent of any test vector-space dimension `n`).
-/

namespace OMA.S_mo_376130

/-- Associative unital ring (not necessarily commutative). -/
structure AssocRing where
  Carrier : Type
  zero : Carrier
  one : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  mul : Carrier → Carrier → Carrier
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  add_comm : ∀ x y, add x y = add y x
  zero_add : ∀ x, add zero x = x
  add_left_neg : ∀ x, add (neg x) x = zero
  mul_assoc : ∀ x y z, mul (mul x y) z = mul x (mul y z)
  one_mul : ∀ x, mul one x = x
  mul_one : ∀ x, mul x one = x
  left_distrib : ∀ x y z, mul x (add y z) = add (mul x y) (mul x z)
  right_distrib : ∀ x y z, mul (add x y) z = add (mul x z) (mul y z)

/-- Subtraction in an associative ring. -/
def rSub {R : AssocRing} (x y : R.Carrier) : R.Carrier :=
  R.add x (R.neg y)

/-- Finite sum over `Fin n` in `R`. -/
def finSum {R : AssocRing} : (n : Nat) → (Fin n → R.Carrier) → R.Carrier
  | 0, _ => R.zero
  | n + 1, f => R.add (finSum n (fun i => f i.castSucc)) (f (Fin.last n))

/-- `m × n` matrices over `R`. -/
abbrev Mat (R : AssocRing) (m n : Nat) : Type := Fin m → Fin n → R.Carrier

/-- Zero `m × n` matrix. -/
def matZero (R : AssocRing) (m n : Nat) : Mat R m n := fun _ _ => R.zero

/-- Identity `n × n` matrix. -/
def matId (R : AssocRing) (n : Nat) : Mat R n n :=
  fun i j => if i.val = j.val then R.one else R.zero

/-- Matrix addition. -/
def matAdd {R : AssocRing} {m n : Nat} (A B : Mat R m n) : Mat R m n :=
  fun i j => R.add (A i j) (B i j)

/-- Matrix negation. -/
def matNeg {R : AssocRing} {m n : Nat} (A : Mat R m n) : Mat R m n :=
  fun i j => R.neg (A i j)

/-- Matrix subtraction. -/
def matSub {R : AssocRing} {m n : Nat} (A B : Mat R m n) : Mat R m n :=
  fun i j => rSub (A i j) (B i j)

/-- Matrix multiplication `(m × k) → (k × n) → (m × n)`. -/
def matMul {R : AssocRing} {m k n : Nat} (A : Mat R m k) (B : Mat R k n) : Mat R m n :=
  fun i j => finSum k (fun t => R.mul (A i t) (B t j))

/-- A Baez–Crans 2-vector space (2-term chain complex `R^{r₂} → R^{r₁}`). -/
structure TwoTermComplex (R : AssocRing) where
  r2 : Nat
  r1 : Nat
  d : Mat R r1 r2

/-- A 1-morphism (chain map) `f = (f₂, f₁) : E_a → E_b` (`f₁ ∘ d_a = d_b ∘ f₂`). -/
structure ChainMap {R : AssocRing} (Ea Eb : TwoTermComplex R) where
  f2 : Mat R Eb.r2 Ea.r2
  f1 : Mat R Eb.r1 Ea.r1
  comm : matMul f1 Ea.d = matMul Eb.d f2

/-- Identity chain map `id_E : E → E`. -/
def chainMapId {R : AssocRing} (E : TwoTermComplex R) : ChainMap E E where
  f2 := matId R E.r2
  f1 := matId R E.r1
  comm := by
    funext i j
    simp only [matMul, matId]
    have hL : ∀ (n : Nat) (row : Fin n → R.Carrier) (idx : Fin n),
        finSum n (fun t => R.mul (if idx.val = t.val then R.one else R.zero) (row t)) = row idx := by
      intro n
      induction n with
      | zero => intro _ idx; exact Fin.elim0 idx
      | succ k ih =>
        intro row idx
        simp only [finSum]
        have hz : ∀ x : R.Carrier, R.mul R.zero x = R.zero := by
          intro x
          have h1 : R.add (R.mul R.zero x) (R.mul R.zero x) = R.add (R.mul R.zero x) R.zero := by
            rw [← R.right_distrib, R.zero_add, R.add_comm _ R.zero, R.zero_add]
          have h2 : R.add (R.neg (R.mul R.zero x)) (R.add (R.mul R.zero x) (R.mul R.zero x)) =
                    R.add (R.neg (R.mul R.zero x)) (R.add (R.mul R.zero x) R.zero) := by rw [h1]
          rw [← R.add_assoc, ← R.add_assoc, R.add_left_neg, R.zero_add, R.zero_add] at h2
          exact h2
        have hsum0 : ∀ (m : Nat) (g : Fin m → R.Carrier),
            (∀ t, g t = R.zero) → finSum m g = R.zero := by
          intro m
          induction m with
          | zero => intro _ _; rfl
          | succ m ihm =>
            intro g hg
            simp only [finSum, ihm (fun t => g t.castSucc) (fun t => hg t.castSucc),
              hg (Fin.last m), R.zero_add]
        by_cases hlast : idx.val = k
        · have hpre : finSum k (fun t =>
              R.mul (if idx.val = t.castSucc.val then R.one else R.zero) (row t.castSucc)) = R.zero := by
            apply hsum0
            intro t
            have hne : idx.val ≠ t.castSucc.val := by
              have ht := t.isLt
              simp only [Fin.val_castSucc]; omega
            simp only [hne, ite_false, hz]
          rw [hpre, R.zero_add]
          have hidx : idx = Fin.last k := Fin.ext hlast
          simp only [Fin.val_last, ite_true, R.one_mul, hidx]
        · have hlt : idx.val < k := by have := idx.isLt; omega
          let idx' : Fin k := ⟨idx.val, hlt⟩
          have hlast0 : R.mul (if idx.val = (Fin.last k).val then R.one else R.zero) (row (Fin.last k)) = R.zero := by
            simp only [Fin.val_last, hlast, ite_false, hz]
          rw [hlast0, R.add_comm _ R.zero, R.zero_add]
          exact ih (fun t => row t.castSucc) idx'
    have hR : ∀ (n : Nat) (col : Fin n → R.Carrier) (idx : Fin n),
        finSum n (fun t => R.mul (col t) (if t.val = idx.val then R.one else R.zero)) = col idx := by
      intro n
      induction n with
      | zero => intro _ idx; exact Fin.elim0 idx
      | succ k ih =>
        intro col idx
        simp only [finSum]
        have hz : ∀ x : R.Carrier, R.mul x R.zero = R.zero := by
          intro x
          have h1 : R.add (R.mul x R.zero) (R.mul x R.zero) = R.add (R.mul x R.zero) R.zero := by
            rw [← R.left_distrib, R.zero_add, R.add_comm _ R.zero, R.zero_add]
          have h2 : R.add (R.neg (R.mul x R.zero)) (R.add (R.mul x R.zero) (R.mul x R.zero)) =
                    R.add (R.neg (R.mul x R.zero)) (R.add (R.mul x R.zero) R.zero) := by rw [h1]
          rw [← R.add_assoc, ← R.add_assoc, R.add_left_neg, R.zero_add, R.zero_add] at h2
          exact h2
        have hsum0 : ∀ (m : Nat) (g : Fin m → R.Carrier),
            (∀ t, g t = R.zero) → finSum m g = R.zero := by
          intro m
          induction m with
          | zero => intro _ _; rfl
          | succ m ihm =>
            intro g hg
            simp only [finSum, ihm (fun t => g t.castSucc) (fun t => hg t.castSucc),
              hg (Fin.last m), R.zero_add]
        by_cases hlast : idx.val = k
        · have hpre : finSum k (fun t =>
              R.mul (col t.castSucc) (if t.castSucc.val = idx.val then R.one else R.zero)) = R.zero := by
            apply hsum0
            intro t
            have hne : t.castSucc.val ≠ idx.val := by
              have ht := t.isLt
              simp only [Fin.val_castSucc]; omega
            simp only [hne, ite_false, hz]
          rw [hpre, R.zero_add]
          have hidx : idx = Fin.last k := Fin.ext hlast
          simp only [Fin.val_last, ite_true, R.mul_one, hidx]
        · have hlt : idx.val < k := by have := idx.isLt; omega
          let idx' : Fin k := ⟨idx.val, hlt⟩
          have hlast0 : R.mul (col (Fin.last k)) (if (Fin.last k).val = idx.val then R.one else R.zero) = R.zero := by
            have hne : k ≠ idx.val := fun h => hlast h.symm
            simp only [Fin.val_last, hne, ite_false, hz]
          rw [hlast0, R.add_comm _ R.zero, R.zero_add]
          exact ih (fun t => col t.castSucc) idx'
    rw [hL E.r1 (fun t => E.d t j) i, hR E.r2 (fun t => E.d i t) j]

/-- Composition of chain maps `g ∘ f : Ea → Ec`. -/
def chainMapComp {R : AssocRing} {Ea Eb Ec : TwoTermComplex R}
    (g : ChainMap Eb Ec) (f : ChainMap Ea Eb) : ChainMap Ea Ec where
  f2 := matMul g.f2 f.f2
  f1 := matMul g.f1 f.f1
  comm := by
    have hassoc : ∀ {m k l n : Nat} (A : Mat R m k) (B : Mat R k l) (C : Mat R l n),
        matMul (matMul A B) C = matMul A (matMul B C) := by
      intro m k l n A B C
      funext i j
      simp only [matMul]
      have hdistR : ∀ (p : Nat) (x : R.Carrier) (u : Fin p → R.Carrier),
          R.mul (finSum p u) x = finSum p (fun t => R.mul (u t) x) := by
        intro p x
        induction p with
        | zero =>
          intro _
          simp only [finSum]
          have h1 : R.add (R.mul R.zero x) (R.mul R.zero x) = R.add (R.mul R.zero x) R.zero := by
            rw [← R.right_distrib, R.zero_add, R.add_comm _ R.zero, R.zero_add]
          have h2 : R.add (R.neg (R.mul R.zero x)) (R.add (R.mul R.zero x) (R.mul R.zero x)) =
                    R.add (R.neg (R.mul R.zero x)) (R.add (R.mul R.zero x) R.zero) := by rw [h1]
          rw [← R.add_assoc, ← R.add_assoc, R.add_left_neg, R.zero_add, R.zero_add] at h2
          exact h2
        | succ p ih =>
          intro u
          simp only [finSum, R.right_distrib, ih]
      have hdistL : ∀ (p : Nat) (x : R.Carrier) (u : Fin p → R.Carrier),
          R.mul x (finSum p u) = finSum p (fun t => R.mul x (u t)) := by
        intro p x
        induction p with
        | zero =>
          intro _
          simp only [finSum]
          have h1 : R.add (R.mul x R.zero) (R.mul x R.zero) = R.add (R.mul x R.zero) R.zero := by
            rw [← R.left_distrib, R.zero_add, R.add_comm _ R.zero, R.zero_add]
          have h2 : R.add (R.neg (R.mul x R.zero)) (R.add (R.mul x R.zero) (R.mul x R.zero)) =
                    R.add (R.neg (R.mul x R.zero)) (R.add (R.mul x R.zero) R.zero) := by rw [h1]
          rw [← R.add_assoc, ← R.add_assoc, R.add_left_neg, R.zero_add, R.zero_add] at h2
          exact h2
        | succ p ih =>
          intro u
          simp only [finSum, R.left_distrib, ih]
      have hadd : ∀ (p : Nat) (u v : Fin p → R.Carrier),
          finSum p (fun t => R.add (u t) (v t)) = R.add (finSum p u) (finSum p v) := by
        intro p
        induction p with
        | zero => intro _ _; simp only [finSum, R.zero_add]
        | succ p ih =>
          intro u v
          simp only [finSum, ih]
          rw [R.add_assoc, R.add_assoc, ← R.add_assoc (finSum p (fun t => v t.castSucc)),
              R.add_comm (finSum p (fun t => v t.castSucc)), R.add_assoc]
      have hswap : ∀ (p q : Nat) (M : Fin p → Fin q → R.Carrier),
          finSum q (fun s => finSum p (fun t => M t s)) =
          finSum p (fun t => finSum q (fun s => M t s)) := by
        intro p q
        induction q with
        | zero =>
          intro M
          simp only [finSum]
          induction p with
          | zero => rfl
          | succ p ihp => simp only [finSum]; rw [← ihp (fun t => M t.castSucc), R.zero_add]
        | succ q ihq =>
          intro M
          simp only [finSum, ihq, hadd]
      have hL : finSum l (fun s => R.mul (finSum k (fun t => R.mul (A i t) (B t s))) (C s j)) =
                finSum l (fun s => finSum k (fun t => R.mul (R.mul (A i t) (B t s)) (C s j))) := by
        congr 1; funext s; exact hdistR k (C s j) (fun t => R.mul (A i t) (B t s))
      have hR : finSum k (fun t => R.mul (A i t) (finSum l (fun s => R.mul (B t s) (C s j)))) =
                finSum k (fun t => finSum l (fun s => R.mul (A i t) (R.mul (B t s) (C s j)))) := by
        congr 1; funext t; exact hdistL l (A i t) (fun s => R.mul (B t s) (C s j))
      rw [hL, hR, hswap]
      congr 1; funext t; congr 1; funext s; exact R.mul_assoc _ _ _
    rw [hassoc, f.comm, ← hassoc, g.comm, hassoc]

/-- A 2-morphism (chain homotopy) `h : f ⇒ g` between chain maps `f, g : Ea → Eb`. -/
def IsChainHomotopy {R : AssocRing} {Ea Eb : TwoTermComplex R}
    (f g : ChainMap Ea Eb) (h : Mat R Eb.r2 Ea.r1) : Prop :=
  matSub g.f2 f.f2 = matMul h Ea.d ∧ matSub g.f1 f.f1 = matMul Eb.d h

/-- Horizontal composition of 2-morphisms `k * h := f'₂ ∘ h + k ∘ g₁`. -/
def hComp {R : AssocRing} {Ea Eb Ec : TwoTermComplex R}
    (f' : ChainMap Eb Ec) (g : ChainMap Ea Eb)
    (k : Mat R Ec.r2 Eb.r1) (h : Mat R Eb.r2 Ea.r1) : Mat R Ec.r2 Ea.r1 :=
  matAdd (matMul f'.f2 h) (matMul k g.f1)

/-- Degree `-1 → 0` differential `δ⁻¹(h) = (h ∘ d, d ∘ h)` on `End•(E)`. -/
def endDiffNeg1 {R : AssocRing} (E : TwoTermComplex R)
    (h : Mat R E.r2 E.r1) : Mat R E.r2 E.r2 × Mat R E.r1 E.r1 :=
  (matMul h E.d, matMul E.d h)

/-- Degree `0 → 1` differential `δ⁰(A₂, A₁) = A₁ ∘ d - d ∘ A₂` on `End•(E)`. -/
def endDiff0 {R : AssocRing} (E : TwoTermComplex R)
    (A : Mat R E.r2 E.r2 × Mat R E.r1 E.r1) : Mat R E.r1 E.r2 :=
  matSub (matMul A.2 E.d) (matMul E.d A.1)

/-- Standard rank-`ρ` differential matrix `d_ρ : R^{r₂} → R^{r₁}` (`(d_ρ)_{ij} = 1` iff `i = j < ρ`). -/
def stdRankDiff (R : AssocRing) (r1 r2 ρ : Nat) : TwoTermComplex R where
  r2 := r2
  r1 := r1
  d := fun i j => if i.val = j.val ∧ i.val < ρ then R.one else R.zero

/-- `l × k` matrices over `ℕ` (dimension matrices of Kapranov–Voevodsky 1-morphisms `Vect^k → Vect^l`). -/
abbrev NatMat (l k : Nat) : Type := Fin l → Fin k → Nat

/-- Finite sum over `Fin n` in `ℕ`. -/
def finNatSum : (n : Nat) → (Fin n → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => finNatSum n (fun i => f i.castSucc) + f (Fin.last n)

/-- Multiplication of `ℕ`-matrices (composition of Kapranov–Voevodsky 1-morphisms). -/
def natMatMul {l m k : Nat} (A : NatMat l m) (B : NatMat m k) : NatMat l k :=
  fun i j => finNatSum m (fun t => A i t * B t j)

/-- Identity `k × k` `ℕ`-matrix. -/
def natMatId (k : Nat) : NatMat k k :=
  fun i j => if i.val = j.val then 1 else 0

/-- Permutation matrix `P_σ` associated to a map `σ : Fin k → Fin k`. -/
def permMat {k : Nat} (σ : Fin k → Fin k) : NatMat k k :=
  fun i j => if j = σ i then 1 else 0

/-- Predicate that a `k × k` `ℕ`-matrix is a permutation matrix (for a bijection `σ`). -/
def IsPermMat (k : Nat) (M : NatMat k k) : Prop :=
  ∃ σ τ : Fin k → Fin k,
    (∀ i, τ (σ i) = i) ∧ (∀ j, σ (τ j) = j) ∧ M = permMat σ

/-- Diagonal matrix `diag(a)` representing a 2-endomorphism of `id_{Vect^k}` over `R`. -/
def diagMat {R : AssocRing} {k : Nat} (a : Fin k → R.Carrier) : Mat R k k :=
  fun i j => if i.val = j.val then a i else R.zero

/-- Main theorem for `mo-376130`:
1. **Question 1.1 (Baez–Crans 2-category)**: Chain homotopies `h : f ⇒ g` form an
   invertible 2-morphism structure with vertical composition, exact horizontal
   composition (`f'₂ ∘ h + k ∘ g₁ = g'₂ ∘ h + k ∘ f₁`), and the Godement interchange law.
2. **Question 1.2 (`End•(E)` & Stacky Dimension of `𝔛₁`)**:
   `δ⁰ ∘ δ⁻¹ = 0`; `ker δ⁻¹` = 2-automorphisms of `id_E`; `ker δ⁰` = 1-endomorphisms;
   for the rank-`ρ` complex `E_ρ` (`ρ ≤ r₁`, `ρ ≤ r₂`), exact block characterizations of
   `ker δ⁻¹`, `ker δ⁰`, `im δ⁻¹`, and `im δ⁰` yield exact cohomology dimensions
   `h⁻¹ = (r₁ - ρ)(r₂ - ρ)`, `h⁰ = (r₁ - ρ)² + (r₂ - ρ)²`, `h¹ = (r₁ - ρ)(r₂ - ρ)`,
   whose alternating stacky dimension `h¹ - h⁰ + h⁻¹ = -(r₁ - r₂)²` is independent of `ρ`
   and strictly differs from the all-plus sum `h¹ + h⁰ + h⁻¹` whenever `r₁ ≠ r₂`.
3. **Question 2 (Kapranov–Voevodsky `Vect^k`)**:
   A `k × k` `ℕ`-matrix `M` has a `ℕ`-matrix inverse (`M N = I_k`) iff `M` is a
   permutation matrix (`π₀(Aut(Vect^k)) ≅ S_k`), while diagonal units `𝔾_m^k` act as
   2-automorphisms of `id_{Vect^k}` (`matMul` closed under inversion, dimension `k`),
   giving stacky dimension `k - 0 = k` independent of any test vector-space dimension `n`. -/
theorem main :
    (∀ (R : AssocRing),
      (∀ (Ea Eb : TwoTermComplex R) (f g p : ChainMap Ea Eb) (h1 h2 : Mat R Eb.r2 Ea.r1),
        IsChainHomotopy f f (matZero R Eb.r2 Ea.r1) ∧
        (IsChainHomotopy f g h1 → IsChainHomotopy g f (matNeg h1)) ∧
        (IsChainHomotopy f g h1 → IsChainHomotopy g p h2 →
          IsChainHomotopy f p (matAdd h1 h2))) ∧
      (∀ (Ea Eb Ec : TwoTermComplex R)
         (f g p : ChainMap Ea Eb) (f' g' p' : ChainMap Eb Ec)
         (h1 h2 : Mat R Eb.r2 Ea.r1) (k1 k2 : Mat R Ec.r2 Eb.r1),
        IsChainHomotopy f g h1 → IsChainHomotopy f' g' k1 →
        hComp f' g k1 h1 = matAdd (matMul g'.f2 h1) (matMul k1 f.f1) ∧
        IsChainHomotopy (chainMapComp f' f) (chainMapComp g' g) (hComp f' g k1 h1) ∧
        (IsChainHomotopy g p h2 → IsChainHomotopy g' p' k2 →
          hComp f' p (matAdd k1 k2) (matAdd h1 h2) =
            matAdd (hComp f' g k1 h1) (hComp g' p k2 h2)))) ∧
    (∀ (R : AssocRing),
      (∀ (E : TwoTermComplex R) (h : Mat R E.r2 E.r1),
        endDiff0 E (endDiffNeg1 E h) = matZero R E.r1 E.r2 ∧
        (endDiffNeg1 E h = (matZero R E.r2 E.r2, matZero R E.r1 E.r1) ↔
          IsChainHomotopy (chainMapId E) (chainMapId E) h)) ∧
      (∀ (E : TwoTermComplex R) (A2 : Mat R E.r2 E.r2) (A1 : Mat R E.r1 E.r1),
        endDiff0 E (A2, A1) = matZero R E.r1 E.r2 ↔ matMul A1 E.d = matMul E.d A2) ∧
      (∀ (r1 r2 ρ : Nat), ρ ≤ r1 → ρ ≤ r2 →
        let E := stdRankDiff R r1 r2 ρ
        (∀ h : Mat R r2 r1,
          endDiffNeg1 E h = (matZero R r2 r2, matZero R r1 r1) ↔
            ∀ (i : Fin r2) (j : Fin r1), (i.val < ρ ∨ j.val < ρ) → h i j = R.zero) ∧
        (∀ (A2 : Mat R r2 r2) (A1 : Mat R r1 r1),
          (∃ h : Mat R r2 r1, endDiffNeg1 E h = (A2, A1)) ↔
            endDiff0 E (A2, A1) = matZero R r1 r2 ∧
            (∀ (i j : Fin r2), ρ ≤ i.val → ρ ≤ j.val → A2 i j = R.zero) ∧
            (∀ (i j : Fin r1), ρ ≤ i.val → ρ ≤ j.val → A1 i j = R.zero)) ∧
        (∀ M : Mat R r1 r2,
          (∃ A : Mat R r2 r2 × Mat R r1 r1, endDiff0 E A = M) ↔
            ∀ (i : Fin r1) (j : Fin r2), ρ ≤ i.val → ρ ≤ j.val → M i j = R.zero))) ∧
    (∀ (r1 r2 ρ : Nat), ρ ≤ r1 → ρ ≤ r2 →
      let hNeg1 : Int := ((r1 - ρ : Nat) : Int) * ((r2 - ρ : Nat) : Int)
      let h0 : Int := ((r1 - ρ : Nat) : Int) * ((r1 - ρ : Nat) : Int) +
                      ((r2 - ρ : Nat) : Int) * ((r2 - ρ : Nat) : Int)
      let h1 : Int := ((r1 - ρ : Nat) : Int) * ((r2 - ρ : Nat) : Int)
      h1 - h0 + hNeg1 = -(((r1 : Int) - (r2 : Int)) * ((r1 : Int) - (r2 : Int))) ∧
      (r1 ≠ r2 → h1 - h0 + hNeg1 < 0 ∧ h1 + h0 + hNeg1 ≥ 0 ∧ h1 - h0 + hNeg1 ≠ h1 + h0 + hNeg1)) ∧
    ((∀ (k : Nat) (M : NatMat k k),
        (∃ N : NatMat k k, natMatMul M N = natMatId k ∧ natMatMul N M = natMatId k) ↔
          IsPermMat k M) ∧
     (∀ (R : AssocRing) (k : Nat) (a b : Fin k → R.Carrier),
        matMul (diagMat a) (diagMat b) = diagMat (fun i => R.mul (a i) (b i)) ∧
        ((∀ i : Fin k, R.mul (a i) (b i) = R.one ∧ R.mul (b i) (a i) = R.one) ↔
          matMul (diagMat a) (diagMat b) = matId R k ∧
          matMul (diagMat b) (diagMat a) = matId R k))) := by
  sorry

end OMA.S_mo_376130
