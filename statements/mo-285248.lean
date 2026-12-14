import Mathlib.Tactic.Ring

namespace OMA.S_mo_285248

/-!
# Characteristic Classes of Flat Principal Bundles over Closed Oriented Surfaces (MO 285248)

Let `G` be a connected Lie group with universal covering central extension
`1 → π₁(G) → Gtilde → G → 1`, and let `Σ_g` be a closed oriented surface of genus `g`
with fundamental group presentation `π₁(Σ_g) = ⟨a₁, b₁, ..., a_g, b_g | ∏ [aᵢ, bᵢ] = 1⟩`.
Given a representation `β : π₁(Σ_g) → G`, the characteristic class
`c(Σ̃_g ×_β G) ∈ H²(Σ_g, π₁(G)) ≅ π₁(G)` is computed by lifting each `β(aᵢ), β(bᵢ)`
to arbitrary elements `atildeᵢ, btildeᵢ ∈ Gtilde` and forming the commutator product
`∏ᵢ [atildeᵢ, btildeᵢ] ∈ ker(Gtilde → G) = π₁(G)`.

We formalize:
1. Existence, uniqueness, universal central extension (`Γ_g`) characterization,
   lifting criterion (`c = 1`), and exact group-cohomological 2-cocycle evaluation
   `⟨β*[E], [Σ_g]⟩ = c` on the explicit fundamental 2-cycle `[Σ_g]` (with coboundary vanishing).
2. Conjugation invariance, functoriality under central extension morphisms, additivity under
   connected sum `Σ_{g₁} # Σ_{g₂}`, invariance under handle Dehn twists, and inversion under
   orientation reversal.
3. Concrete realization for `1 → {±1} → S³(ℚ) → SO(3, ℚ)` via unit quaternions and the
   adjoint representation, realizing both Stiefel-Whitney classes `w₂ = 0` and `w₂ = 1`
   on every closed oriented surface of genus `g ≥ 1`.
-/

/-- Group commutator `[x, y] = x y x⁻¹ y⁻¹`. -/
def commutator {G : Type*} [Group G] (x y : G) : G :=
  x * y * x⁻¹ * y⁻¹

/-- Ordered product of commutators `∏_{i=0}^{g-1} [a_i, b_i]`. -/
def commProd {G : Type*} [Group G] : (g : Nat) → (Fin g → G) → (Fin g → G) → G
  | 0, _, _ => 1
  | g + 1, a, b =>
      commProd g (fun i => a i.castSucc) (fun i => b i.castSucc) *
        commutator (a (Fin.last g)) (b (Fin.last g))

/-- A central group extension `1 → ker(p) → Gtilde → G → 1`, modeling the universal cover
`1 → π₁(G) → Gtilde → G → 1` of a connected Lie group `G`. -/
structure CentralExtension (Gtilde G : Type*) [Group Gtilde] [Group G] where
  p : Gtilde →* G
  surj : ∀ y : G, ∃ x : Gtilde, p x = y
  central_ker : ∀ z : Gtilde, p z = 1 → ∀ x : Gtilde, z * x = x * z

/-- A surface group representation `β : π₁(Σ_g) → G` given by the images of a canonical
symplectic basis `(a₁, b₁, ..., a_g, b_g)` satisfying `∏ [aᵢ, bᵢ] = 1`. -/
structure SurfaceRep (g : Nat) (G : Type*) [Group G] where
  a : Fin g → G
  b : Fin g → G
  rel : commProd g a b = 1

/-- The Atiyah-Bott / Milnor-Wood characteristic class predicate:
`c ∈ ker(E.p)` equals `∏ [atildeᵢ, btildeᵢ]` for every lift `(atilde, btilde)` of `β` to `Gtilde`. -/
def IsCharClass {Gtilde G : Type*} [Group Gtilde] [Group G]
    (E : CentralExtension Gtilde G) {g : Nat} (β : SurfaceRep g G) (c : Gtilde) : Prop :=
  E.p c = 1 ∧
    ∀ (atilde btilde : Fin g → Gtilde),
      (∀ i, E.p (atilde i) = β.a i) → (∀ i, E.p (btilde i) = β.b i) → commProd g atilde btilde = c

/-- A lift of `β : π₁(Σ_g) → G` to a homomorphism `β̂ : Γ_g → Gtilde` from the universal
central extension `Γ_g = ⟨Aᵢ, Bᵢ | [J, Aᵢ] = [J, Bᵢ] = 1, J = ∏ [Aᵢ, Bᵢ]⟩`. -/
structure UniversalExtLift {Gtilde G : Type*} [Group Gtilde] [Group G]
    (E : CentralExtension Gtilde G) {g : Nat} (β : SurfaceRep g G) where
  atilde : Fin g → Gtilde
  btilde : Fin g → Gtilde
  covers_a : ∀ i, E.p (atilde i) = β.a i
  covers_b : ∀ i, E.p (btilde i) = β.b i
  central_a : ∀ i, commProd g atilde btilde * atilde i = atilde i * commProd g atilde btilde
  central_b : ∀ i, commProd g atilde btilde * btilde i = btilde i * commProd g atilde btilde

/-- The normalized 2-cocycle `ω_s(x, y) = s(x) s(y) s(xy)⁻¹` of a section `s : G → Gtilde`. -/
def sectionCocycle {Gtilde G : Type*} [Group Gtilde] [Group G]
    (s : G → Gtilde) (x y : G) : Gtilde :=
  s x * s y * (s (x * y))⁻¹

/-- The 2-coboundary `(δf)(x, y) = f(y) f(xy)⁻¹ f(x)` of a 1-cochain `f : G → Gtilde`. -/
def coboundary2 {Gtilde G : Type*} [Group Gtilde] [Group G]
    (f : G → Gtilde) (x y : G) : Gtilde :=
  f y * (f (x * y))⁻¹ * f x

/-- The `4g`-letter boundary word `a₁, b₁, a₁⁻¹, b₁⁻¹, ..., a_g, b_g, a_g⁻¹, b_g⁻¹`
of the fundamental `4g`-gon of `Σ_g`. -/
def boundaryWord {G : Type*} [Group G] : (g : Nat) → (Fin g → G) → (Fin g → G) → List G
  | 0, _, _ => []
  | g + 1, a, b =>
      boundaryWord g (fun i => a i.castSucc) (fun i => b i.castSucc) ++
        [a (Fin.last g), b (Fin.last g), (a (Fin.last g))⁻¹, (b (Fin.last g))⁻¹]

/-- Evaluation of a 2-cochain `ω` along the prefix bar 2-chain `∑ [acc·w₁⋯w_{k-1} | w_k]`. -/
def barPrefixEval {Gtilde G : Type*} [Group Gtilde] [Group G]
    (ω : G → G → Gtilde) (acc : G) : List G → Gtilde
  | [] => 1
  | x :: xs => ω acc x * barPrefixEval ω (acc * x) xs

/-- Product of inverse-pair 2-simplices `∏ᵢ (ω(aᵢ, aᵢ⁻¹) · ω(bᵢ, bᵢ⁻¹))`. -/
def invPairEval {Gtilde G : Type*} [Group Gtilde] [Group G]
    (ω : G → G → Gtilde) : (g : Nat) → (Fin g → G) → (Fin g → G) → Gtilde
  | 0, _, _ => 1
  | g + 1, a, b =>
      invPairEval ω g (fun i => a i.castSucc) (fun i => b i.castSucc) *
        (ω (a (Fin.last g)) (a (Fin.last g))⁻¹ * ω (b (Fin.last g)) (b (Fin.last g))⁻¹)

/-- Evaluation of a 2-cochain `ω` on the fundamental 2-cycle
`[Σ_g] = ∑_{k=1}^{4g-1} [w₁⋯w_k | w_{k+1}] - ∑_{i=1}^g ([aᵢ | aᵢ⁻¹] + [bᵢ | bᵢ⁻¹])`
in the normalized bar complex of `π₁(Σ_g)`. -/
def fundamentalCycleEval {Gtilde G : Type*} [Group Gtilde] [Group G]
    (ω : G → G → Gtilde) {g : Nat} (β : SurfaceRep g G) : Gtilde :=
  barPrefixEval ω 1 (boundaryWord g β.a β.b) * (invPairEval ω g β.a β.b)⁻¹

/-- Part 1: General Atiyah-Bott / Milnor-Wood formula, universal central extension
characterization, lifting criterion, and exact 2-cocycle pairing on `[Σ_g]`. -/
def Part1 : Prop :=
  ∀ {Gtilde G : Type} [Group Gtilde] [Group G]
    (E : CentralExtension Gtilde G) (g : Nat) (β : SurfaceRep g G),
    (∃! c : Gtilde, IsCharClass E β c) ∧
    (∀ c : Gtilde, IsCharClass E β c →
      (Nonempty (UniversalExtLift E β) ∧
        ∀ L : UniversalExtLift E β, commProd g L.atilde L.btilde = c) ∧
      ((∃ betaTilde : SurfaceRep g Gtilde,
          (∀ i, E.p (betaTilde.a i) = β.a i) ∧ (∀ i, E.p (betaTilde.b i) = β.b i)) ↔ c = 1) ∧
      (∀ s : G → Gtilde, (∀ x, E.p (s x) = x) → s 1 = 1 →
        (∀ x y, E.p (sectionCocycle s x y) = 1) ∧
        (∀ x y z, sectionCocycle s x y * sectionCocycle s (x * y) z =
          sectionCocycle s y z * sectionCocycle s x (y * z)) ∧
        fundamentalCycleEval (sectionCocycle s) β = c) ∧
      (∀ f : G → Gtilde, f 1 = 1 → (∀ x, E.p (f x) = 1) →
        fundamentalCycleEval (coboundary2 f) β = 1))

/-- Part 2: Conjugation invariance, functoriality under morphisms of central extensions,
additivity under connected sum `Σ_{g₁} # Σ_{g₂}`, invariance under handle Dehn twists,
and inversion under orientation reversal. -/
def Part2 : Prop :=
  (∀ {Gtilde G : Type} [Group Gtilde] [Group G]
    (E : CentralExtension Gtilde G) (g : Nat) (β : SurfaceRep g G) (c : Gtilde) (h : G),
    IsCharClass E β c →
    ∃ β' : SurfaceRep g G,
      (∀ i, β'.a i = h * β.a i * h⁻¹) ∧
      (∀ i, β'.b i = h * β.b i * h⁻¹) ∧
      IsCharClass E β' c) ∧
  (∀ {Gtilde₁ G₁ Gtilde₂ G₂ : Type} [Group Gtilde₁] [Group G₁] [Group Gtilde₂] [Group G₂]
    (E₁ : CentralExtension Gtilde₁ G₁) (E₂ : CentralExtension Gtilde₂ G₂)
    (φtilde : Gtilde₁ →* Gtilde₂) (φ : G₁ →* G₂),
    (∀ x, E₂.p (φtilde x) = φ (E₁.p x)) →
    ∀ (g : Nat) (β : SurfaceRep g G₁) (c : Gtilde₁),
    IsCharClass E₁ β c →
    ∃ β' : SurfaceRep g G₂,
      (∀ i, β'.a i = φ (β.a i)) ∧
      (∀ i, β'.b i = φ (β.b i)) ∧
      IsCharClass E₂ β' (φtilde c)) ∧
  (∀ {Gtilde G : Type} [Group Gtilde] [Group G]
    (E : CentralExtension Gtilde G) (g₁ g₂ : Nat)
    (β₁ : SurfaceRep g₁ G) (β₂ : SurfaceRep g₂ G) (c₁ c₂ : Gtilde),
    IsCharClass E β₁ c₁ → IsCharClass E β₂ c₂ →
    ∃ β : SurfaceRep (g₁ + g₂) G,
      (∀ i : Fin g₁, β.a (Fin.castAdd g₂ i) = β₁.a i ∧ β.b (Fin.castAdd g₂ i) = β₁.b i) ∧
      (∀ j : Fin g₂, β.a (Fin.natAdd g₁ j) = β₂.a j ∧ β.b (Fin.natAdd g₁ j) = β₂.b j) ∧
      IsCharClass E β (c₁ * c₂)) ∧
  (∀ {Gtilde G : Type} [Group Gtilde] [Group G]
    (E : CentralExtension Gtilde G) (g : Nat) (β : SurfaceRep g G) (c : Gtilde) (k : Fin g),
    IsCharClass E β c →
    (∃ β₁ : SurfaceRep g G,
      (∀ i, β₁.a i = if i = k then β.a i * β.b i else β.a i) ∧
      (∀ i, β₁.b i = β.b i) ∧
      IsCharClass E β₁ c) ∧
    (∃ β₂ : SurfaceRep g G,
      (∀ i, β₂.a i = β.a i) ∧
      (∀ i, β₂.b i = if i = k then β.b i * β.a i else β.b i) ∧
      IsCharClass E β₂ c)) ∧
  (∀ {Gtilde G : Type} [Group Gtilde] [Group G]
    (E : CentralExtension Gtilde G) (g : Nat) (β : SurfaceRep g G) (c : Gtilde),
    IsCharClass E β c →
    ∃ βrev : SurfaceRep g G,
      (∀ i : Fin g, βrev.a i = β.b i.rev ∧ βrev.b i = β.a i.rev) ∧
      IsCharClass E βrev c⁻¹)

/-- Rational unit quaternions `S³(ℚ) = {w + xi + yj + zk ∈ ℚ⁴ | w² + x² + y² + z² = 1}`,
the rational points of `Spin(3) ≅ SU(2)`. -/
structure UnitQuat where
  w : Rat
  x : Rat
  y : Rat
  z : Rat
  norm_sq : w * w + x * x + y * y + z * z = 1

/-- Hamilton identity quaternion `1`. -/
def qOne : UnitQuat := ⟨1, 0, 0, 0, by ring⟩

/-- Central element `-1 ∈ S³(ℚ)`. -/
def qNegOne : UnitQuat := ⟨-1, 0, 0, 0, by ring⟩

/-- Hamilton multiplication on `UnitQuat`. -/
def qMul (p q : UnitQuat) : UnitQuat where
  w := p.w * q.w - p.x * q.x - p.y * q.y - p.z * q.z
  x := p.w * q.x + p.x * q.w + p.y * q.z - p.z * q.y
  y := p.w * q.y - p.x * q.z + p.y * q.w + p.z * q.x
  z := p.w * q.z + p.x * q.y - p.y * q.x + p.z * q.w
  norm_sq := by
    have hp := p.norm_sq
    have hq := q.norm_sq
    calc
      (p.w * q.w - p.x * q.x - p.y * q.y - p.z * q.z) *
          (p.w * q.w - p.x * q.x - p.y * q.y - p.z * q.z) +
        (p.w * q.x + p.x * q.w + p.y * q.z - p.z * q.y) *
          (p.w * q.x + p.x * q.w + p.y * q.z - p.z * q.y) +
        (p.w * q.y - p.x * q.z + p.y * q.w + p.z * q.x) *
          (p.w * q.y - p.x * q.z + p.y * q.w + p.z * q.x) +
        (p.w * q.z + p.x * q.y - p.y * q.x + p.z * q.w) *
          (p.w * q.z + p.x * q.y - p.y * q.x + p.z * q.w)
          = (p.w * p.w + p.x * p.x + p.y * p.y + p.z * p.z) *
              (q.w * q.w + q.x * q.x + q.y * q.y + q.z * q.z) := by ring
      _ = 1 * 1 := by rw [hp, hq]
      _ = 1 := by ring

/-- Quaternion conjugate (inverse on `S³(ℚ)`). -/
def qInv (q : UnitQuat) : UnitQuat where
  w := q.w
  x := -q.x
  y := -q.y
  z := -q.z
  norm_sq := by
    have hq := q.norm_sq
    calc
      q.w * q.w + -q.x * -q.x + -q.y * -q.y + -q.z * -q.z
          = q.w * q.w + q.x * q.x + q.y * q.y + q.z * q.z := by ring
      _ = 1 := hq

instance : Group UnitQuat where
  mul := qMul
  one := qOne
  inv := qInv
  mul_assoc a b c := by
    change qMul (qMul a b) c = qMul a (qMul b c)
    rcases a with ⟨aw, ax, ay, az, _⟩
    rcases b with ⟨bw, bx, by_, bz, _⟩
    rcases c with ⟨cw, cx, cy, cz, _⟩
    simp only [qMul, UnitQuat.mk.injEq]
    refine ⟨by ring, by ring, by ring, by ring⟩
  one_mul a := by
    change qMul qOne a = a
    rcases a with ⟨aw, ax, ay, az, _⟩
    simp only [qMul, qOne, UnitQuat.mk.injEq]
    refine ⟨by ring, by ring, by ring, by ring⟩
  mul_one a := by
    change qMul a qOne = a
    rcases a with ⟨aw, ax, ay, az, _⟩
    simp only [qMul, qOne, UnitQuat.mk.injEq]
    refine ⟨by ring, by ring, by ring, by ring⟩
  inv_mul_cancel a := by
    change qMul (qInv a) a = qOne
    rcases a with ⟨aw, ax, ay, az, h⟩
    simp only [qMul, qInv, qOne, UnitQuat.mk.injEq]
    refine ⟨?_, by ring, by ring, by ring⟩
    calc
      aw * aw - -ax * ax - -ay * ay - -az * az = aw * aw + ax * ax + ay * ay + az * az := by ring
      _ = 1 := h

/-- Explicit `3 × 3` rational matrices. -/
structure Mat3 where
  m00 : Rat
  m01 : Rat
  m02 : Rat
  m10 : Rat
  m11 : Rat
  m12 : Rat
  m20 : Rat
  m21 : Rat
  m22 : Rat

/-- `3 × 3` identity matrix. -/
def matOne : Mat3 := ⟨1, 0, 0, 0, 1, 0, 0, 0, 1⟩

/-- `3 × 3` matrix multiplication. -/
def matMul (A B : Mat3) : Mat3 where
  m00 := A.m00 * B.m00 + A.m01 * B.m10 + A.m02 * B.m20
  m01 := A.m00 * B.m01 + A.m01 * B.m11 + A.m02 * B.m21
  m02 := A.m00 * B.m02 + A.m01 * B.m12 + A.m02 * B.m22
  m10 := A.m10 * B.m00 + A.m11 * B.m10 + A.m12 * B.m20
  m11 := A.m10 * B.m01 + A.m11 * B.m11 + A.m12 * B.m21
  m12 := A.m10 * B.m02 + A.m11 * B.m12 + A.m12 * B.m22
  m20 := A.m20 * B.m00 + A.m21 * B.m10 + A.m22 * B.m20
  m21 := A.m20 * B.m01 + A.m21 * B.m11 + A.m22 * B.m21
  m22 := A.m20 * B.m02 + A.m21 * B.m12 + A.m22 * B.m22

/-- `3 × 3` matrix transpose. -/
def matTranspose (A : Mat3) : Mat3 :=
  ⟨A.m00, A.m10, A.m20, A.m01, A.m11, A.m21, A.m02, A.m12, A.m22⟩

/-- `3 × 3` determinant. -/
def matDet (A : Mat3) : Rat :=
  A.m00 * (A.m11 * A.m22 - A.m12 * A.m21) -
  A.m01 * (A.m10 * A.m22 - A.m12 * A.m20) +
  A.m02 * (A.m10 * A.m21 - A.m11 * A.m20)

/-- The adjoint rotation `Ad : S³(ℚ) → SO(3, ℚ)` sending `q` to the matrix of
`v ↦ q v q⁻¹` on pure imaginary quaternions. -/
def so3Ad (q : UnitQuat) : Mat3 where
  m00 := 1 - 2 * (q.y * q.y + q.z * q.z)
  m01 := 2 * (q.x * q.y - q.w * q.z)
  m02 := 2 * (q.x * q.z + q.w * q.y)
  m10 := 2 * (q.x * q.y + q.w * q.z)
  m11 := 1 - 2 * (q.x * q.x + q.z * q.z)
  m12 := 2 * (q.y * q.z - q.w * q.x)
  m20 := 2 * (q.x * q.z - q.w * q.y)
  m21 := 2 * (q.y * q.z + q.w * q.x)
  m22 := 1 - 2 * (q.x * q.x + q.y * q.y)

/-- The image `Ad(S³(ℚ)) ⊆ SO(3, ℚ)` of the spin double cover. -/
abbrev SO3SpinImage := { M : Mat3 // ∃ q : UnitQuat, so3Ad q = M }

/-- Part 3: Concrete realization of `1 → {±1} → S³(ℚ) → SO(3, ℚ)` via `so3Ad`,
with orthogonality, unit determinant, exact kernel `{±1}`, and realization of both
Stiefel-Whitney classes `w₂ = 0` (lifts to `S³`) and `w₂ = 1` (does not lift to `S³`)
on every closed oriented surface of genus `g ≥ 1`. -/
def Part3 : Prop :=
  (∀ q : UnitQuat,
    matMul (matTranspose (so3Ad q)) (so3Ad q) = matOne ∧ matDet (so3Ad q) = 1) ∧
  (∃ (_ : Group SO3SpinImage) (E : CentralExtension UnitQuat SO3SpinImage),
    (∀ A B : SO3SpinImage, (A * B).val = matMul A.val B.val) ∧
    ((1 : SO3SpinImage).val = matOne) ∧
    (∀ A : SO3SpinImage, (A⁻¹).val = matTranspose A.val) ∧
    (∀ q : UnitQuat, (E.p q).val = so3Ad q) ∧
    qNegOne ≠ qOne ∧
    (∀ q : UnitQuat, E.p q = 1 ↔ q = qOne ∨ q = qNegOne) ∧
    ∀ g : Nat, 1 ≤ g →
      (∃ β₀ : SurfaceRep g SO3SpinImage,
        IsCharClass E β₀ qOne ∧
        ∃ betaTilde₀ : SurfaceRep g UnitQuat,
          (∀ i, E.p (betaTilde₀.a i) = β₀.a i) ∧ (∀ i, E.p (betaTilde₀.b i) = β₀.b i)) ∧
      (∃ β₁ : SurfaceRep g SO3SpinImage,
        IsCharClass E β₁ qNegOne ∧
        ¬ ∃ betaTilde₁ : SurfaceRep g UnitQuat,
          (∀ i, E.p (betaTilde₁.a i) = β₁.a i) ∧ (∀ i, E.p (betaTilde₁.b i) = β₁.b i)))

theorem main : Part1 ∧ Part2 ∧ Part3 := by
  sorry

end OMA.S_mo_285248
