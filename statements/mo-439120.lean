import Mathlib.Data.Int.Basic

/-!
# Polytope Duality and Poincaré Duality (`mo-439120`)

Every finite `n`-dimensional polytopal incidence complex `P` (a finite graded poset with
the Eulerian diamond property and a cellular `±1` incidence function satisfying `∂² = 0`,
such as the boundary complex of any convex `(n+1)`-polytope) admits a canonical dual
polytopal complex `P*` obtained by order reversal `dim*(x) = n - dim(x)` and transposed
incidence `ε*(x, y) = ε(y, x)`.

We formalize four tightly coupled facets of deducing Poincaré duality from polytope duality:
1. **Polytopal Poincaré Duality**: For every abelian group `G` and every degree `k : Int`,
   there are canonical abelian group isomorphisms
   `H_k(P; G) ≅ H^(n - k)(P*; G)` and `H^k(P; G) ≅ H_(n - k)(P*; G)`
   between the cellular homology of `P` and the cellular cohomology of its dual `P*`.
2. **Barycentric Subdivision and Dual-Cell Realization**: Chain reversal is a
   dimension-preserving isomorphism between the order complexes `Δ(P)` and `Δ(P*)` sending
   each dual cell `D(σ)` (chains of faces containing `σ`) bijectively onto the closed dual
   face `σ*` (chains of dual faces contained in `σ`).
3. **Face-Vector Reversal and Euler Characteristic Duality**:
   `f_k(P*) = f_{n - k}(P)` for `k ≤ n`, and `χ(P*) = (-1)^n χ(P)`.
4. **Non-Self-Dual 3-Polytope Witness (Cube vs. Octahedron)**:
   The boundary of the 3-cube `Q` has `f(Q) = (8, 12, 6)`, `f(Q*) = (6, 12, 8)`,
   `χ(Q) = χ(Q*) = 2`, and over `ℤ`:
   `H_0(Q; ℤ) ≅ ℤ ≅ H^2(Q*; ℤ)`, `H_1(Q; ℤ) ≅ 0 ≅ H^1(Q*; ℤ)`,
   `H_2(Q; ℤ) ≅ ℤ ≅ H^0(Q*; ℤ)`.
-/

namespace OMA.S_mo_439120

/-- An explicit abelian group structure on a carrier type `A`. -/
structure AbGroup (A : Type) where
  zero : A
  add : A → A → A
  neg : A → A
  add_assoc : ∀ a b c : A, add (add a b) c = add a (add b c)
  add_comm : ∀ a b : A, add a b = add b a
  zero_add : ∀ a : A, add zero a = a
  add_left_neg : ∀ a : A, add (neg a) a = zero

/-- A homomorphism of abelian groups. -/
structure AbGroupHom {A B : Type} (G : AbGroup A) (H : AbGroup B) where
  toFun : A → B
  map_add : ∀ x y : A, toFun (G.add x y) = H.add (toFun x) (toFun y)

/-- An isomorphism of abelian groups. -/
structure AbGroupIso {A B : Type} (G : AbGroup A) (H : AbGroup B) where
  toHom : AbGroupHom G H
  invHom : AbGroupHom H G
  left_inv : ∀ x : A, invHom.toFun (toHom.toFun x) = x
  right_inv : ∀ y : B, toHom.toFun (invHom.toFun y) = y

/-- The additive group of integers. -/
def zAbGroup : AbGroup Int where
  zero := 0
  add := Int.add
  neg := Int.neg
  add_assoc := Int.add_assoc
  add_comm := Int.add_comm
  zero_add := Int.zero_add
  add_left_neg := Int.add_left_neg

/-- The trivial one-element abelian group. -/
def unitAbGroup : AbGroup Unit where
  zero := ()
  add := fun _ _ => ()
  neg := fun _ => ()
  add_assoc := fun _ _ _ => rfl
  add_comm := fun _ _ => rfl
  zero_add := fun _ => rfl
  add_left_neg := fun _ => rfl

/-- Natural-number scalar multiplication in an abelian group. -/
def natSmul {A : Type} (G : AbGroup A) : Nat → A → A
  | 0, _ => G.zero
  | n + 1, x => G.add x (natSmul G n x)

/-- Integer scalar multiplication in an abelian group. -/
def zSmul {A : Type} (G : AbGroup A) : Int → A → A
  | Int.ofNat n, x => natSmul G n x
  | Int.negSucc n, x => G.neg (natSmul G (n + 1) x)

/-- Finite sum of a list of elements in an abelian group. -/
def listSum {A : Type} (G : AbGroup A) : List A → A
  | [] => G.zero
  | x :: xs => G.add x (listSum G xs)

/-- A finite `n`-dimensional polytopal incidence complex: a finite graded poset with
the Eulerian diamond property and a cellular `±1` incidence function satisfying `∂² = 0`. -/
structure PolytopalComplex (n : Nat) where
  Face : Type
  faces : List Face
  faces_nodup : faces.Nodup
  faces_complete : ∀ x : Face, x ∈ faces
  dim : Face → Nat
  dim_le : ∀ x : Face, dim x ≤ n
  le : Face → Face → Prop
  le_refl : ∀ x : Face, le x x
  le_antisymm : ∀ x y : Face, le x y → le y x → x = y
  le_trans : ∀ x y z : Face, le x y → le y z → le x z
  le_dim : ∀ x y : Face, le x y → dim x ≤ dim y
  inc : Face → Face → Int
  inc_support : ∀ x y : Face, inc x y ≠ 0 → dim x = dim y + 1 ∧ le y x
  inc_unit : ∀ x y : Face, dim x = dim y + 1 → le y x → inc x y = 1 ∨ inc x y = -1
  inc_sq_zero : ∀ x y : Face,
    listSum zAbGroup (faces.map (fun z => inc x z * inc z y)) = 0
  diamond : ∀ x y : Face, dim x = dim y + 2 → le y x →
    ∃ z₁ z₂ : Face, z₁ ≠ z₂ ∧
      ∀ z : Face, (dim z = dim y + 1 ∧ le y z ∧ le z x) ↔ (z = z₁ ∨ z = z₂)

/-- The dual polytopal complex `P*` obtained by reversing the face poset, replacing
`dim(x)` with `n - dim(x)`, and transposing the cellular incidence function. -/
def dualComplex {n : Nat} (P : PolytopalComplex n) : PolytopalComplex n where
  Face := P.Face
  faces := P.faces
  faces_nodup := P.faces_nodup
  faces_complete := P.faces_complete
  dim := fun x => n - P.dim x
  dim_le := fun x => Nat.sub_le n (P.dim x)
  le := fun x y => P.le y x
  le_refl := P.le_refl
  le_antisymm := fun x y hxy hyx => P.le_antisymm x y hyx hxy
  le_trans := fun x y z hxy hyz => P.le_trans z y x hyz hxy
  le_dim := fun x y hxy => Nat.sub_le_sub_left (P.le_dim y x hxy) n
  inc := fun x y => P.inc y x
  inc_support := fun x y hne => by
    have h := P.inc_support y x hne
    have hle := P.dim_le y
    exact ⟨by omega, h.2⟩
  inc_unit := fun x y hdim hle => by
    have hx := P.dim_le x
    have hy := P.dim_le y
    exact P.inc_unit y x (by omega) hle
  inc_sq_zero := fun x y => by
    have h := P.inc_sq_zero y x
    have hmap : P.faces.map (fun z => P.inc z x * P.inc y z) =
        P.faces.map (fun z => P.inc y z * P.inc z x) := by
      congr 1; funext z; exact Int.mul_comm (P.inc z x) (P.inc y z)
    rw [hmap]
    exact h
  diamond := fun x y hdim hle => by
    have hx := P.dim_le x
    have hy := P.dim_le y
    obtain ⟨z₁, z₂, hne, hspec⟩ := P.diamond y x (by omega) hle
    refine ⟨z₁, z₂, hne, fun z => ?_⟩
    have hz := P.dim_le z
    constructor
    · intro ⟨hdz, hzy, hxz⟩
      exact (hspec z).mp ⟨by omega, hxz, hzy⟩
    · intro h
      have ⟨hdz, hxz, hzy⟩ := (hspec z).mpr h
      exact ⟨by omega, hzy, hxz⟩

/-- Cellular boundary operator on `G`-valued functions on faces of `P`. -/
def boundaryFn {n : Nat} {A : Type} (P : PolytopalComplex n) (G : AbGroup A)
    (c : P.Face → A) (y : P.Face) : A :=
  listSum G (P.faces.map (fun x => zSmul G (P.inc x y) (c x)))

/-- Cellular coboundary operator on `G`-valued functions on faces of `P`. -/
def coboundaryFn {n : Nat} {A : Type} (P : PolytopalComplex n) (G : AbGroup A)
    (c : P.Face → A) (x : P.Face) : A :=
  listSum G (P.faces.map (fun y => zSmul G (P.inc x y) (c y)))

/-- Support predicate for cellular `k`-chains and `k`-cochains. -/
def IsChain {n : Nat} {A : Type} (P : PolytopalComplex n) (G : AbGroup A)
    (k : Int) (c : P.Face → A) : Prop :=
  ∀ x : P.Face, (P.dim x : Int) ≠ k → c x = G.zero

/-- Cellular `k`-cycles: `k`-chains with vanishing boundary. -/
def IsCycle {n : Nat} {A : Type} (P : PolytopalComplex n) (G : AbGroup A)
    (k : Int) (c : P.Face → A) : Prop :=
  IsChain P G k c ∧ ∀ y : P.Face, boundaryFn P G c y = G.zero

/-- Cellular `k`-boundaries: `k`-chains in the image of `∂_{k+1}`. -/
def IsBoundary {n : Nat} {A : Type} (P : PolytopalComplex n) (G : AbGroup A)
    (k : Int) (c : P.Face → A) : Prop :=
  IsChain P G k c ∧ ∃ b : P.Face → A, IsChain P G (k + 1) b ∧ ∀ y : P.Face, boundaryFn P G b y = c y

/-- Homology equivalence relation on `k`-cycles: difference is a `k`-boundary. -/
def HomologyRel {n : Nat} {A : Type} (P : PolytopalComplex n) (G : AbGroup A)
    (k : Int) (c₁ c₂ : { c : P.Face → A // IsCycle P G k c }) : Prop :=
  IsBoundary P G k (fun x => G.add (c₁.1 x) (G.neg (c₂.1 x)))

/-- Cellular homology `H_k(P; G) = Z_k(P; G) / B_k(P; G)`. -/
def Homology {n : Nat} {A : Type} (P : PolytopalComplex n) (G : AbGroup A) (k : Int) : Type :=
  Quot (HomologyRel P G k)

/-- Cellular `k`-cocycles: `k`-cochains with vanishing coboundary. -/
def IsCocycle {n : Nat} {A : Type} (P : PolytopalComplex n) (G : AbGroup A)
    (k : Int) (c : P.Face → A) : Prop :=
  IsChain P G k c ∧ ∀ x : P.Face, coboundaryFn P G c x = G.zero

/-- Cellular `k`-coboundaries: `k`-cochains in the image of `δ^{k-1}`. -/
def IsCoboundary {n : Nat} {A : Type} (P : PolytopalComplex n) (G : AbGroup A)
    (k : Int) (c : P.Face → A) : Prop :=
  IsChain P G k c ∧ ∃ b : P.Face → A, IsChain P G (k - 1) b ∧ ∀ x : P.Face, coboundaryFn P G b x = c x

/-- Cohomology equivalence relation on `k`-cocycles: difference is a `k`-coboundary. -/
def CohomologyRel {n : Nat} {A : Type} (P : PolytopalComplex n) (G : AbGroup A)
    (k : Int) (c₁ c₂ : { c : P.Face → A // IsCocycle P G k c }) : Prop :=
  IsCoboundary P G k (fun x => G.add (c₁.1 x) (G.neg (c₂.1 x)))

/-- Cellular cohomology `H^k(P; G) = Z^k(P; G) / B^k(P; G)`. -/
def Cohomology {n : Nat} {A : Type} (P : PolytopalComplex n) (G : AbGroup A) (k : Int) : Type :=
  Quot (CohomologyRel P G k)

/-- Specification that an `AbGroup` on `Homology P G k` is the canonical quotient group
whose zero is the class of the zero cycle and whose addition is pointwise cycle addition. -/
def IsCanonicalHomologyGroup {n : Nat} {A : Type} (P : PolytopalComplex n) (G : AbGroup A)
    (k : Int) (H : AbGroup (Homology P G k)) : Prop :=
  (∀ z : { c : P.Face → A // IsCycle P G k c }, (∀ x, z.1 x = G.zero) → H.zero = Quot.mk _ z) ∧
  (∀ a b s : { c : P.Face → A // IsCycle P G k c },
    (∀ x, s.1 x = G.add (a.1 x) (b.1 x)) → H.add (Quot.mk _ a) (Quot.mk _ b) = Quot.mk _ s)

/-- Specification that an `AbGroup` on `Cohomology P G k` is the canonical quotient group
whose zero is the class of the zero cocycle and whose addition is pointwise cocycle addition. -/
def IsCanonicalCohomologyGroup {n : Nat} {A : Type} (P : PolytopalComplex n) (G : AbGroup A)
    (k : Int) (H : AbGroup (Cohomology P G k)) : Prop :=
  (∀ z : { c : P.Face → A // IsCocycle P G k c }, (∀ x, z.1 x = G.zero) → H.zero = Quot.mk _ z) ∧
  (∀ a b s : { c : P.Face → A // IsCocycle P G k c },
    (∀ x, s.1 x = G.add (a.1 x) (b.1 x)) → H.add (Quot.mk _ a) (Quot.mk _ b) = Quot.mk _ s)

/-- A strictly increasing non-empty chain in the face poset of `P` (a simplex in the
barycentric subdivision / order complex `Δ(P)`). -/
def IsStrictChain {n : Nat} (P : PolytopalComplex n) : List P.Face → Prop
  | [] => False
  | [_] => True
  | x :: y :: rest => P.le x y ∧ x ≠ y ∧ IsStrictChain P (y :: rest)

/-- Simplices of the dual cell `D(σ)` in `Δ(P)`: strict chains starting at `σ`
(all cells containing `σ`). -/
def IsDualCellChain {n : Nat} (P : PolytopalComplex n) (σ : P.Face) (l : List P.Face) : Prop :=
  IsStrictChain P l ∧ l.head? = some σ

/-- Simplices of the closed face `σ` in `Δ(P)`: strict chains ending at `σ`
(all cells contained in `σ`). -/
def IsClosedFaceChain {n : Nat} (P : PolytopalComplex n) (σ : P.Face) (l : List P.Face) : Prop :=
  IsStrictChain P l ∧ l.getLast? = some σ

/-- Number of `k`-dimensional faces of `P`. -/
def faceCount {n : Nat} (P : PolytopalComplex n) (k : Nat) : Nat :=
  (P.faces.filter (fun x => decide (P.dim x = k))).length

/-- Euler characteristic `χ(P) = ∑_{x ∈ P} (-1)^{dim x}`. -/
def eulerChar {n : Nat} (P : PolytopalComplex n) : Int :=
  listSum zAbGroup (P.faces.map (fun x => if P.dim x % 2 = 0 then 1 else -1))

/-- **Poincaré Duality from Duality of Polytopes**:
1. For every `n`-dimensional polytopal complex `P`, abelian group `G`, and degree `k : Int`,
   the canonical homology group `H_k(P; G)` is isomorphic to the canonical cohomology group
   `H^(n - k)(P*; G)`, and `H^k(P; G) ≅ H_(n - k)(P*; G)`.
2. Chain reversal is a dimension-preserving isomorphism between the barycentric order
   complexes `Δ(P)` and `Δ(P*)`, identifying each dual cell `D(σ)` with the closed dual
   face `σ*`.
3. Face counts reverse `f_k(P*) = f_{n - k}(P)` for `k ≤ n`, and `χ(P*) = (-1)^n χ(P)`.
4. The boundary of the 3-cube gives a non-self-dual 2-dimensional polytopal complex `Q`
   with `f(Q) = (8, 12, 6)`, `f(Q*) = (6, 12, 8)`, `χ(Q) = χ(Q*) = 2`, and integral
   homology/cohomology `H_0(Q; ℤ) ≅ ℤ ≅ H^2(Q*; ℤ)`, `H_1(Q; ℤ) ≅ 0 ≅ H^1(Q*; ℤ)`,
   and `H_2(Q; ℤ) ≅ ℤ ≅ H^0(Q*; ℤ)`. -/
theorem main :
    (∀ (n : Nat) (P : PolytopalComplex n) {A : Type} (G : AbGroup A) (k : Int),
      (∃ (Hk : AbGroup (Homology P G k))
         (Cnk : AbGroup (Cohomology (dualComplex P) G ((n : Int) - k))),
         IsCanonicalHomologyGroup P G k Hk ∧
         IsCanonicalCohomologyGroup (dualComplex P) G ((n : Int) - k) Cnk ∧
         Nonempty (AbGroupIso Hk Cnk)) ∧
      (∃ (Ck : AbGroup (Cohomology P G k))
         (Hnk : AbGroup (Homology (dualComplex P) G ((n : Int) - k))),
         IsCanonicalCohomologyGroup P G k Ck ∧
         IsCanonicalHomologyGroup (dualComplex P) G ((n : Int) - k) Hnk ∧
         Nonempty (AbGroupIso Ck Hnk))) ∧
    (∀ (n : Nat) (P : PolytopalComplex n) (l : List P.Face),
      (IsStrictChain P l ↔ IsStrictChain (dualComplex P) l.reverse) ∧
      (∀ σ : P.Face, IsDualCellChain P σ l ↔ IsClosedFaceChain (dualComplex P) σ l.reverse)) ∧
    (∀ (n : Nat) (P : PolytopalComplex n),
      (∀ k : Nat, k ≤ n → faceCount (dualComplex P) k = faceCount P (n - k)) ∧
      eulerChar (dualComplex P) = (if n % 2 = 0 then 1 else -1) * eulerChar P) ∧
    (∃ Q : PolytopalComplex 2,
      faceCount Q 0 = 8 ∧ faceCount Q 1 = 12 ∧ faceCount Q 2 = 6 ∧
      faceCount (dualComplex Q) 0 = 6 ∧ faceCount (dualComplex Q) 1 = 12 ∧
      faceCount (dualComplex Q) 2 = 8 ∧
      eulerChar Q = 2 ∧ eulerChar (dualComplex Q) = 2 ∧
      (∃ H0 : AbGroup (Homology Q zAbGroup 0),
        IsCanonicalHomologyGroup Q zAbGroup 0 H0 ∧ Nonempty (AbGroupIso H0 zAbGroup)) ∧
      (∃ H1 : AbGroup (Homology Q zAbGroup 1),
        IsCanonicalHomologyGroup Q zAbGroup 1 H1 ∧ Nonempty (AbGroupIso H1 unitAbGroup)) ∧
      (∃ H2 : AbGroup (Homology Q zAbGroup 2),
        IsCanonicalHomologyGroup Q zAbGroup 2 H2 ∧ Nonempty (AbGroupIso H2 zAbGroup)) ∧
      (∃ C2 : AbGroup (Cohomology (dualComplex Q) zAbGroup 2),
        IsCanonicalCohomologyGroup (dualComplex Q) zAbGroup 2 C2 ∧ Nonempty (AbGroupIso C2 zAbGroup)) ∧
      (∃ C1 : AbGroup (Cohomology (dualComplex Q) zAbGroup 1),
        IsCanonicalCohomologyGroup (dualComplex Q) zAbGroup 1 C1 ∧ Nonempty (AbGroupIso C1 unitAbGroup)) ∧
      (∃ C0 : AbGroup (Cohomology (dualComplex Q) zAbGroup 0),
        IsCanonicalCohomologyGroup (dualComplex Q) zAbGroup 0 C0 ∧ Nonempty (AbGroupIso C0 zAbGroup))) := by
  sorry

end OMA.S_mo_439120
