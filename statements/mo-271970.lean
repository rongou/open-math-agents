import Mathlib.Data.Int.Basic

/-!
# MathOverflow 271970: Absolute and Relative Coroots

Let `G` be a connected reductive group over a field `k`, with maximal `k`-split torus `S`
contained in a maximal `k`-torus `T`, giving an embedding `X_*(S) ↪ X_*(T)`.
We formalize the exact relationship between the absolute coroot lattice `Q^∨ = ℤ Φ^∨(G, T)`
and the relative coroot lattice `Q^∨_rel = ℤ Φ^∨(G, S)` inside `X_*(S) = X_*(T)^Γ`:

1. **Quasi-split `ℤ`-lattice equality and `ℚ`-span equality**:
   For any quasi-split based root datum `(X^*(T), Δ, X_*(T), Δ^∨)` with finite Galois group `Γ`,
   every full relative coroot (including `(2a)^∨` for non-reduced `BC_n` relative roots arising
   from `A_2`-type `Γ`-orbits) lies in `X_*(T)^Γ ∩ Q^∨` with the exact coroot pairing `2`.
   Moreover, for every `α ∈ X_*(T)^Γ`:
   - `α ∈ Q^∨ ↔ α ∈ Q^∨_rel` (exact `ℤ`-linear combination equivalence), and
   - `(∃ d : Nat, 0 < d ∧ d • α ∈ Q^∨) ↔ (∃ d : Nat, 0 < d ∧ d • α ∈ Q^∨_rel,red)`
     (in fact `2 • α ∈ Q^∨_rel,red` whenever `α ∈ X_*(T)^Γ ∩ Q^∨`).

2. **Borovoi algebraic fundamental group `π_1(G)^Γ ≅ X_*(T)^Γ / Q^∨_rel`**:
   Constructive Shapiro's lemma `H^1(Γ, Q^∨) = 0`: every `Γ`-invariant class in
   `π_1(G) = X_*(T) / Q^∨` lifts to a `Γ`-invariant cocharacter `x' ∈ X_*(T)^Γ`, and two
   `Γ`-invariant cocharacters represent the same class in `π_1(G)` iff their difference lies
   in `Q^∨_rel`.

3. **Central split torus case (`Φ_rel = ∅`)**:
   If the Cartan matrix has trivial integer kernel and `α ∈ X_*(T)` is orthogonal to every
   simple root in `Δ`, then `α ∈ Q^∨ → α = 0`. Thus even when `S` is central and there are
   no relative coroots, the only `α ∈ X_*(S)` in `Q^∨` is `0`.

4. **Concrete non-reduced `BC_1` witness (quasi-split `SU_3`, type `^2 A_2`)**:
   For the concrete quasi-split `SU_3` root datum on `(z2Group, 3, 2)`, the `Γ`-invariant
   cocharacter `η = α_1^∨ + α_2^∨ = (1, 0, -1)` lies in `X_*(S) ∩ Q^∨` and equals the
   non-reduced relative coroot `(2a)^∨ ∈ Q^∨_rel`, whereas `η ∉ Q^∨_rel,red` (index-2
   obstruction if one restricts to indivisible relative roots) while `2 • η = a^∨ ∈ Q^∨_rel,red`.
-/

namespace OMA.S_mo_271970

/-- Finite summation over `Fin k` in `Int`. -/
def finSumInt : {k : Nat} → (Fin k → Int) → Int
  | 0, _ => 0
  | _ + 1, f => finSumInt (fun i => f i.castSucc) + f (Fin.last _)

/-- Zero vector in `ℤ^n`. -/
def zeroVec (n : Nat) : Fin n → Int := fun _ => 0

/-- Pointwise vector addition in `ℤ^n`. -/
def vecAdd {n : Nat} (u v : Fin n → Int) : Fin n → Int := fun i => u i + v i

/-- Pointwise vector subtraction in `ℤ^n`. -/
def vecSub {n : Nat} (u v : Fin n → Int) : Fin n → Int := fun i => u i - v i

/-- Scalar multiplication in `ℤ^n`. -/
def vecScale {n : Nat} (c : Int) (u : Fin n → Int) : Fin n → Int := fun i => c * u i

/-- Canonical pairing `⟨χ, λ⟩ = ∑_i χ(i) * λ(i)` between `X^*(T) = ℤ^n` and `X_*(T) = ℤ^n`. -/
def dot {n : Nat} (χ v : Fin n → Int) : Int :=
  finSumInt (fun i => χ i * v i)

/-- Integer linear combination `∑_{j : Fin k} c(j) • v(j)` in `ℤ^n`. -/
def linComb {k n : Nat} (v : Fin k → (Fin n → Int)) (c : Fin k → Int) : Fin n → Int :=
  fun t => finSumInt (fun j => c j * v j t)

/-- A finite Galois group acting on a based root datum, realized concretely on `Fin m`. -/
structure FinGaloisGroup where
  m : Nat
  hm : 0 < m
  mul : Fin m → Fin m → Fin m
  one : Fin m
  inv : Fin m → Fin m
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  inv_mul : ∀ a, mul (inv a) a = one

/-- Decidable check for whether `∃ g : Fin m, p g = true`. -/
def finAny : {m : Nat} → (Fin m → Bool) → Bool
  | 0, _ => false
  | _ + 1, p => finAny (fun i => p i.castSucc) || p (Fin.last _)

/-- Boolean predicate testing whether `i` and `j` lie in the same `Γ`-orbit. -/
def sameOrbitBool {m r : Nat} (perm : Fin m → Fin r → Fin r) (i j : Fin r) : Bool :=
  finAny (fun g => perm g i == j)

/-- A quasi-split based root datum `(X^*(T), Δ, X_*(T), Δ^∨)` of torus rank `n` and
    semisimple rank `r` with finite Galois group `G`. -/
structure QuasiSplitRootDatum (G : FinGaloisGroup) (n r : Nat) where
  root : Fin r → (Fin n → Int)
  coroot : Fin r → (Fin n → Int)
  act : Fin G.m → (Fin n → Int) → (Fin n → Int)
  perm : Fin G.m → Fin r → Fin r
  pairing_diag : ∀ i, dot (root i) (coroot i) = 2
  coroot_indep : ∀ c : Fin r → Int, linComb coroot c = zeroVec n → ∀ i, c i = 0
  act_add : ∀ g u v, act g (vecAdd u v) = vecAdd (act g u) (act g v)
  act_one : ∀ v, act G.one v = v
  act_mul : ∀ g h v, act (G.mul g h) v = act g (act h v)
  perm_one : ∀ i, perm G.one i = i
  perm_mul : ∀ g h i, perm (G.mul g h) i = perm g (perm h i)
  act_coroot : ∀ g i, act g (coroot i) = coroot (perm g i)
  orbit_dichotomy :
    ∀ i,
      (∀ j, sameOrbitBool perm i j = true → j ≠ i → dot (root i) (coroot j) = 0) ∨
      (∃ j, sameOrbitBool perm i j = true ∧ j ≠ i ∧
        (∀ k, sameOrbitBool perm i k = true → k = i ∨ k = j) ∧
        dot (root i) (coroot j) = -1 ∧ dot (root j) (coroot i) = -1)

/-- `Γ`-invariance predicate defining `X_*(S) = X_*(T)^Γ`. -/
def IsGaloisFixed {G : FinGaloisGroup} {n r : Nat} (D : QuasiSplitRootDatum G n r)
    (v : Fin n → Int) : Prop :=
  ∀ g : Fin G.m, D.act g v = v

/-- Membership in the absolute coroot lattice `Q^∨ = ℤ Δ^∨ ⊆ X_*(T)`. -/
def InAbsCorootLattice {G : FinGaloisGroup} {n r : Nat} (D : QuasiSplitRootDatum G n r)
    (v : Fin n → Int) : Prop :=
  ∃ c : Fin r → Int, v = linComb D.coroot c

/-- Orbit-sum cocharacter `η_i = ∑_{j ∈ Orb_Γ(i)} α_j^∨`, i.e. the full relative coroot
    associated to the `Γ`-orbit of `i` (`a^∨` in Type I, `(2a)^∨` in Type II). -/
def fullRelCoroot {G : FinGaloisGroup} {n r : Nat} (D : QuasiSplitRootDatum G n r)
    (i : Fin r) : Fin n → Int :=
  linComb D.coroot (fun j => if sameOrbitBool D.perm i j then 1 else 0)

/-- Boolean test detecting Type II (`A_2`-pair) `Γ`-orbits. -/
def isTypeII {G : FinGaloisGroup} {n r : Nat} (D : QuasiSplitRootDatum G n r)
    (i : Fin r) : Bool :=
  finAny (fun j => sameOrbitBool D.perm i j && (j != i) && (dot (D.root i) (D.coroot j) == -1))

/-- The reduced (indivisible) relative simple coroot `a^∨` of the `Γ`-orbit of `i`:
    equals `η_i` in Type I and `2 • η_i` in Type II (`BC_n`). -/
def redRelCoroot {G : FinGaloisGroup} {n r : Nat} (D : QuasiSplitRootDatum G n r)
    (i : Fin r) : Fin n → Int :=
  if isTypeII D i then vecScale 2 (fullRelCoroot D i) else fullRelCoroot D i

/-- Membership in the full relative coroot lattice `Q^∨_rel = ℤ Φ^∨_rel ⊆ X_*(S)`. -/
def InFullRelCorootLattice {G : FinGaloisGroup} {n r : Nat} (D : QuasiSplitRootDatum G n r)
    (v : Fin n → Int) : Prop :=
  ∃ c : Fin r → Int, v = linComb (fullRelCoroot D) c

/-- Membership in the reduced relative coroot lattice `Q^∨_rel,red = ℤ Δ^∨_rel ⊆ X_*(S)`. -/
def InRedRelCorootLattice {G : FinGaloisGroup} {n r : Nat} (D : QuasiSplitRootDatum G n r)
    (v : Fin n → Int) : Prop :=
  ∃ c : Fin r → Int, v = linComb (redRelCoroot D) c

/-- Concrete `ℤ/2ℤ` Galois group for quasi-split `SU_3` (type `^2 A_2`). -/
def z2Group : FinGaloisGroup where
  m := 2
  hm := by decide
  mul := fun a b => ⟨(a.val + b.val) % 2, Nat.mod_lt _ (by decide)⟩
  one := ⟨0, by decide⟩
  inv := fun a => a
  mul_assoc := by decide
  one_mul := by decide
  inv_mul := by decide

/-- Simple roots / coroots of `A_2` inside `ℤ^3`: `α_1 = (1, -1, 0)` and `α_2 = (0, 1, -1)`. -/
def su3Simple (i : Fin 2) : Fin 3 → Int :=
  match i.val with
  | 0 => fun t => match t.val with | 0 => 1 | 1 => -1 | _ => 0
  | _ => fun t => match t.val with | 0 => 0 | 1 => 1 | _ => -1

/-- Galois involution `σ(a, b, c) = (-c, -b, -a)` on `X_*(T) = ℤ^3` for quasi-split `SU_3`. -/
def su3Act (g : Fin 2) (v : Fin 3 → Int) : Fin 3 → Int :=
  match g.val with
  | 0 => v
  | _ => fun t => match t.val with | 0 => -v ⟨2, by decide⟩ | 1 => -v ⟨1, by decide⟩ | _ => -v ⟨0, by decide⟩

/-- Galois permutation swapping the two simple roots of `A_2`. -/
def su3Perm (g : Fin 2) (i : Fin 2) : Fin 2 :=
  ⟨(g.val + i.val) % 2, Nat.mod_lt _ (by decide)⟩

/-- The `Γ`-invariant cocharacter `η = α_1^∨ + α_2^∨ = (1, 0, -1)` in `SU_3`. -/
def su3Eta : Fin 3 → Int :=
  fun t => match t.val with | 0 => 1 | 1 => 0 | _ => -1

/-- Complete theorem for MO 271970 (Absolute and Relative Coroots):
    1. Quasi-split `ℤ`-lattice equality `X_*(S) ∩ Q^∨ = Q^∨_rel`, coroot pairing verification,
       and `ℚ`-span equality with reduced relative coroots (via factor `2`);
    2. Borovoi fundamental group isomorphism `π_1(G)^Γ ≅ X_*(T)^Γ / Q^∨_rel` (`H^1(Γ, Q^∨) = 0`);
    3. Central split torus vanishing when the Cartan matrix has trivial integer kernel;
    4. Concrete quasi-split `SU_3` (`^2 A_2`) witness showing `η ∈ X_*(S) ∩ Q^∨ = Q^∨_rel`
       while `η ∉ Q^∨_rel,red` and `2 • η ∈ Q^∨_rel,red`. -/
theorem main :
    (∀ (G : FinGaloisGroup) (n r : Nat) (D : QuasiSplitRootDatum G n r),
      (∀ i : Fin r,
        IsGaloisFixed D (fullRelCoroot D i) ∧
        InAbsCorootLattice D (fullRelCoroot D i) ∧
        ((isTypeII D i = false ∧ dot (D.root i) (fullRelCoroot D i) = 2) ∨
         (isTypeII D i = true ∧ dot (D.root i) (redRelCoroot D i) = 2 ∧
          ∃ j : Fin r, sameOrbitBool D.perm i j = true ∧ j ≠ i ∧
            dot (vecAdd (D.root i) (D.root j)) (fullRelCoroot D i) = 2))) ∧
      (∀ α : Fin n → Int, IsGaloisFixed D α →
        (InAbsCorootLattice D α ↔ InFullRelCorootLattice D α) ∧
        (InAbsCorootLattice D α → InRedRelCorootLattice D (vecScale 2 α)) ∧
        ((∃ d : Nat, 0 < d ∧ InAbsCorootLattice D (vecScale (Int.ofNat d) α)) ↔
         (∃ d : Nat, 0 < d ∧ InRedRelCorootLattice D (vecScale (Int.ofNat d) α))))) ∧
    (∀ (G : FinGaloisGroup) (n r : Nat) (D : QuasiSplitRootDatum G n r),
      (∀ x : Fin n → Int,
        (∀ g : Fin G.m, InAbsCorootLattice D (vecSub (D.act g x) x)) →
        ∃ x' : Fin n → Int,
          IsGaloisFixed D x' ∧ InAbsCorootLattice D (vecSub x x')) ∧
      (∀ x1 x2 : Fin n → Int, IsGaloisFixed D x1 → IsGaloisFixed D x2 →
        (InAbsCorootLattice D (vecSub x1 x2) ↔ InFullRelCorootLattice D (vecSub x1 x2)))) ∧
    (∀ (G : FinGaloisGroup) (n r : Nat) (D : QuasiSplitRootDatum G n r),
      (∀ c : Fin r → Int,
        (∀ i : Fin r, finSumInt (fun j => dot (D.root i) (D.coroot j) * c j) = 0) →
        ∀ j : Fin r, c j = 0) →
      ∀ α : Fin n → Int,
        (∀ i : Fin r, dot (D.root i) α = 0) →
        InAbsCorootLattice D α → α = zeroVec n) ∧
    (∃ D : QuasiSplitRootDatum z2Group 3 2,
      (∀ i, D.root i = su3Simple i) ∧ (∀ i, D.coroot i = su3Simple i) ∧
      (∀ g v, D.act g v = su3Act g v) ∧ (∀ g i, D.perm g i = su3Perm g i) ∧
      IsGaloisFixed D su3Eta ∧
      InAbsCorootLattice D su3Eta ∧
      InFullRelCorootLattice D su3Eta ∧
      ¬ InRedRelCorootLattice D su3Eta ∧
      InRedRelCorootLattice D (vecScale 2 su3Eta)) := by
  sorry

end OMA.S_mo_271970
