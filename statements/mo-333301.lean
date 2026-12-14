import Mathlib.Algebra.Field.Basic

/-!
# Asymptotics of Regular Semisimple Elements in Finite Groups of Lie Type (MathOverflow 333301)

This file formalizes the asymptotic density `lim_{q → ∞} |RSS(G(F_q))| / |G(F_q)| = 1`
for finite groups of Lie type (MathOverflow 333301; Steinberg; Carter; Borovoi;
Fulman–Guralnick) across four complementary pillars:

1. **Steinberg–Carter maximal-torus / Weyl-group averaging**: For any finite group
   of Lie type `G(F_q)` whose regular semisimple elements partition uniquely across
   `F`-stable maximal tori parameterized by `F`-conjugacy classes of the Weyl group
   `W` with root-kernel index bound `(q - 1) |ker α| ≤ c |T|`, we have the exact
   disjoint-union count, the quantitative lower bound
   `(q - 1) |RSS| + c |Φ| |G| ≥ (q - 1) |G|`, and `lim_{q → ∞} |RSS| / |G| = 1`.
2. **Borovoi's variety / Lang–Weil ratio theorem**: For an irreducible variety `G`
   of dimension `r ≥ 1` and dense open subvariety `X = RSS(G) ⊆ G` (`G = W \ Y`,
   `X = W \ Z`) whose `F_q`-point counts satisfy the Lang–Weil estimates
   `|W_q - q^r| ≤ C q^{r - 1/2}` and `Y_q ≤ m_Y q^{r-1}`, `Z_q ≤ m_Z q^{r-1}`,
   we have `lim_{q → ∞} X_q / G_q = 1`.
3. **Concrete exact enumeration and asymptotics for `GL_2(F)` and `SL_2(F)`**: Over
   every finite field `F` of cardinality `q` (in both odd and even characteristic):
   - `isRSS2 A` (no repeated eigenvalue in `F`) is equivalent to separability of
     the characteristic polynomial over every field extension `E / F`.
   - `|GL_2(F)| = q (q - 1)^2 (q + 1)` and
     `|RSS(GL_2(F))| = q (q - 1) (q^2 - q - 1)`, giving ratio `1 - q / (q^2 - 1)`.
   - `|SL_2(F)| = q (q - 1) (q + 1)` and
     `|RSS(SL_2(F))| = q (q^2 - 2q - 1)` when `char(F) ≠ 2`, or
     `q (q^2 - q - 1)` when `char(F) = 2`.
   - Both ratios converge to `1` as `q → ∞`.
4. **General-rank `GL_n(F)` regular semisimple conjugacy classes (Fulman–Guralnick)**:
   For every finite field `F` of cardinality `q` and every `n ≥ 1`, the number of
   monic squarefree degree-`n` polynomials over `F` is `q^n - q^{n-1}` (for `n ≥ 2`),
   the number `rssClass(n, q)` of monic squarefree degree-`n` polynomials with nonzero
   constant term (parameterizing regular semisimple conjugacy classes in `GL_n(F)`)
   satisfies `(q + 1) · rssClass(n, q) = q^{n+1} - q^n + (-1)^{n+1} (q - 1)`, and
   `lim_{q → ∞} rssClass(n, q) / (q^{n-1} (q - 1)) = 1`.
-/

namespace OMA.S_mo_333301

/-! ### Constructive Finite Cardinality via Explicit Bijections -/

/-- An explicit bijection between `α` and `Fin n`, giving a constructive
    cardinality `n` for `α`. -/
structure FinBij (α : Type) (n : Nat) where
  toFun : α → Fin n
  invFun : Fin n → α
  left_inv : ∀ x, invFun (toFun x) = x
  right_inv : ∀ i, toFun (invFun i) = i

/-- Count the number of `i : Fin n` with `f i = true`. -/
def countFin : ∀ {n : Nat}, (Fin n → Bool) → Nat
  | 0, _ => 0
  | n + 1, f =>
      (if f ⟨0, Nat.zero_lt_succ n⟩ then 1 else 0) +
      countFin (fun i : Fin n => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)

/-- Sum of a `Nat`-valued function on `Fin n`. -/
def sumFinNat : ∀ {n : Nat}, (Fin n → Nat) → Nat
  | 0, _ => 0
  | n + 1, f =>
      f ⟨0, Nat.zero_lt_succ n⟩ +
      sumFinNat (fun i : Fin n => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)

/-- Constructive cardinality of a decidable subset `P : α → Bool` using `FinBij α n`. -/
def cardPred {α : Type} {n : Nat} (e : FinBij α n) (P : α → Bool) : Nat :=
  countFin (fun i => P (e.invFun i))

/-! ### Part 1: Finite Groups of Lie Type via Maximal Tori and Weyl Group -/

/-- Combinatorial torus-orbit and root-kernel data for a finite group of Lie type
    `G(F_q)` with Weyl group `W`, `F`-stable maximal tori indexed by `Fin numTori`,
    `numOrbits` `G(F_q)`-orbits of tori, and `numRoots` roots `Φ`. -/
structure LieTypeTorusData (G : Type) (cardG cardW numTori numOrbits numRoots q c : Nat) where
  eG : FinBij G cardG
  isRSS : G → Bool
  inTorus : Fin numTori → G → Bool
  isRegInTorus : Fin numTori → G → Bool
  inRootKer : Fin numTori → Fin numRoots → G → Bool
  torusOrbit : Fin numTori → Fin numOrbits
  weylOrbit : Fin cardW → Fin numOrbits
  orbitTorusSize : Fin numOrbits → Nat
  cardW_pos : 0 < cardW
  /-- Regular elements in a torus lie in the torus and avoid every root kernel. -/
  reg_iff_avoid_roots : ∀ (i : Fin numTori) (g : G),
    isRegInTorus i g = true ↔
      inTorus i g = true ∧ ∀ α : Fin numRoots, inRootKer i α g = false
  /-- A regular semisimple element of `G` is one that is regular in some `F`-stable maximal torus. -/
  rss_iff_exists_torus : ∀ g : G,
    isRSS g = true ↔ ∃ i : Fin numTori, isRegInTorus i g = true
  /-- Uniqueness of the `F`-stable maximal torus containing a regular element. -/
  reg_torus_unique : ∀ (g : G) (i₁ i₂ : Fin numTori),
    isRegInTorus i₁ g = true → isRegInTorus i₂ g = true → i₁ = i₂
  /-- All tori in the same `G`-orbit have the same cardinality. -/
  orbit_torus_card : ∀ i : Fin numTori,
    cardPred eG (inTorus i) = orbitTorusSize (torusOrbit i)
  /-- Steinberg–Carter orbit-stabilizer identity for each `G`-orbit `o` of maximal tori:
      `|O_o| · |T_o| · |W| = |G| · |W_o|`. -/
  orbit_weyl_balance : ∀ o : Fin numOrbits,
    countFin (fun i => decide (torusOrbit i = o)) * orbitTorusSize o * cardW =
      cardG * countFin (fun w => decide (weylOrbit w = o))
  /-- Uniform root-kernel index bound: `(q - 1) · |ker α| ≤ c · |T_i|`. -/
  root_ker_bound : ∀ (i : Fin numTori) (α : Fin numRoots),
    (q - 1) * cardPred eG (fun g => inTorus i g && inRootKer i α g) ≤
      c * cardPred eG (inTorus i)

/-! ### Part 3: Concrete `2 × 2` Matrix Groups `GL_2(F)` and `SL_2(F)` -/

/-- A `2 × 2` matrix over a field `F`. -/
structure Mat2 (F : Type) where
  a : F
  b : F
  c : F
  d : F

/-- Trace of a `2 × 2` matrix. -/
def Mat2.tr {F : Type} [Field F] (M : Mat2 F) : F := M.a + M.d

/-- Determinant of a `2 × 2` matrix. -/
def Mat2.det {F : Type} [Field F] (M : Mat2 F) : F := M.a * M.d - M.b * M.c

/-- Explicit bijection `Mat2 F ≃ Fin (q^4)` induced by `FinBij F q`. -/
def mat2Bij {F : Type} {q : Nat} (e : FinBij F q) :
    FinBij (Mat2 F) (q * q * q * q) where
  toFun M :=
    let i0 := (e.toFun M.a).val
    let i1 := (e.toFun M.b).val
    let i2 := (e.toFun M.c).val
    let i3 := (e.toFun M.d).val
    ⟨((i0 * q + i1) * q + i2) * q + i3, by
      have h0 := (e.toFun M.a).isLt
      have h1 := (e.toFun M.b).isLt
      have h2 := (e.toFun M.c).isLt
      have h3 := (e.toFun M.d).isLt
      have h01 : i0 * q + i1 < q * q := by
        calc i0 * q + i1 < i0 * q + q := Nat.add_lt_add_left h1 _
          _ = (i0 + 1) * q := (Nat.succ_mul i0 q).symm
          _ ≤ q * q := Nat.mul_le_mul_right q h0
      have h012 : (i0 * q + i1) * q + i2 < q * q * q := by
        calc (i0 * q + i1) * q + i2 < (i0 * q + i1) * q + q := Nat.add_lt_add_left h2 _
          _ = (i0 * q + i1 + 1) * q := (Nat.succ_mul _ q).symm
          _ ≤ q * q * q := Nat.mul_le_mul_right q h01
      calc ((i0 * q + i1) * q + i2) * q + i3
          < ((i0 * q + i1) * q + i2) * q + q := Nat.add_lt_add_left h3 _
        _ = ((i0 * q + i1) * q + i2 + 1) * q := (Nat.succ_mul _ q).symm
        _ ≤ q * q * q * q := Nat.mul_le_mul_right q h012⟩
  invFun idx :=
    let q1 := idx.val / q
    let i3 := idx.val % q
    let q2 := q1 / q
    let i2 := q1 % q
    let i0 := q2 / q
    let i1 := q2 % q
    have hq0 : 0 < q := by
      cases q with
      | zero => exact absurd idx.isLt (Nat.not_lt_zero _)
      | succ k => exact Nat.zero_lt_succ k
    have hi3 : i3 < q := Nat.mod_lt _ hq0
    have hq1 : q1 < q * q * q := Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq idx.isLt (Nat.mul_comm _ _))
    have hi2 : i2 < q := Nat.mod_lt _ hq0
    have hq2 : q2 < q * q := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hq1)
    have hi1 : i1 < q := Nat.mod_lt _ hq0
    have hi0 : i0 < q := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hq2)
    ⟨e.invFun ⟨i0, hi0⟩, e.invFun ⟨i1, hi1⟩, e.invFun ⟨i2, hi2⟩, e.invFun ⟨i3, hi3⟩⟩
  left_inv M := by
    cases M with
    | mk a b c d =>
      have h0 := (e.toFun a).isLt
      have h1 := (e.toFun b).isLt
      have h2 := (e.toFun c).isLt
      have h3 := (e.toFun d).isLt
      have hq0 : 0 < q := Nat.lt_of_le_of_lt (Nat.zero_le _) h0
      have hdiv3 : (((e.toFun a).val * q + (e.toFun b).val) * q + (e.toFun c).val) * q + (e.toFun d).val
          = (e.toFun d).val + q * (((e.toFun a).val * q + (e.toFun b).val) * q + (e.toFun c).val) := by
        rw [Nat.add_comm, Nat.mul_comm]
      have hmod3 : ((((e.toFun a).val * q + (e.toFun b).val) * q + (e.toFun c).val) * q + (e.toFun d).val) % q
          = (e.toFun d).val := by
        rw [hdiv3, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h3]
      have hq1 : ((((e.toFun a).val * q + (e.toFun b).val) * q + (e.toFun c).val) * q + (e.toFun d).val) / q
          = ((e.toFun a).val * q + (e.toFun b).val) * q + (e.toFun c).val := by
        rw [hdiv3, Nat.add_mul_div_left _ _ hq0, Nat.div_eq_of_lt h3, Nat.zero_add]
      have hdiv2 : ((e.toFun a).val * q + (e.toFun b).val) * q + (e.toFun c).val
          = (e.toFun c).val + q * ((e.toFun a).val * q + (e.toFun b).val) := by
        rw [Nat.add_comm, Nat.mul_comm]
      have hmod2 : (((e.toFun a).val * q + (e.toFun b).val) * q + (e.toFun c).val) % q
          = (e.toFun c).val := by
        rw [hdiv2, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h2]
      have hq2 : (((e.toFun a).val * q + (e.toFun b).val) * q + (e.toFun c).val) / q
          = (e.toFun a).val * q + (e.toFun b).val := by
        rw [hdiv2, Nat.add_mul_div_left _ _ hq0, Nat.div_eq_of_lt h2, Nat.zero_add]
      have hdiv1 : (e.toFun a).val * q + (e.toFun b).val = (e.toFun b).val + q * (e.toFun a).val := by
        rw [Nat.add_comm, Nat.mul_comm]
      have hmod1 : ((e.toFun a).val * q + (e.toFun b).val) % q = (e.toFun b).val := by
        rw [hdiv1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h1]
      have hq0' : ((e.toFun a).val * q + (e.toFun b).val) / q = (e.toFun a).val := by
        rw [hdiv1, Nat.add_mul_div_left _ _ hq0, Nat.div_eq_of_lt h1, Nat.zero_add]
      dsimp only
      congr 1
      · have hfin : ∀ h, (⟨((((e.toFun a).val * q + (e.toFun b).val) * q + (e.toFun c).val) * q + (e.toFun d).val) / q / q / q,
            h⟩ : Fin q) = e.toFun a := fun _ => Fin.ext (by dsimp; rw [hq1, hq2, hq0'])
        rw [hfin, e.left_inv]
      · have hfin : ∀ h, (⟨((((e.toFun a).val * q + (e.toFun b).val) * q + (e.toFun c).val) * q + (e.toFun d).val) / q / q % q,
            h⟩ : Fin q) = e.toFun b := fun _ => Fin.ext (by dsimp; rw [hq1, hq2, hmod1])
        rw [hfin, e.left_inv]
      · have hfin : ∀ h, (⟨((((e.toFun a).val * q + (e.toFun b).val) * q + (e.toFun c).val) * q + (e.toFun d).val) / q % q,
            h⟩ : Fin q) = e.toFun c := fun _ => Fin.ext (by dsimp; rw [hq1, hmod2])
        rw [hfin, e.left_inv]
      · have hfin : ∀ h, (⟨((((e.toFun a).val * q + (e.toFun b).val) * q + (e.toFun c).val) * q + (e.toFun d).val) % q,
            h⟩ : Fin q) = e.toFun d := fun _ => Fin.ext (by dsimp; rw [hmod3])
        rw [hfin, e.left_inv]
  right_inv idx := by
    apply Fin.ext
    dsimp only
    rw [e.right_inv, e.right_inv, e.right_inv, e.right_inv]
    dsimp only
    have h1 : idx.val / q / q / q * q + idx.val / q / q % q = idx.val / q / q := by
      rw [Nat.mul_comm]; exact Nat.div_add_mod (idx.val / q / q) q
    have h2 : idx.val / q / q * q + idx.val / q % q = idx.val / q := by
      rw [Nat.mul_comm]; exact Nat.div_add_mod (idx.val / q) q
    have h3 : idx.val / q * q + idx.val % q = idx.val := by
      rw [Nat.mul_comm]; exact Nat.div_add_mod idx.val q
    rw [h1, h2, h3]

/-- Membership in `GL_2(F)`: `det(M) ≠ 0`. -/
def isGL2 {F : Type} [Field F] [DecidableEq F] (M : Mat2 F) : Bool :=
  decide (M.det ≠ 0)

/-- Membership in `SL_2(F)`: `det(M) = 1`. -/
def isSL2 {F : Type} [Field F] [DecidableEq F] (M : Mat2 F) : Bool :=
  decide (M.det = 1)

/-- Whether `M : Mat2 F` has a repeated eigenvalue in `F` (`tr(M) = 2λ ∧ det(M) = λ²`). -/
def hasRepeatedRoot2 {F : Type} [Field F] [DecidableEq F] {q : Nat}
    (e : FinBij F q) (M : Mat2 F) : Bool :=
  decide (0 < countFin (fun i => decide (M.tr = (1 + 1) * e.invFun i ∧ M.det = e.invFun i * e.invFun i)))

/-- Regular semisimple predicate on `GL_2(F)`: invertible with no repeated eigenvalue. -/
def isRSS_GL2 {F : Type} [Field F] [DecidableEq F] {q : Nat}
    (e : FinBij F q) (M : Mat2 F) : Bool :=
  isGL2 M && !hasRepeatedRoot2 e M

/-- Regular semisimple predicate on `SL_2(F)`: determinant `1` with no repeated eigenvalue. -/
def isRSS_SL2 {F : Type} [Field F] [DecidableEq F] {q : Nat}
    (e : FinBij F q) (M : Mat2 F) : Bool :=
  isSL2 M && !hasRepeatedRoot2 e M

/-- A field homomorphism `F → E` (used to test separability of the characteristic
    polynomial over every field extension `E / F`). -/
structure FieldHom (F E : Type) [Field F] [Field E] where
  toFun : F → E
  map_zero : toFun 0 = 0
  map_one : toFun 1 = 1
  map_add : ∀ x y, toFun (x + y) = toFun x + toFun y
  map_mul : ∀ x y, toFun (x * y) = toFun x * toFun y

/-! ### Part 4: Monic Squarefree Polynomials and `GL_n(F)` Regular Semisimple Classes -/

/-- A polynomial over `F` represented as a list of coefficients `[a_0, a_1, ..., a_d]`
    with `a_i` the coefficient of `X^i`. -/
abbrev Poly (F : Type) := List F

/-- Remove trailing zero coefficients so the leading coefficient is nonzero. -/
def polyTrim {F : Type} [Field F] [DecidableEq F] : Poly F → Poly F
  | [] => []
  | a :: t =>
      match polyTrim t with
      | [] => if a = 0 then [] else [a]
      | t' => a :: t'

/-- Addition of polynomials over `F`. -/
def polyAddRaw {F : Type} [Field F] : Poly F → Poly F → Poly F
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a + b) :: polyAddRaw p q

/-- Multiplication of polynomials over `F`. -/
def polyMulRaw {F : Type} [Field F] [DecidableEq F] : Poly F → Poly F → Poly F
  | [], _ => []
  | a :: p, q => polyAddRaw (q.map (a * ·)) (0 :: polyMulRaw p q)

def polyMul {F : Type} [Field F] [DecidableEq F] (p q : Poly F) : Poly F :=
  polyTrim (polyMulRaw p q)

/-- Degree bound (length of trimmed list; `0` for zero polynomial, `deg + 1` for nonzero). -/
def polyLen {F : Type} [Field F] [DecidableEq F] (p : Poly F) : Nat :=
  (polyTrim p).length

/-- Convert a degree-`n` monic coefficient tuple `c : Fin n → F` into the monic
    polynomial `X^n + ∑_{i < n} c_i X^i`. -/
def monicPoly {F : Type} [Field F] : ∀ {n : Nat}, (Fin n → F) → Poly F
  | 0, _ => [1]
  | n + 1, c => c ⟨0, Nat.zero_lt_succ n⟩ :: monicPoly (fun i : Fin n => c ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)

/-- A monic polynomial `f` is squarefree if no polynomial `p` of degree `≥ 1`
    satisfies `p^2 ∣ f`. -/
def PolyIsSquarefree {F : Type} [Field F] [DecidableEq F] (f : Poly F) : Prop :=
  ∀ p r : Poly F, 2 ≤ polyLen p → polyMul (polyMul p p) r ≠ polyTrim f

/-- Explicit bijection `(Fin n → F) ≃ Fin (q^n)` induced by `FinBij F q`. -/
def vecBij {F : Type} {q : Nat} (e : FinBij F q) :
    ∀ n : Nat, FinBij (Fin n → F) (q ^ n)
  | 0 =>
    { toFun := fun _ => ⟨0, by rw [Nat.pow_zero]; exact Nat.zero_lt_one⟩
      invFun := fun _ i => Fin.elim0 i
      left_inv := fun v => by funext i; exact Fin.elim0 i
      right_inv := fun i => by
        apply Fin.ext
        dsimp only
        have h : i.val < 1 := by simpa [Nat.pow_zero] using i.isLt
        omega }
  | n + 1 =>
    let eTail := vecBij e n
    { toFun := fun v =>
        let hd := (e.toFun (v ⟨0, Nat.zero_lt_succ n⟩)).val
        let tl := (eTail.toFun (fun i : Fin n => v ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)).val
        ⟨tl * q + hd, by
          have hhd := (e.toFun (v ⟨0, Nat.zero_lt_succ n⟩)).isLt
          have htl := (eTail.toFun (fun i : Fin n => v ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)).isLt
          rw [Nat.pow_succ]
          calc tl * q + hd < tl * q + q := Nat.add_lt_add_left hhd _
            _ = (tl + 1) * q := (Nat.succ_mul tl q).symm
            _ ≤ q ^ n * q := Nat.mul_le_mul_right q htl⟩
      invFun := fun idx =>
        have hq0 : 0 < q := by
          cases q with
          | zero =>
            have hlt : idx.val < 0 := by simpa [Nat.pow_succ] using idx.isLt
            exact absurd hlt (Nat.not_lt_zero _)
          | succ k => exact Nat.zero_lt_succ k
        have hlt_tl : idx.val / q < q ^ n := by
          apply Nat.div_lt_of_lt_mul
          rw [Nat.mul_comm, ← Nat.pow_succ]
          exact idx.isLt
        let v0 := e.invFun ⟨idx.val % q, Nat.mod_lt _ hq0⟩
        let vtl := eTail.invFun ⟨idx.val / q, hlt_tl⟩
        fun i =>
          match i with
          | ⟨0, _⟩ => v0
          | ⟨k + 1, hk⟩ => vtl ⟨k, Nat.lt_of_succ_lt_succ hk⟩
      left_inv := fun v => by
        have hhd := (e.toFun (v ⟨0, Nat.zero_lt_succ n⟩)).isLt
        have hq0 : 0 < q := Nat.lt_of_le_of_lt (Nat.zero_le _) hhd
        let tl := (eTail.toFun (fun i : Fin n => v ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)).val
        have hcomm : tl * q + (e.toFun (v ⟨0, Nat.zero_lt_succ n⟩)).val =
            (e.toFun (v ⟨0, Nat.zero_lt_succ n⟩)).val + q * tl := by
          rw [Nat.add_comm, Nat.mul_comm]
        have hmod : (tl * q + (e.toFun (v ⟨0, Nat.zero_lt_succ n⟩)).val) % q =
            (e.toFun (v ⟨0, Nat.zero_lt_succ n⟩)).val := by
          rw [hcomm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hhd]
        have hdiv : (tl * q + (e.toFun (v ⟨0, Nat.zero_lt_succ n⟩)).val) / q = tl := by
          rw [hcomm, Nat.add_mul_div_left _ _ hq0, Nat.div_eq_of_lt hhd, Nat.zero_add]
        funext i
        match i with
        | ⟨0, _⟩ =>
          dsimp only
          have hfin : ∀ h, (⟨(tl * q + (e.toFun (v ⟨0, Nat.zero_lt_succ n⟩)).val) % q, h⟩ : Fin q) =
              e.toFun (v ⟨0, Nat.zero_lt_succ n⟩) := fun _ => Fin.ext hmod
          rw [hfin, e.left_inv]
        | ⟨k + 1, hk⟩ =>
          dsimp only
          have hfin : ∀ h, (⟨(tl * q + (e.toFun (v ⟨0, Nat.zero_lt_succ n⟩)).val) / q, h⟩ : Fin (q ^ n)) =
              eTail.toFun (fun j : Fin n => v ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩) := fun _ => Fin.ext hdiv
          rw [hfin, eTail.left_inv]
      right_inv := fun idx => by
        apply Fin.ext
        dsimp only
        have hfn : ∀ (x : Fin (q ^ n)),
            (fun i : Fin n => eTail.invFun x ⟨i.val, Nat.lt_of_succ_lt_succ (Nat.succ_lt_succ i.isLt)⟩) =
            eTail.invFun x := fun _ => by funext i; rfl
        rw [hfn, eTail.right_inv, e.right_inv]
        dsimp only
        rw [Nat.mul_comm]
        exact Nat.div_add_mod idx.val q }

/-- Constant term of a monic degree-`n` polynomial (`1` when `n = 0`, `c 0` when `n ≥ 1`). -/
def monicConstTerm {F : Type} [Field F] : ∀ {n : Nat}, (Fin n → F) → F
  | 0, _ => 1
  | _ + 1, c => c ⟨0, Nat.zero_lt_succ _⟩

/-! ### Main Theorem -/

/-- Main theorem for MathOverflow 333301:
    1. Steinberg–Carter maximal-torus / Weyl-group quantitative lower bound and
       `lim_{q → ∞} |RSS(G(F_q))| / |G(F_q)| = 1` for finite groups of Lie type.
    2. Borovoi's Lang–Weil variety ratio theorem `lim_{q → ∞} X_q / G_q = 1`.
    3. Concrete exact counts, algebraic-closure characterization, and
       `lim_{q → ∞} = 1` for `GL_2(F)` and `SL_2(F)` over every finite field `F`.
    4. Exact Fulman–Guralnick enumeration of monic squarefree polynomials and
       `GL_n(F)` regular semisimple conjugacy classes for all `n ≥ 1`, and
       `lim_{q → ∞} = 1`. -/
theorem main :
    -- Part 1: Steinberg–Carter maximal-torus / Weyl-group averaging & asymptotics
    ((∀ (G : Type) (cardG cardW numTori numOrbits numRoots q c : Nat)
        (D : LieTypeTorusData G cardG cardW numTori numOrbits numRoots q c),
      -- 1A: Exact disjoint-union sum over F-stable maximal tori
      cardPred D.eG D.isRSS = sumFinNat (fun i => cardPred D.eG (D.isRegInTorus i)) ∧
      -- 1B: Upper bound |RSS| ≤ |G| and Steinberg–Carter quantitative lower bound
      cardPred D.eG D.isRSS ≤ cardG ∧
      (q - 1) * cardG ≤ (q - 1) * cardPred D.eG D.isRSS + c * numRoots * cardG) ∧
    -- 1C: Asymptotic convergence lim_{q → ∞} |RSS(G(F_q))| / |G(F_q)| = 1
    (∀ (numRoots c ε_den : Nat), 0 < ε_den →
      ∃ Q₀ : Nat, ∀ (G : Type) (cardG cardW numTori numOrbits q : Nat)
        (D : LieTypeTorusData G cardG cardW numTori numOrbits numRoots q c),
        0 < cardG → Q₀ ≤ q →
        ε_den * (cardG - cardPred D.eG D.isRSS) < cardG)) ∧
    -- Part 2: Borovoi's Lang–Weil variety ratio theorem
    (∀ (r C mY mZ ε_den : Nat), 1 ≤ r → 0 < ε_den →
      ∃ Q₀ : Nat, ∀ (q W_q Y_q Z_q : Nat), Q₀ ≤ q →
        Y_q ≤ Z_q → Z_q ≤ W_q →
        -- Lang–Weil bound |W_q - q^r|^2 ≤ C^2 * q^(2r - 1) and codim ≥ 1 bounds
        ((W_q - q ^ r) + (q ^ r - W_q)) * ((W_q - q ^ r) + (q ^ r - W_q)) ≤
          C * C * q ^ (2 * r - 1) →
        Y_q ≤ mY * q ^ (r - 1) →
        Z_q ≤ mZ * q ^ (r - 1) →
        0 < W_q - Y_q ∧
        W_q - Z_q ≤ W_q - Y_q ∧
        ε_den * ((W_q - Y_q) - (W_q - Z_q)) < W_q - Y_q) ∧
    -- Part 3: Concrete GL_2(F) and SL_2(F) over every finite field F
    ((∀ (F : Type) [Field F] [DecidableEq F] (q : Nat) (e : FinBij F q),
      -- 3A: Algebraic-closure separability equivalence for isRSS_GL2
      (∀ M : Mat2 F, isRSS_GL2 e M = true ↔
        M.det ≠ 0 ∧ ∀ (E : Type) [Field E] (ι : FieldHom F E) (μ : E),
          ¬(μ * μ - ι.toFun M.tr * μ + ι.toFun M.det = 0 ∧ (1 + 1) * μ = ι.toFun M.tr)) ∧
      -- 3B: Exact GL_2(F) cardinalities and ratio identity (all characteristics)
      cardPred (mat2Bij e) isGL2 = q * (q - 1) * (q - 1) * (q + 1) ∧
      cardPred (mat2Bij e) (isRSS_GL2 e) = q * (q - 1) * (q * q - q - 1) ∧
      (q * q - 1) * cardPred (mat2Bij e) (isRSS_GL2 e) =
        (q * q - q - 1) * cardPred (mat2Bij e) isGL2 ∧
      -- 3C: Exact SL_2(F) cardinalities (odd and even characteristic)
      cardPred (mat2Bij e) isSL2 = q * (q - 1) * (q + 1) ∧
      (((1 + 1 : F) ≠ 0 →
        cardPred (mat2Bij e) (isRSS_SL2 e) = q * (q * q - 2 * q - 1) ∧
        (q * q - 1) * cardPred (mat2Bij e) (isRSS_SL2 e) =
          (q * q - 2 * q - 1) * cardPred (mat2Bij e) isSL2) ∧
       ((1 + 1 : F) = 0 →
        cardPred (mat2Bij e) (isRSS_SL2 e) = q * (q * q - q - 1) ∧
        (q * q - 1) * cardPred (mat2Bij e) (isRSS_SL2 e) =
          (q * q - q - 1) * cardPred (mat2Bij e) isSL2))) ∧
    -- 3D: Concrete lim_{q → ∞} = 1 for both GL_2(F) and SL_2(F)
    (∀ ε_den : Nat, 0 < ε_den →
      ∃ Q₀ : Nat, ∀ (F : Type) [Field F] [DecidableEq F] (q : Nat) (e : FinBij F q),
        Q₀ ≤ q →
        ε_den * (cardPred (mat2Bij e) isGL2 - cardPred (mat2Bij e) (isRSS_GL2 e)) <
          cardPred (mat2Bij e) isGL2 ∧
        ε_den * (cardPred (mat2Bij e) isSL2 - cardPred (mat2Bij e) (isRSS_SL2 e)) <
          cardPred (mat2Bij e) isSL2)) ∧
    -- Part 4: General-rank GL_n(F) regular semisimple conjugacy classes (Fulman–Guralnick)
    (∀ (F : Type) [Field F] [DecidableEq F] (q : Nat) (e : FinBij F q),
      ∃ (isSqfree : ∀ n : Nat, (Fin n → F) → Bool),
        (∀ n (c : Fin n → F), isSqfree n c = true ↔ PolyIsSquarefree (monicPoly c)) ∧
        -- Exact monic squarefree count: q^n - q^{n-1} for all n ≥ 2
        (∀ n : Nat, 2 ≤ n →
          cardPred (vecBij e n) (isSqfree n) = q ^ n - q ^ (n - 1)) ∧
        -- Exact Fulman–Guralnick count of GL_n(F) regular semisimple conjugacy classes
        (∀ n : Nat, 1 ≤ n →
          let rssClass := cardPred (vecBij e n)
            (fun c => isSqfree n c && decide (monicConstTerm c ≠ 0))
          (n % 2 = 1 → (q + 1) * rssClass = q ^ (n + 1) - q ^ n + (q - 1)) ∧
          (n % 2 = 0 → (q + 1) * rssClass + (q - 1) = q ^ (n + 1) - q ^ n)) ∧
        -- Asymptotic convergence lim_{q → ∞} rssClass(n, q) / (q^{n-1} (q - 1)) = 1
        (∀ n ε_den : Nat, 1 ≤ n → 0 < ε_den →
          ∃ Q₀ : Nat, ∀ (F' : Type) [Field F'] [DecidableEq F'] (q' : Nat) (e' : FinBij F' q')
            (isSqfree' : (Fin n → F') → Bool),
            (∀ c, isSqfree' c = true ↔ PolyIsSquarefree (monicPoly c)) →
            Q₀ ≤ q' →
            let total := q' ^ (n - 1) * (q' - 1)
            let rssC := cardPred (vecBij e' n)
              (fun c => isSqfree' c && decide (monicConstTerm c ≠ 0))
            rssC ≤ total ∧ ε_den * (total - rssC) < total)) := by
  sorry

end OMA.S_mo_333301
