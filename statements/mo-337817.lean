import Mathlib.Data.Nat.Basic

/-!
# Automorphisms of Nodal Curves of Arithmetic Genus One Over Finite Fields (MO 337817)

Formalization of MathOverflow 337817:
How large can the automorphism group of a projective curve of arithmetic genus one
over a finite field `k = F_q` be when nodes (but not cusps) are allowed?

We formalize:
1. Constructive finite fields `FinField K` with explicit exhaustive enumeration
   `elems : List K` (`card = elems.length ≥ 2`) and unit group `UnitOf K`.
2. The projective line `P1 K = Option K` (`none = ∞`, `some x = [x : 1]`) and
   fractional linear (Möbius) transformations `Mobius K` acting on `P1 K`.
3. The Néron `m`-gon `C_m(K)` (`m ≥ 1`), a singular nodal projective curve of
   arithmetic genus `p_a(C_m) = 1 - (m - m) = 1` obtained by gluing `m` copies
   of `P1 K` cyclically at `m` nodes `(i, ∞) ~ ((i + 1) mod m, 0)`.
4. Its intrinsic automorphism group `NeronAut K m` (component bijections plus
   Möbius maps on each component preserving the nodal gluing, modulo equality
   of induced maps on every component) and the semidirect product
   `SemidirectAut K m = (Kˣ)^m ⋊ D_{2m}`.
5. The non-split irreducible nodal cubic automorphism group
   `NonSplitNodalAut K d = T_1(K, d) ⋊ Z/2Z` built from the norm-1 torus
   `a² - d b² = 1` in the quadratic extension `K[√d]`.
6. Main Theorem (`main`):
   - (1) For every finite field `K` and `m ≥ 1`, `NeronAut K m` is isomorphic as
         a group to `(Kˣ)^m ⋊ D_{2m}` and has exact cardinality `2 * m * (q - 1)^m`.
   - (2) For every finite field `K` (including `q = 2`) and every `B : Nat`,
         there exists `m ≥ 1` with `|NeronAut K m| > B` (unboundedness).
   - (3) Concrete finite fields `F2` (`q = 2`) and `F3` (`q = 3`) witnessing exact
         orders `2, 6` over `F2` and `4, 16, 48` over `F3`, together with the
         non-split nodal cubic over `F3` (`d = -1`, `F_9`) having exact order
         `8 = 2(3 + 1) > 4 = 2(3 - 1)`.
-/

namespace OMA.S_mo_337817

/-- Constructive finite field with decidable equality and exhaustive nodup enumeration. -/
structure FinField (K : Type) where
  zero : K
  one : K
  add : K → K → K
  neg : K → K
  mul : K → K → K
  inv : K → K
  decEq : DecidableEq K
  zero_ne_one : zero ≠ one
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_left_neg : ∀ a, add (neg a) a = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  one_mul : ∀ a, mul one a = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  inv_zero : inv zero = zero
  mul_inv_cancel : ∀ a, a ≠ zero → mul a (inv a) = one
  elems : List K
  elems_nodup : elems.Nodup
  elems_complete : ∀ x : K, x ∈ elems

/-- Cardinality `q = |K|` of a finite field `K`. -/
def FinField.card {K : Type} (F : FinField K) : Nat := F.elems.length

/-- Subtraction in a finite field. -/
def FinField.sub {K : Type} (F : FinField K) (a b : K) : K := F.add a (F.neg b)

/-- Division in a finite field. -/
def FinField.div {K : Type} (F : FinField K) (a b : K) : K := F.mul a (F.inv b)

/-- Multiplicative unit group `Kˣ` of a finite field `K`. -/
abbrev UnitOf {K : Type} (F : FinField K) : Type := { x : K // x ≠ F.zero }

/-- Projective line `P¹(K)` modeled as `Option K` (`none = ∞`, `some x = [x : 1]`). -/
abbrev P1 (K : Type) : Type := Option K

/-- A Möbius (fractional linear) transformation `x ↦ (a x + b) / (c x + d)` with `ad - bc ≠ 0`. -/
structure Mobius {K : Type} (F : FinField K) where
  a : K
  b : K
  c : K
  d : K
  det_ne : F.sub (F.mul a d) (F.mul b c) ≠ F.zero

/-- Action of a Möbius transformation on `P¹(K)`. -/
def Mobius.eval {K : Type} {F : FinField K} (M : Mobius F) (p : P1 K) : P1 K :=
  letI := F.decEq
  match p with
  | none => if M.c = F.zero then none else some (F.div M.a M.c)
  | some x =>
    let den := F.add (F.mul M.c x) M.d
    if den = F.zero then none else some (F.div (F.add (F.mul M.a x) M.b) den)

/-- Composition of Möbius transformations (matrix multiplication). -/
def Mobius.comp {K : Type} {F : FinField K} (M₁ M₂ : Mobius F)
    (hdet : F.sub
      (F.mul (F.add (F.mul M₁.a M₂.a) (F.mul M₁.b M₂.c))
             (F.add (F.mul M₁.c M₂.b) (F.mul M₁.d M₂.d)))
      (F.mul (F.add (F.mul M₁.a M₂.b) (F.mul M₁.b M₂.d))
             (F.add (F.mul M₁.c M₂.a) (F.mul M₁.d M₂.c))) ≠ F.zero) : Mobius F where
  a := F.add (F.mul M₁.a M₂.a) (F.mul M₁.b M₂.c)
  b := F.add (F.mul M₁.a M₂.b) (F.mul M₁.b M₂.d)
  c := F.add (F.mul M₁.c M₂.a) (F.mul M₁.d M₂.c)
  d := F.add (F.mul M₁.c M₂.b) (F.mul M₁.d M₂.d)
  det_ne := hdet

/-- The two marked node branches on a component `P¹(K)`: `false ↦ 0`, `true ↦ ∞`. -/
def branchPt {K : Type} (F : FinField K) : Bool → P1 K
  | false => some F.zero
  | true => none

/-- Nodal gluing relation on the `m` components of the Néron `m`-gon `C_m(K)`:
    branch `(i, true)` (`∞` on component `i`) is glued to `((i + 1) mod m, false)`
    (`0` on component `i + 1 mod m`). -/
def SameNode (m : Nat) (p₁ p₂ : Fin m × Bool) : Prop :=
  p₁ = p₂ ∨
  (p₁.2 = true ∧ p₂.2 = false ∧ p₂.1.val = (p₁.1.val + 1) % m) ∨
  (p₁.2 = false ∧ p₂.2 = true ∧ p₁.1.val = (p₂.1.val + 1) % m)

/-- Arithmetic genus formula for the Néron `m`-gon (`m` rational components, `m` nodes):
    `p_a(C_m) = 0 + m - m + 1 = 1`. -/
def neronArithmeticGenus (m : Nat) : Nat := m - m + 1

/-- Raw automorphism of the Néron `m`-gon `C_m(K)`: a permutation `σ` of the `m`
    components together with a Möbius transformation `φ i` on each component `i`
    preserving the marked points `{0, ∞}` and the nodal gluing relation `SameNode`. -/
structure NeronAutRaw {K : Type} (F : FinField K) (m : Nat) (hm : m ≥ 1) where
  σ : Fin m → Fin m
  σInv : Fin m → Fin m
  σ_left : ∀ i, σInv (σ i) = i
  σ_right : ∀ i, σ (σInv i) = i
  φ : Fin m → Mobius F
  branchMap : Fin m → Bool → Bool
  pres_branch : ∀ i b, (φ i).eval (branchPt F b) = branchPt F (branchMap i b)
  pres_node : ∀ p₁ p₂ : Fin m × Bool,
    SameNode m p₁ p₂ ↔
    SameNode m (σ p₁.1, branchMap p₁.1 p₁.2) (σ p₂.1, branchMap p₂.1 p₂.2)

/-- Two raw automorphisms represent the same curve automorphism iff they induce the
    same component permutation and the same map `P¹(K) → P¹(K)` on every component. -/
def NeronAutEq {K : Type} {F : FinField K} {m : Nat} {hm : m ≥ 1}
    (g₁ g₂ : NeronAutRaw F m hm) : Prop :=
  (∀ i : Fin m, g₁.σ i = g₂.σ i) ∧
  (∀ (i : Fin m) (p : P1 K), (g₁.φ i).eval p = (g₂.φ i).eval p)

/-- Intrinsic automorphism group `Aut_K(C_m)` of the Néron `m`-gon `C_m(K)`. -/
abbrev NeronAut {K : Type} (F : FinField K) (m : Nat) (hm : m ≥ 1) : Type :=
  Quot (@NeronAutEq K F m hm)

/-- Dihedral action of `(r, ε) ∈ D_{2m}` on `Fin m`:
    `ε = false ↦ (r + i) mod m`, `ε = true ↦ (r + (m - i % m)) mod m`. -/
def dihedralAct (m : Nat) (hm : m ≥ 1) (r : Fin m) (ε : Bool) (i : Fin m) : Fin m :=
  ⟨(if ε then r.val + (m - i.val) else r.val + i.val) % m,
    Nat.mod_lt _ hm⟩

/-- The semidirect product `(Kˣ)^m ⋊ D_{2m}`. -/
structure SemidirectAut {K : Type} (F : FinField K) (m : Nat) where
  r : Fin m
  ε : Bool
  lam : Fin m → UnitOf F

/-- Group multiplication in `(Kˣ)^m ⋊ D_{2m}`. -/
def SemidirectAut.mul {K : Type} {F : FinField K} {m : Nat} (hm : m ≥ 1)
    (g₁ g₂ : SemidirectAut F m) : SemidirectAut F m where
  r := dihedralAct m hm g₁.r g₁.ε g₂.r
  ε := xor g₁.ε g₂.ε
  lam i :=
    let j := dihedralAct m hm g₂.r g₂.ε i
    ⟨if g₁.ε then F.div (g₁.lam j).1 (g₂.lam i).1 else F.mul (g₁.lam j).1 (g₂.lam i).1, by
      have hz : ∀ y : K, F.mul y F.zero = F.zero := by
        intro y
        have hadd := F.left_distrib y F.zero F.zero
        rw [F.zero_add] at hadd
        have h2 := congrArg (F.add (F.neg (F.mul y F.zero))) hadd.symm
        rw [← F.add_assoc, F.add_left_neg, F.zero_add] at h2
        exact h2
      cases hε : g₁.ε
      · simp only [Bool.false_eq_true, ↓reduceIte]
        intro h0
        have h1 := congrArg (fun x => F.mul x (F.inv (g₂.lam i).1)) h0
        rw [F.mul_assoc, F.mul_inv_cancel _ (g₂.lam i).2, F.mul_comm _ F.one, F.one_mul,
          F.mul_comm F.zero, hz] at h1
        exact (g₁.lam j).2 h1
      · simp only [↓reduceIte]
        intro h0
        have h1 := congrArg (fun x => F.mul x (g₂.lam i).1) h0
        unfold FinField.div at h1
        rw [F.mul_assoc, F.mul_comm (F.inv _), F.mul_inv_cancel _ (g₂.lam i).2,
          F.mul_comm _ F.one, F.one_mul, F.mul_comm F.zero, hz] at h1
        exact (g₁.lam j).2 h1⟩

/-- Bijection between two types. -/
structure Bijection (α β : Type) where
  toFun : α → β
  invFun : β → α
  left_inv : ∀ a, invFun (toFun a) = a
  right_inv : ∀ b, toFun (invFun b) = b

/-- Norm-1 torus `T₁(K, d) = {(a, b) ∈ K × K | a² - d b² = 1}` for a quadratic extension `K[√d]`. -/
def NormOneTorus {K : Type} (F : FinField K) (d : K) : Type :=
  { p : K × K // F.sub (F.mul p.1 p.1) (F.mul d (F.mul p.2 p.2)) = F.one }

/-- Automorphism group `T₁(K, d) ⋊ Z/2Z` of the non-split irreducible nodal cubic over `K`. -/
abbrev NonSplitNodalAut {K : Type} (F : FinField K) (d : K) : Type :=
  NormOneTorus F d × Bool

/-- Group multiplication on `NonSplitNodalAut F d = T₁(K, d) ⋊ Z/2Z`. -/
def NonSplitNodalAut.mul {K : Type} {F : FinField K} {d : K}
    (g₁ g₂ : NonSplitNodalAut F d)
    (hnorm :
      let a₁ := g₁.1.1.1; let b₁ := g₁.1.1.2
      let a₂ := g₂.1.1.1; let b₂ := if g₁.2 then F.neg g₂.1.1.2 else g₂.1.1.2
      let a := F.add (F.mul a₁ a₂) (F.mul d (F.mul b₁ b₂))
      let b := F.add (F.mul a₁ b₂) (F.mul b₁ a₂)
      F.sub (F.mul a a) (F.mul d (F.mul b b)) = F.one) : NonSplitNodalAut F d :=
  let a₁ := g₁.1.1.1; let b₁ := g₁.1.1.2
  let a₂ := g₂.1.1.1; let b₂ := if g₁.2 then F.neg g₂.1.1.2 else g₂.1.1.2
  (⟨(F.add (F.mul a₁ a₂) (F.mul d (F.mul b₁ b₂)),
     F.add (F.mul a₁ b₂) (F.mul b₁ a₂)), hnorm⟩,
   xor g₁.2 g₂.2)

/-- Main Theorem (MO 337817):
    (1) Classification & Exact Order: For every finite field `K` (of order `q`) and
        every `m ≥ 1`, the Néron `m`-gon `C_m(K)` has arithmetic genus `1`, its intrinsic
        automorphism group `NeronAut F m hm` is isomorphic (via a bijection preserving
        composition of curve automorphisms) to `(Kˣ)^m ⋊ D_{2m}`, and has exact
        cardinality `2 * m * (q - 1)^m`.
    (2) Unboundedness: For every finite field `K` (even `q = 2`) and every bound `B`,
        there exists `m ≥ 1` such that `|NeronAut F m hm| = 2 * m * (q - 1)^m > B`.
    (3) Concrete Witnesses (`F₂` and `F₃`):
        - Over `F₂` (`q = 2`): `|Aut(C₁)| = 2`, `|Aut(C₃)| = 6`.
        - Over `F₃` (`q = 3`): `|Aut(C₁)| = 4`, `|Aut(C₂)| = 16`, `|Aut(C₃)| = 48`,
          and the non-split nodal cubic (`d = -1`, `F₉`) has exact automorphism group
          order `8 = 2 * (3 + 1) > 4 = 2 * (3 - 1)` with closed group law. -/
theorem main :
    (∀ {K : Type} (F : FinField K) (m : Nat) (hm : m ≥ 1),
      neronArithmeticGenus m = 1 ∧
      (∃ (e : Bijection (NeronAut F m hm) (SemidirectAut F m)),
        ∀ (g₁ g₂ : NeronAutRaw F m hm)
          (hdet : ∀ i,
            F.sub
              (F.mul (F.add (F.mul (g₁.φ (g₂.σ i)).a (g₂.φ i).a) (F.mul (g₁.φ (g₂.σ i)).b (g₂.φ i).c))
                     (F.add (F.mul (g₁.φ (g₂.σ i)).c (g₂.φ i).b) (F.mul (g₁.φ (g₂.σ i)).d (g₂.φ i).d)))
              (F.mul (F.add (F.mul (g₁.φ (g₂.σ i)).a (g₂.φ i).b) (F.mul (g₁.φ (g₂.σ i)).b (g₂.φ i).d))
                     (F.add (F.mul (g₁.φ (g₂.σ i)).c (g₂.φ i).a) (F.mul (g₁.φ (g₂.σ i)).d (g₂.φ i).c))) ≠ F.zero)
          (g₁₂ : NeronAutRaw F m hm),
          (∀ i, g₁₂.σ i = g₁.σ (g₂.σ i)) →
          (∀ i, g₁₂.φ i = Mobius.comp (g₁.φ (g₂.σ i)) (g₂.φ i) (hdet i)) →
          e.toFun (Quot.mk _ g₁₂) =
            SemidirectAut.mul hm (e.toFun (Quot.mk _ g₁)) (e.toFun (Quot.mk _ g₂))) ∧
      Nonempty (Bijection (NeronAut F m hm) (Fin (2 * m * (F.card - 1) ^ m)))) ∧
    (∀ {K : Type} (F : FinField K) (B : Nat),
      ∃ (m : Nat) (hm : m ≥ 1),
        2 * m * (F.card - 1) ^ m > B ∧
        Nonempty (Bijection (NeronAut F m hm) (Fin (2 * m * (F.card - 1) ^ m)))) ∧
    (∃ (F2 : FinField (Fin 2)) (F3 : FinField (Fin 3)) (d3 : Fin 3),
      F2.card = 2 ∧ F3.card = 3 ∧
      (∀ x : Fin 3, F3.mul x x ≠ d3) ∧
      Nonempty (Bijection (NeronAut F2 1 (by decide)) (Fin 2)) ∧
      Nonempty (Bijection (NeronAut F2 3 (by decide)) (Fin 6)) ∧
      Nonempty (Bijection (NeronAut F3 1 (by decide)) (Fin 4)) ∧
      Nonempty (Bijection (NeronAut F3 2 (by decide)) (Fin 16)) ∧
      Nonempty (Bijection (NeronAut F3 3 (by decide)) (Fin 48)) ∧
      Nonempty (Bijection (NonSplitNodalAut F3 d3) (Fin 8)) ∧
      (∀ g₁ g₂ : NonSplitNodalAut F3 d3,
        ∃ hnorm,
          let _ := NonSplitNodalAut.mul g₁ g₂ hnorm
          True) ∧
      (∃ (g₁ g₂ : NonSplitNodalAut F3 d3) (h₁₂ : _) (h₂₁ : _),
        NonSplitNodalAut.mul g₁ g₂ h₁₂ ≠ NonSplitNodalAut.mul g₂ g₁ h₂₁)) := by
  sorry

end OMA.S_mo_337817
