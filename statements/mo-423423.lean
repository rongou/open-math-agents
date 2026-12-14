import Mathlib.Init

namespace OMA.S_mo_423423

/-!
# MathOverflow 423423: The dualising sheaf of a nodal curve by Grothendieck duality

At a plane node `X = {f(x, y) = x y = 0} ⊂ A^2`, the completed local ring is the
gluing fiber product `A = {(P, Q) ∈ Z[[x]] × Z[[y]] | P(0) = Q(0)} ≅ Z[[x, y]] / (x y)`.
Since `ω_{A^2} = O_{A^2} · (dx ∧ dy)` and `O_{A^2}(X) = O_{A^2} · (1 / xy)` are both
invertible, Grothendieck duality / adjunction gives the free rank-1 `A`-module
`ω_X = f^! ω_{A^2} = A · (dx ∧ dy)/(xy)`.
The Poincaré residue along the two branches of the normalization
`ν : X~ = A^1_x ⊔ A^1_y → X` sends `g · (dx ∧ dy)/(xy)` to
`(g(x, 0) dx / x, -g(0, y) dy / y)`, yielding an explicit `A`-module isomorphism
between `ω_X` and the Rosenlicht module `ω^Ros_X` of meromorphic 1-forms on `X~`
with at most simple poles at the two preimages of the node and zero residue sum,
fitting into the exact residue sequence `0 → ν_* Ω^1_{X~} → ω_X → Z → 0`.
-/

/-- Formal power series `Z[[t]]`, represented by its coefficient sequence `n ↦ a_n`. -/
abbrev Series : Type := Nat → Int

/-- Finite sum `∑_{i=0}^{n-1} f i` in `Int`. -/
def sumFin : (n : Nat) → (Fin n → Int) → Int
  | 0, _ => 0
  | n + 1, f => f 0 + sumFin n (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)

/-- Addition of formal power series. -/
def Series.add (f g : Series) : Series := fun n => f n + g n

/-- Negation of a formal power series. -/
def Series.neg (f : Series) : Series := fun n => -f n

/-- Scalar multiplication of a formal power series by an integer. -/
def Series.smul (c : Int) (f : Series) : Series := fun n => c * f n

/-- Cauchy product of formal power series. -/
def Series.mul (f g : Series) : Series :=
  fun n => sumFin (n + 1) (fun i => f i.val * g (n - i.val))

/-- Shift operator `(P(t) - P(0)) / t` on formal power series. -/
def Series.shift (f : Series) : Series := fun n => f (n + 1)

/-- Prepend a constant term `r + t · α(t)` to a formal power series. -/
def Series.cons (r : Int) (α : Series) : Series
  | 0 => r
  | n + 1 => α n

/-- Local ring `A = {(P, Q) ∈ Z[[x]] × Z[[y]] | P(0) = Q(0)} ≅ Z[[x, y]] / (x y)`
of a plane node. -/
structure NodalRing where
  /-- Restriction `P(x) = g(x, 0)` to the first branch. -/
  p : Series
  /-- Restriction `Q(y) = g(0, y)` to the second branch. -/
  q : Series
  /-- Gluing condition `P(0) = Q(0)` at the node. -/
  glue : p 0 = q 0

/-- Multiplicative unit `1 = (1, 1)` of `NodalRing`. -/
def NodalRing.one : NodalRing :=
  ⟨Series.cons 1 (fun _ => 0), Series.cons 1 (fun _ => 0), rfl⟩

/-- Coordinate generator `x = (x, 0)` in `NodalRing`. -/
def NodalRing.xGen : NodalRing :=
  ⟨Series.cons 0 (Series.cons 1 (fun _ => 0)), fun _ => 0, rfl⟩

/-- Coordinate generator `y = (0, y)` in `NodalRing`. -/
def NodalRing.yGen : NodalRing :=
  ⟨fun _ => 0, Series.cons 0 (Series.cons 1 (fun _ => 0)), rfl⟩

/-- Addition in `NodalRing`. -/
def NodalRing.add (a b : NodalRing) : NodalRing :=
  ⟨Series.add a.p b.p, Series.add a.q b.q, by
    dsimp [Series.add]
    rw [a.glue, b.glue]⟩

/-- Multiplication in `NodalRing`. -/
def NodalRing.mul (a b : NodalRing) : NodalRing :=
  ⟨Series.mul a.p b.p, Series.mul a.q b.q, by
    dsimp [Series.mul, sumFin]
    rw [a.glue, b.glue]⟩

/-- Rosenlicht dualising module `ω^Ros_X`: pairs of meromorphic 1-forms
`((r_1 / x + α(x)) dx, (r_2 / y + β(y)) dy)` on the normalization `X~ = A^1_x ⊔ A^1_y`
with at most simple poles at the node preimages and zero residue sum `r_1 + r_2 = 0`. -/
structure RosenlichtForm where
  /-- Residue `r_1` at `x = 0` on the first branch. -/
  res1 : Int
  /-- Regular part `α(x)` of `(r_1 / x + α(x)) dx`. -/
  reg1 : Series
  /-- Residue `r_2` at `y = 0` on the second branch. -/
  res2 : Int
  /-- Regular part `β(y)` of `(r_2 / y + β(y)) dy`. -/
  reg2 : Series
  /-- Rosenlicht residue condition `r_1 + r_2 = 0`. -/
  res_sum : res1 + res2 = 0

/-- Addition in `RosenlichtForm`. -/
def RosenlichtForm.add (ω η : RosenlichtForm) : RosenlichtForm :=
  ⟨ω.res1 + η.res1, Series.add ω.reg1 η.reg1,
   ω.res2 + η.res2, Series.add ω.reg2 η.reg2,
   by have h1 := ω.res_sum; have h2 := η.res_sum; omega⟩

/-- The `A`-module scalar action of `(P, Q) ∈ NodalRing` on `RosenlichtForm`:
`P(x) (r_1/x + α(x)) = P(0) r_1 / x + (r_1 · shift(P) + P · α)`,
and similarly on the second branch. -/
def RosenlichtForm.smul (a : NodalRing) (ω : RosenlichtForm) : RosenlichtForm :=
  ⟨a.p 0 * ω.res1,
   Series.add (Series.smul ω.res1 (Series.shift a.p)) (Series.mul a.p ω.reg1),
   a.q 0 * ω.res2,
   Series.add (Series.smul ω.res2 (Series.shift a.q)) (Series.mul a.q ω.reg2),
   by
     rw [← a.glue, ← Int.mul_add, ω.res_sum, Int.mul_zero]⟩

/-- Poincaré residue homomorphism `Φ : ω_X = A · (dx ∧ dy)/(xy) → ω^Ros_X`,
sending `g = (P, Q)` to `(P(x) dx / x, -Q(y) dy / y)`. -/
def poincareRes (a : NodalRing) : RosenlichtForm :=
  ⟨a.p 0, Series.shift a.p, -a.q 0, Series.neg (Series.shift a.q),
   by rw [a.glue]; omega⟩

/-- Explicit inverse `Ψ : ω^Ros_X → ω_X = A · (dx ∧ dy)/(xy)`,
recovering `g = (r_1 + x α(x), -r_2 - y β(y))`. -/
def poincareResInv (ω : RosenlichtForm) : NodalRing :=
  ⟨Series.cons ω.res1 ω.reg1,
   Series.cons (-ω.res2) (Series.neg ω.reg2),
   by dsimp [Series.cons]; have h := ω.res_sum; omega⟩

/-- Inclusion of regular 1-forms `ν_* Ω^1_{X~} = Z[[x]] dx × Z[[y]] dy` into `ω^Ros_X`. -/
def regularForm (α β : Series) : RosenlichtForm :=
  ⟨0, α, 0, β, rfl⟩

/-- Wedge product coefficient `(u_1 dx + v_1 dy) ∧ (u_2 dx + v_2 dy) = (u_1 v_2 - v_1 u_2) dx ∧ dy`. -/
def wedge2 (u1 v1 u2 v2 : Int) : Int := u1 * v2 - v1 * u2

/--
Complete formalization of MathOverflow 423423:
1. Nodal coordinate ring relation `x · y = 0` in `NodalRing` (`Z[[x, y]] / (x y)`).
2. Local Poincaré residue differential-form identities for `f = x y` (`df = y dx + x dy`):
   `dx ∧ df = x (dx ∧ dy)` and `dy ∧ df = -y (dx ∧ dy)`, explaining the opposite signs
   `+g(x, 0) dx / x` and `-g(0, y) dy / y` on the two branches.
3. The Poincaré residue map `poincareRes : ω_X = A · (dx ∧ dy)/(xy) → ω^Ros_X` is an
   `A`-module homomorphism (`add` and `smul`), maps the Grothendieck dualizing generator
   `1 · (dx ∧ dy)/(xy)` to `(dx / x, -dy / y)` (with residues `+1` and `-1`), and is an
   isomorphism with explicit two-sided inverse `poincareResInv`.
4. Exact residue sequence `0 → ν_* Ω^1_{X~} → ω^Ros_X → Z → 0`:
   - `regularForm` is injective;
   - `ω.res1 = 0` iff `ω` lies in the image of `regularForm`;
   - `res1 : ω^Ros_X → Z` is surjective;
   - under `poincareRes`, `ν_* Ω^1_{X~}` corresponds exactly to the maximal ideal
     `{a ∈ NodalRing | a.p 0 = 0}` at the node.
-/
theorem main :
    -- (1) Nodal relation x · y = 0 in NodalRing
    ((∀ n : Nat, (NodalRing.mul NodalRing.xGen NodalRing.yGen).p n = 0) ∧
     (∀ n : Nat, (NodalRing.mul NodalRing.xGen NodalRing.yGen).q n = 0)) ∧
    -- (2) Differential-form identities dx ∧ d(xy) = x (dx ∧ dy) and dy ∧ d(xy) = -y (dx ∧ dy)
    (∀ x y : Int,
      wedge2 1 0 y x = x ∧ wedge2 0 1 y x = -y) ∧
    -- (3a) Poincaré residue is additive and A-linear
    (∀ a b : NodalRing,
      poincareRes (NodalRing.add a b) = RosenlichtForm.add (poincareRes a) (poincareRes b) ∧
      poincareRes (NodalRing.mul a b) = RosenlichtForm.smul a (poincareRes b)) ∧
    -- (3b) Poincaré residue sends the dualizing generator 1 to (dx/x, -dy/y)
    ((poincareRes NodalRing.one).res1 = 1 ∧ (poincareRes NodalRing.one).res2 = -1 ∧
     (∀ n : Nat, (poincareRes NodalRing.one).reg1 n = 0) ∧
     (∀ n : Nat, (poincareRes NodalRing.one).reg2 n = 0)) ∧
    -- (3c) Two-sided isomorphism between ω_X = A · (dx ∧ dy)/(xy) and ω^Ros_X
    ((∀ a : NodalRing, poincareResInv (poincareRes a) = a) ∧
     (∀ ω : RosenlichtForm, poincareRes (poincareResInv ω) = ω)) ∧
    -- (4) Exact residue sequence 0 → ν_* Ω^1_{X~} → ω^Ros_X → Z → 0 and maximal-ideal match
    ((∀ α1 β1 α2 β2 : Series, regularForm α1 β1 = regularForm α2 β2 → α1 = α2 ∧ β1 = β2) ∧
     (∀ ω : RosenlichtForm, ω.res1 = 0 ↔ ∃ α β : Series, ω = regularForm α β) ∧
     (∀ r : Int, ∃ ω : RosenlichtForm, ω.res1 = r) ∧
     (∀ a : NodalRing, a.p 0 = 0 ↔ ∃ α β : Series, poincareRes a = regularForm α β)) := by
  sorry

end OMA.S_mo_423423
