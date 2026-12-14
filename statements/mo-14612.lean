import Mathlib.Algebra.Field.Defs

/-!
# MathOverflow 14612: Cartan Anti-Involution and Shapovalov Form for Finite W-Algebras

Original question (A. Braverman):
"Does anybody know if there is an analog of the Cartan (anti)involution for W-algebra
associated to a nilpotent element e, which is principal in some Levi subalgebra of
semi-simple Lie algebra g? Actually, I am more interested whether there exists an analog
of the Shapovalov form on a Verma module for such a W-algebra."

Formalization summary (following Braverman–Feigin–Finkelberg–Rybnikov and Brundan–Goodwin):
1. Quantum Hamiltonian reduction for an associative k-algebra `A` with Lie subalgebra `m`
   and character `χ : m → k`: the left- and right-ideal Whittaker normalizers `N_L, N_R`
   contain `I_L = A · m_χ` and `I_R = m_χ · A` as two-sided ideals, yielding the associative
   finite W-algebras `W_L = N_L / I_L` and `W_R = N_R / I_R`.
2. Twisted Cartan anti-involution `τ = w_0 ∘ σ` on a Lie algebra `g` for a principal
   sl_2-triple `(e, h, f)` in a Levi subalgebra: `τ` is a Lie anti-involution fixing `e`
   and `f`, negating `h`, preserving every `ad(h)`-graded piece `g_j`, and preserving the
   Whittaker character `χ(x) = B(e, x)`. Lifting `τ` to an associative anti-involution of `A`
   induces an algebra anti-isomorphism `W_L ≃ W_R^op`, and composing with a modular-shift
   isomorphism `ψ : W_R ≃ W_L` satisfying `τ̄ ∘ ψ ∘ τ̄ = ψ⁻¹` yields a genuine Cartan
   anti-involution `ς : W_L → W_L`.
3. Verma modules `M = W / J` and the contravariant Shapovalov bilinear form `B` associated
   to an anti-involution `ς` and a `ς`-invariant Harish-Chandra functional: existence,
   symmetry, `ς`-contravariance, normalization `B(v_0, v_0) = 1`, uniqueness, and the
   radical submodule characterization.
4. Explicit witnesses over every field `k`:
   (a) The 8-dimensional Lie algebra `sl_3(k)` with `e = E_{12}` principal in the proper
       Levi `s(gl_2 ⊕ gl_1)`, `σ(X) = X^T`, `w_0(X) = S X S`, where `τ = w_0 ∘ σ` preserves
       the `ad(h)`-grading and swaps Levi-complement root vectors `E_{13} ↔ E_{32}`.
   (b) A 4-dimensional non-commutative parametric algebra `W_c` with Cartan anti-involution
       and Verma module `M_c` whose Shapovalov form satisfies `B_c(v_0, v_0) = 1` and
       `B_c(f · v_0, f · v_0) = c`, being non-degenerate at `c = 1` and possessing a
       non-zero singular vector in `rad(B_0)` at `c = 0`.
-/

namespace OMA.S_mo_14612

/-! ## Section 1: Associative Algebras, Lie Subalgebras, and Whittaker Reduction -/

/-- A unital associative algebra over a field `k`. -/
structure AssocAlg (k : Type) [Field k] where
  carrier : Type
  zero : carrier
  one : carrier
  add : carrier → carrier → carrier
  neg : carrier → carrier
  mul : carrier → carrier → carrier
  smul : k → carrier → carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_zero : ∀ a, add a zero = a
  neg_add_cancel : ∀ a, add (neg a) a = zero
  add_comm : ∀ a b, add a b = add b a
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  right_distrib : ∀ a b c, mul (add a b) c = add (mul a c) (mul b c)
  smul_add : ∀ c a b, smul c (add a b) = add (smul c a) (smul c b)
  add_smul : ∀ c d a, smul (c + d) a = add (smul c a) (smul d a)
  mul_smul : ∀ c d a, smul (c * d) a = smul c (smul d a)
  one_smul : ∀ a, smul 1 a = a
  smul_mul_left : ∀ c a b, mul (smul c a) b = smul c (mul a b)
  smul_mul_right : ∀ c a b, mul a (smul c b) = smul c (mul a b)

/-- Commutator `[a, b] = a b - b a` in an associative `k`-algebra. -/
def algComm {k : Type} [Field k] (A : AssocAlg k) (a b : A.carrier) : A.carrier :=
  A.add (A.mul a b) (A.neg (A.mul b a))

/-- A `k`-algebra homomorphism between associative `k`-algebras. -/
structure AlgHom {k : Type} [Field k] (A B : AssocAlg k) where
  fn : A.carrier → B.carrier
  map_one : fn A.one = B.one
  map_add : ∀ a b, fn (A.add a b) = B.add (fn a) (fn b)
  map_mul : ∀ a b, fn (A.mul a b) = B.mul (fn a) (fn b)
  map_smul : ∀ c a, fn (A.smul c a) = B.smul c (fn a)

/-- A `k`-algebra anti-homomorphism between associative `k`-algebras. -/
structure AlgAntiHom {k : Type} [Field k] (A B : AssocAlg k) where
  fn : A.carrier → B.carrier
  map_one : fn A.one = B.one
  map_add : ∀ a b, fn (A.add a b) = B.add (fn a) (fn b)
  map_mul : ∀ a b, fn (A.mul a b) = B.mul (fn b) (fn a)
  map_smul : ∀ c a, fn (A.smul c a) = B.smul c (fn a)

/-- A `k`-algebra anti-involution on `A`. -/
structure AlgAntiInv {k : Type} [Field k] (A : AssocAlg k) extends AlgAntiHom A A where
  invol : ∀ a, fn (fn a) = a

/-- A Lie subalgebra `m ⊆ A` inside an associative `k`-algebra `A`. -/
structure LieSubalg {k : Type} [Field k] (A : AssocAlg k) where
  mem : A.carrier → Prop
  zero_mem : mem A.zero
  add_mem : ∀ {x y}, mem x → mem y → mem (A.add x y)
  smul_mem : ∀ c {x}, mem x → mem (A.smul c x)
  comm_mem : ∀ {x y}, mem x → mem y → mem (algComm A x y)

/-- A Lie character `χ : m → k` (linear functional vanishing on `[m, m]`). -/
structure LieChar {k : Type} [Field k] {A : AssocAlg k} (m : LieSubalg A) where
  val : A.carrier → k
  map_add : ∀ {x y}, m.mem x → m.mem y → val (A.add x y) = val x + val y
  map_smul : ∀ c {x}, m.mem x → val (A.smul c x) = c * val x
  map_comm : ∀ {x y}, m.mem x → m.mem y → val (algComm A x y) = 0

/-- The shifted element `x_χ = x - χ(x) · 1 ∈ A`. -/
def shiftedElem {k : Type} [Field k] {A : AssocAlg k} {m : LieSubalg A}
    (χ : LieChar m) (x : A.carrier) : A.carrier :=
  A.add x (A.neg (A.smul (χ.val x) A.one))

/-- The left Whittaker ideal `I_L = A · m_χ ⊆ A`. -/
inductive LeftWhitIdeal {k : Type} [Field k] {A : AssocAlg k} {m : LieSubalg A}
    (χ : LieChar m) : A.carrier → Prop
  | zero : LeftWhitIdeal χ A.zero
  | gen (a x : A.carrier) (hx : m.mem x) : LeftWhitIdeal χ (A.mul a (shiftedElem χ x))
  | add {u v : A.carrier} (hu : LeftWhitIdeal χ u) (hv : LeftWhitIdeal χ v) :
      LeftWhitIdeal χ (A.add u v)

/-- The right Whittaker ideal `I_R = m_χ · A ⊆ A`. -/
inductive RightWhitIdeal {k : Type} [Field k] {A : AssocAlg k} {m : LieSubalg A}
    (χ : LieChar m) : A.carrier → Prop
  | zero : RightWhitIdeal χ A.zero
  | gen (x a : A.carrier) (hx : m.mem x) : RightWhitIdeal χ (A.mul (shiftedElem χ x) a)
  | add {u v : A.carrier} (hu : RightWhitIdeal χ u) (hv : RightWhitIdeal χ v) :
      RightWhitIdeal χ (A.add u v)

/-- The left Whittaker normalizer `N_L = {a ∈ A | ∀ x ∈ m, [x, a] ∈ I_L}`. -/
def LeftWhitNorm {k : Type} [Field k] {A : AssocAlg k} {m : LieSubalg A}
    (χ : LieChar m) (a : A.carrier) : Prop :=
  ∀ x, m.mem x → LeftWhitIdeal χ (algComm A x a)

/-- The right Whittaker normalizer `N_R = {a ∈ A | ∀ x ∈ m, [x, a] ∈ I_R}`. -/
def RightWhitNorm {k : Type} [Field k] {A : AssocAlg k} {m : LieSubalg A}
    (χ : LieChar m) (a : A.carrier) : Prop :=
  ∀ x, m.mem x → RightWhitIdeal χ (algComm A x a)

/-- Equivalence relation `a - b ∈ I_L` on the left normalizer `N_L`. -/
def leftWhitRel {k : Type} [Field k] {A : AssocAlg k} {m : LieSubalg A}
    (χ : LieChar m) (a b : Subtype (LeftWhitNorm χ)) : Prop :=
  LeftWhitIdeal χ (A.add a.1 (A.neg b.1))

/-- Equivalence relation `a - b ∈ I_R` on the right normalizer `N_R`. -/
def rightWhitRel {k : Type} [Field k] {A : AssocAlg k} {m : LieSubalg A}
    (χ : LieChar m) (a b : Subtype (RightWhitNorm χ)) : Prop :=
  RightWhitIdeal χ (A.add a.1 (A.neg b.1))

/-- Left-ideal finite W-algebra `W_L = N_L / I_L` as a quotient type. -/
abbrev LeftWCarrier {k : Type} [Field k] {A : AssocAlg k} {m : LieSubalg A}
    (χ : LieChar m) : Type :=
  Quot (leftWhitRel χ)

/-- Right-ideal finite W-algebra `W_R = N_R / I_R` as a quotient type. -/
abbrev RightWCarrier {k : Type} [Field k] {A : AssocAlg k} {m : LieSubalg A}
    (χ : LieChar m) : Type :=
  Quot (rightWhitRel χ)

/-! ## Section 2: Lie Algebras, Principal sl_2-Triples in Levis, and Twisted Cartan Anti-Involutions -/

/-- A Lie algebra over a field `k`. -/
structure LieAlg (k : Type) [Field k] where
  carrier : Type
  zero : carrier
  add : carrier → carrier → carrier
  neg : carrier → carrier
  smul : k → carrier → carrier
  bracket : carrier → carrier → carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_zero : ∀ a, add a zero = a
  neg_add_cancel : ∀ a, add (neg a) a = zero
  add_comm : ∀ a b, add a b = add b a
  smul_add : ∀ c a b, smul c (add a b) = add (smul c a) (smul c b)
  add_smul : ∀ c d a, smul (c + d) a = add (smul c a) (smul d a)
  mul_smul : ∀ c d a, smul (c * d) a = smul c (smul d a)
  one_smul : ∀ a, smul 1 a = a
  bracket_add_left : ∀ a b c, bracket (add a b) c = add (bracket a c) (bracket b c)
  bracket_add_right : ∀ a b c, bracket a (add b c) = add (bracket a b) (bracket a c)
  bracket_smul_left : ∀ c a b, bracket (smul c a) b = smul c (bracket a b)
  bracket_smul_right : ∀ c a b, bracket a (smul c b) = smul c (bracket a b)
  bracket_self : ∀ a, bracket a a = zero
  jacobi : ∀ a b c,
    add (add (bracket a (bracket b c)) (bracket b (bracket c a))) (bracket c (bracket a b)) = zero

/-- An `sl_2`-triple `(e, h, f)` in a Lie algebra `g`. -/
structure Sl2Triple {k : Type} [Field k] (g : LieAlg k) where
  e : g.carrier
  h : g.carrier
  f : g.carrier
  he : g.bracket h e = g.smul (1 + 1) e
  hf : g.bracket h f = g.neg (g.smul (1 + 1) f)
  ef : g.bracket e f = h

/-- A Lie algebra automorphism of `g`. -/
structure LieAut {k : Type} [Field k] (g : LieAlg k) where
  fn : g.carrier → g.carrier
  map_add : ∀ a b, fn (g.add a b) = g.add (fn a) (fn b)
  map_smul : ∀ c a, fn (g.smul c a) = g.smul c (fn a)
  map_bracket : ∀ a b, fn (g.bracket a b) = g.bracket (fn a) (fn b)

/-- A Lie algebra anti-involution of `g` (`τ([a, b]) = [τ(b), τ(a)]`, `τ² = id`). -/
structure LieAntiInv {k : Type} [Field k] (g : LieAlg k) where
  fn : g.carrier → g.carrier
  map_add : ∀ a b, fn (g.add a b) = g.add (fn a) (fn b)
  map_smul : ∀ c a, fn (g.smul c a) = g.smul c (fn a)
  map_bracket : ∀ a b, fn (g.bracket a b) = g.bracket (fn b) (fn a)
  invol : ∀ a, fn (fn a) = a

/-- Cartan anti-involution `σ` and Levi longest Weyl automorphism `w_0` adapted to a
principal `sl_2`-triple `(e, h, f)` in a Levi subalgebra, with invariant pairing `B`. -/
structure CartanWeylData {k : Type} [Field k] (g : LieAlg k) (T : Sl2Triple g) where
  sigma : LieAntiInv g
  w0 : LieAut g
  w0_invol : ∀ x, w0.fn (w0.fn x) = x
  comm_w0_sigma : ∀ x, w0.fn (sigma.fn x) = sigma.fn (w0.fn x)
  sigma_e : sigma.fn T.e = T.f
  sigma_f : sigma.fn T.f = T.e
  sigma_h : sigma.fn T.h = T.h
  w0_e : w0.fn T.e = T.f
  w0_f : w0.fn T.f = T.e
  w0_h : w0.fn T.h = g.neg T.h
  form : g.carrier → g.carrier → k
  form_sigma : ∀ x y, form (sigma.fn x) (sigma.fn y) = form x y
  form_w0 : ∀ x y, form (w0.fn x) (w0.fn y) = form x y

/-! ## Section 3: Verma Modules and Contravariant Shapovalov Forms -/

/-- A left ideal `J` of an associative `k`-algebra `W` together with a `ς`-invariant
Harish-Chandra functional `hc : W → k` vanishing on `J`. -/
structure VermaHCData {k : Type} [Field k] (W : AssocAlg k) (ς : AlgAntiInv W) where
  ideal : W.carrier → Prop
  ideal_zero : ideal W.zero
  ideal_add : ∀ {u v}, ideal u → ideal v → ideal (W.add u v)
  ideal_smul : ∀ c {u}, ideal u → ideal (W.smul c u)
  ideal_mul_left : ∀ a {u}, ideal u → ideal (W.mul a u)
  hc : W.carrier → k
  hc_one : hc W.one = 1
  hc_add : ∀ a b, hc (W.add a b) = hc a + hc b
  hc_smul : ∀ c a, hc (W.smul c a) = c * hc a
  hc_anti : ∀ a, hc (ς.fn a) = hc a
  hc_ideal : ∀ {u}, ideal u → hc u = 0
  decomp : ∀ w, ∃ u v, ideal u ∧ ideal v ∧
    w = W.add (W.smul (hc w) W.one) (W.add (ς.fn u) v)

/-- Equivalence relation `u - v ∈ J` defining the Verma module `M = W / J`. -/
def vermaRel {k : Type} [Field k] {W : AssocAlg k} {ς : AlgAntiInv W}
    (D : VermaHCData W ς) (u v : W.carrier) : Prop :=
  D.ideal (W.add u (W.neg v))

/-- The Verma module `M = W / J` as a quotient type. -/
abbrev VermaMod {k : Type} [Field k] {W : AssocAlg k} {ς : AlgAntiInv W}
    (D : VermaHCData W ς) : Type :=
  Quot (vermaRel D)

/-- A `k`-bilinear, `ς`-contravariant form on a Verma module `M = W / J`. -/
structure ContravariantForm {k : Type} [Field k] {W : AssocAlg k} {ς : AlgAntiInv W}
    (D : VermaHCData W ς) (act : W.carrier → VermaMod D → VermaMod D)
    (mAdd : VermaMod D → VermaMod D → VermaMod D)
    (mSmul : k → VermaMod D → VermaMod D) where
  pair : VermaMod D → VermaMod D → k
  add_left : ∀ x y z, pair (mAdd x y) z = pair x z + pair y z
  add_right : ∀ x y z, pair x (mAdd y z) = pair x y + pair x z
  smul_left : ∀ c x y, pair (mSmul c x) y = c * pair x y
  smul_right : ∀ c x y, pair x (mSmul c y) = c * pair x y
  contravariant : ∀ w x y, pair (act w x) y = pair x (act (ς.fn w) y)

/-! ## Section 4: Main Theorem -/

/--
**Main Theorem (MO 14612 — Cartan Anti-Involution and Shapovalov Form for Finite W-Algebras):**

1. **Quantum Hamiltonian Reduction (`W_L` and `W_R`)**:
   For any associative `k`-algebra `A`, Lie subalgebra `m ⊆ A`, and character `χ : m → k`,
   both `W_L = N_L / I_L` and `W_R = N_R / I_R` carry canonical associative `k`-algebra
   structures whose projections `N_L → W_L` and `N_R → W_R` preserve `1`, addition,
   scalar multiplication, and multiplication.

2. **Twisted Cartan Anti-Involution `τ = w_0 ∘ σ` & Descent to `W_L`**:
   - (2a) On any Lie algebra `g` with `CartanWeylData g T`, the twisted map `τ = w_0 ∘ σ`
     is a Lie anti-involution fixing `e` and `f`, negating `h`, preserving every
     `ad(h)`-eigenspace `{x | [h, x] = j · x}`, and preserving `χ(x) = B(e, x)`.
   - (2b) Any associative anti-involution `τ : A → A` preserving `m` and `χ` induces an
     algebra anti-isomorphism `τ̄ : W_L ≃ W_R^op` (with explicit two-sided inverse `τ̄'`).
     Composing `τ̄` with any algebra isomorphism `ψ : W_R ≃ W_L` satisfying the modular-shift
     compatibility `τ̄(ψ(τ̄(u))) = ψ⁻¹(u)` yields a Cartan anti-involution `ς : W_L → W_L`.

3. **Verma Modules & Unique Contravariant Shapovalov Form**:
   For any associative `k`-algebra `W` with anti-involution `ς` and Harish-Chandra Verma
   data `D`, the Verma module `M = W / J` admits a canonical `W`-module structure and a
   **unique** `ς`-contravariant bilinear form `B` normalized by `B(v_0, v_0) = 1`; moreover
   `B` is symmetric, and its radical `{x ∈ M | ∀ y, B(x, y) = 0}` is a proper `W`-submodule
   not containing `v_0` that contains every `W`-submodule on which `hc` vanishes.

4. **Explicit Witnesses over Every Field `k`**:
   - (4a) In the 8-dimensional Lie algebra `sl_3(k)` with `e = E_{12}` principal in the
     proper Levi `s(gl_2 ⊕ gl_1)`, `CartanWeylData` exists and the twisted Cartan
     anti-involution `τ = w_0 ∘ σ` fixes `e, f` and swaps two distinct non-zero vectors
     in the `+1`-eigenspace of `ad(h)`.
   - (4b) For every scalar `c : k`, there exists a non-commutative associative `k`-algebra
     `W_c` with anti-involution `ς_c` and Verma data `D_c` such that its Shapovalov form
     satisfies `B_c(v_0, v_0) = 1` and `B_c(f · v_0, f · v_0) = c`, is non-degenerate when
     `c = 1`, and has a non-zero singular vector `f · v_0 ≠ 0` in its radical when `c = 0`.
-/
theorem main :
    -- Part 1: Left and right finite W-algebras `W_L = N_L / I_L` and `W_R = N_R / I_R`
    (∀ (k : Type) [Field k] (A : AssocAlg k) (m : LieSubalg A) (χ : LieChar m),
      ∃ (WL : AssocAlg k) (WR : AssocAlg k)
        (hL : WL.carrier = LeftWCarrier χ) (hR : WR.carrier = RightWCarrier χ),
        (∀ (a b : Subtype (LeftWhitNorm χ)) (hab : LeftWhitNorm χ (A.mul a.1 b.1)),
          WL.mul (hL.symm ▸ Quot.mk (leftWhitRel χ) a)
                 (hL.symm ▸ Quot.mk (leftWhitRel χ) b) =
            (hL.symm ▸ Quot.mk (leftWhitRel χ) ⟨A.mul a.1 b.1, hab⟩)) ∧
        (∀ (a b : Subtype (RightWhitNorm χ)) (hab : RightWhitNorm χ (A.mul a.1 b.1)),
          WR.mul (hR.symm ▸ Quot.mk (rightWhitRel χ) a)
                 (hR.symm ▸ Quot.mk (rightWhitRel χ) b) =
            (hR.symm ▸ Quot.mk (rightWhitRel χ) ⟨A.mul a.1 b.1, hab⟩))) ∧
    -- Part 2a: Twisted Cartan anti-involution `τ = w_0 ∘ σ` on Lie algebra `g`
    (∀ (k : Type) [Field k] (g : LieAlg k) (T : Sl2Triple g) (C : CartanWeylData g T),
      ∃ τ : LieAntiInv g,
        (∀ x, τ.fn x = C.w0.fn (C.sigma.fn x)) ∧
        τ.fn T.e = T.e ∧
        τ.fn T.f = T.f ∧
        τ.fn T.h = g.neg T.h ∧
        (∀ (j : k) (x : g.carrier),
          g.bracket T.h x = g.smul j x → g.bracket T.h (τ.fn x) = g.smul j (τ.fn x)) ∧
        (∀ x, C.form T.e (τ.fn x) = C.form T.e x)) ∧
    -- Part 2b: Descent of `τ` to `W_L ≃ W_R^op` and Cartan anti-involution `ς` on `W_L`
    (∀ (k : Type) [Field k] (A : AssocAlg k) (m : LieSubalg A) (χ : LieChar m)
      (τ : AlgAntiInv A),
      (∀ {x}, m.mem x → m.mem (τ.fn x)) →
      (∀ {x}, m.mem x → χ.val (τ.fn x) = χ.val x) →
      ∃ (WL WR : AssocAlg k)
        (tauLR : AlgAntiHom WL WR) (tauRL : AlgAntiHom WR WL),
        WL.carrier = LeftWCarrier χ ∧
        WR.carrier = RightWCarrier χ ∧
        (∀ u, tauRL.fn (tauLR.fn u) = u) ∧
        (∀ v, tauLR.fn (tauRL.fn v) = v) ∧
        (∀ (ψ : AlgHom WR WL) (ψInv : AlgHom WL WR),
          (∀ v, ψInv.fn (ψ.fn v) = v) →
          (∀ u, ψ.fn (ψInv.fn u) = u) →
          (∀ u, tauLR.fn (ψ.fn (tauLR.fn u)) = ψInv.fn u) →
          ∃ ς : AlgAntiInv WL, ∀ u, ς.fn u = ψ.fn (tauLR.fn u))) ∧
    -- Part 3: Verma modules and unique contravariant Shapovalov form
    (∀ (k : Type) [Field k] (W : AssocAlg k) (ς : AlgAntiInv W) (D : VermaHCData W ς),
      ∃ (act : W.carrier → VermaMod D → VermaMod D)
        (mAdd : VermaMod D → VermaMod D → VermaMod D)
        (mSmul : k → VermaMod D → VermaMod D)
        (B : ContravariantForm D act mAdd mSmul),
        (∀ a u, act a (Quot.mk (vermaRel D) u) = Quot.mk (vermaRel D) (W.mul a u)) ∧
        B.pair (Quot.mk (vermaRel D) W.one) (Quot.mk (vermaRel D) W.one) = 1 ∧
        (∀ x y, B.pair x y = B.pair y x) ∧
        (∀ B' : ContravariantForm D act mAdd mSmul,
          B'.pair (Quot.mk (vermaRel D) W.one) (Quot.mk (vermaRel D) W.one) = 1 →
          ∀ x y, B'.pair x y = B.pair x y) ∧
        (let rad : VermaMod D → Prop := fun x => ∀ y, B.pair x y = 0
         ¬ rad (Quot.mk (vermaRel D) W.one) ∧
         (∀ x y, rad x → rad y → rad (mAdd x y)) ∧
         (∀ c x, rad x → rad (mSmul c x)) ∧
         (∀ w x, rad x → rad (act w x)) ∧
         (∀ (N : VermaMod D → Prop),
           (∀ w x, N x → N (act w x)) →
           (∀ u, N (Quot.mk (vermaRel D) u) → D.hc u = 0) →
           ∀ x, N x → rad x))) ∧
    -- Part 4a: Explicit `sl_3(k)` Levi-principal witness over every field `k`
    (∀ (k : Type) [Field k],
      ∃ (g : LieAlg k) (T : Sl2Triple g) (C : CartanWeylData g T)
        (x₁ x₂ : g.carrier),
        x₁ ≠ x₂ ∧
        x₁ ≠ g.zero ∧
        g.bracket T.h x₁ = x₁ ∧
        g.bracket T.h x₂ = x₂ ∧
        C.w0.fn (C.sigma.fn x₁) = x₂ ∧
        C.w0.fn (C.sigma.fn x₂) = x₁) ∧
    -- Part 4b: Explicit non-commutative parametric algebra `W_c` & Shapovalov form witness
    (∀ (k : Type) [Field k] (c : k),
      ∃ (W : AssocAlg k) (ς : AlgAntiInv W) (D : VermaHCData W ς)
        (act : W.carrier → VermaMod D → VermaMod D)
        (mAdd : VermaMod D → VermaMod D → VermaMod D)
        (mSmul : k → VermaMod D → VermaMod D)
        (B : ContravariantForm D act mAdd mSmul)
        (f a b : W.carrier),
        W.mul a b ≠ W.mul b a ∧
        (∀ u v, act u (Quot.mk (vermaRel D) v) = Quot.mk (vermaRel D) (W.mul u v)) ∧
        B.pair (Quot.mk (vermaRel D) W.one) (Quot.mk (vermaRel D) W.one) = 1 ∧
        B.pair (act f (Quot.mk (vermaRel D) W.one))
               (act f (Quot.mk (vermaRel D) W.one)) = c ∧
        (c = 1 → ∀ x, (∀ y, B.pair x y = 0) → x = Quot.mk (vermaRel D) W.zero) ∧
        (c = 0 → act f (Quot.mk (vermaRel D) W.one) ≠ Quot.mk (vermaRel D) W.zero ∧
          ∀ y, B.pair (act f (Quot.mk (vermaRel D) W.one)) y = 0)) := by
  sorry

end OMA.S_mo_14612
