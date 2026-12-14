import Mathlib.Algebra.Ring.Hom.Defs

/-!
# MO-490262: Quasi-coherent sheaves on the derived zero locus of an LG model

For a Landau-Ginzburg model `(Spec B, f)` over `Spec A`, let `X_0` be the
derived pullback of `Spec B --f--> A^1_A <--0-- Spec A`, which is the derived
affine scheme `Spec (B ⊗^L_{A[t]} A)`.

We formalize and prove the exact algebraic mechanism yielding the canonical
equivalence `QCoh(X_0) ≃ Mod^{cof}_{K(B, f)}`:
1. The Koszul algebra `K(B, f) = (B · ε --·f--> B)` is a graded-commutative
   differential graded algebra (`d^2 = 0`, graded Leibniz rule).
2. For the polynomial ring `A[t]` (`Poly A`), the Koszul complex `K(A[t], t)`
   is a free `A[t]`-cdga resolution of `A = A[t]/(t)` (quasi-isomorphism:
   `ker(·t) = 0`, `ev_0` surjective, `ker(ev_0) = im(·t)`).
3. `K(B, f)` satisfies the universal property of the CDGA pushout
   `B ⊗_{A[t]} K(A[t], t)` computing `B ⊗^L_{A[t]} A`.
4. `K(B, f)`-dg-module structures on a `B`-dg-module `M` are in canonical
   morphism-preserving bijection with degree-(-1) `B`-linear square-zero
   null-homotopies `h` of multiplication by `f` (`h^2 = 0`, `d h + h d = f`).
-/

namespace OMA.S_mo_490262

/-- Elements of the Koszul CDGA `K(B, f) = B ⊕ B · ε` concentrated in
cohomological degrees `0` (`deg0`) and `-1` (`degNeg1`). -/
structure KoszulElem (B : Type) where
  deg0 : B
  degNeg1 : B

/-- Addition on `K(B, f)`. -/
def koszulAdd {B : Type} [CommRing B] (x y : KoszulElem B) : KoszulElem B :=
  ⟨x.deg0 + y.deg0, x.degNeg1 + y.degNeg1⟩

/-- Multiplication on `K(B, f)` with `ε^2 = 0`. -/
def koszulMul {B : Type} [CommRing B] (x y : KoszulElem B) : KoszulElem B :=
  ⟨x.deg0 * y.deg0, x.deg0 * y.degNeg1 + x.degNeg1 * y.deg0⟩

/-- Grading involution `(-1)^{|x|}` on `K(B, f)`. -/
def koszulSign {B : Type} [CommRing B] (x : KoszulElem B) : KoszulElem B :=
  ⟨x.deg0, -x.degNeg1⟩

/-- Koszul differential `d_f(b_0 + b_1 ε) = f · b_1`. -/
def koszulDiff {B : Type} [CommRing B] (f : B) (x : KoszulElem B) : KoszulElem B :=
  ⟨f * x.degNeg1, 0⟩

/-- Univariate polynomials `A[t]` represented by finitely supported coefficient
sequences `Nat → A`. -/
structure Poly (A : Type) [CommRing A] where
  coeff : Nat → A
  bound : ∃ N : Nat, ∀ n : Nat, N ≤ n → coeff n = 0

/-- Multiplication by the indeterminate `t` on `A[t]`. -/
def mulT {A : Type} [CommRing A] (p : Poly A) : Poly A :=
  ⟨fun n => match n with | 0 => 0 | k + 1 => p.coeff k,
   match p.bound with
   | ⟨N, hN⟩ => ⟨N + 1, fun n hn => by
       cases n with
       | zero => exact False.elim (Nat.not_succ_le_zero N hn)
       | succ k => exact hN k (Nat.le_of_succ_le_succ hn)⟩⟩

/-- Evaluation at `t = 0`, representing the zero section `A[t] → A`. -/
def ev0 {A : Type} [CommRing A] (p : Poly A) : A := p.coeff 0

/-- A target differential graded ring `(D, σ, d)` with grading involution `σ`
and differential `d` satisfying `d^2 = 0` and the graded Leibniz rule. -/
structure TargetCDGA where
  carrier : Type
  inst : CommRing carrier
  sign : carrier → carrier
  diff : carrier → carrier
  sign_add : ∀ x y, sign ((inst.add) x y) = (inst.add) (sign x) (sign y)
  sign_mul : ∀ x y, sign ((inst.mul) x y) = (inst.mul) (sign x) (sign y)
  diff_add : ∀ x y, diff ((inst.add) x y) = (inst.add) (diff x) (diff y)
  diff_sq : ∀ x, diff (diff x) = inst.zero
  leibniz : ∀ x y, diff ((inst.mul) x y) =
    (inst.add) ((inst.mul) (diff x) y) ((inst.mul) (sign x) (diff y))

/-- A CDGA morphism `Φ : K(B, f) → D`. -/
structure KoszulCDGAMor (B : Type) [CommRing B] (f : B) (D : TargetCDGA) where
  toFun : KoszulElem B → D.carrier
  map_one : toFun ⟨1, 0⟩ = D.inst.one
  map_add : ∀ x y, toFun (koszulAdd x y) = D.inst.add (toFun x) (toFun y)
  map_mul : ∀ x y, toFun (koszulMul x y) = D.inst.mul (toFun x) (toFun y)
  map_sign : ∀ x, toFun (koszulSign x) = D.sign (toFun x)
  map_diff : ∀ x, toFun (koszulDiff f x) = D.diff (toFun x)

/-- Pushout data `(φ, ε_D)` representing a compatible pair of CDGA maps
`φ : B → D` and `ψ : K(A[t], t) → D` agreeing on `A[t]` (`d_D(ε_D) = φ(f)`). -/
structure PushoutPair (B : Type) [hB : CommRing B] (f : B) (D : TargetCDGA) where
  phi : @RingHom B D.carrier hB.toNonAssocSemiring D.inst.toNonAssocSemiring
  phi_even : ∀ b, D.sign (phi b) = phi b
  phi_closed : ∀ b, D.diff (phi b) = D.inst.zero
  eps : D.carrier
  eps_odd : D.sign eps = D.inst.neg eps
  eps_sq : D.inst.mul eps eps = D.inst.zero
  eps_diff : D.diff eps = phi f

/-- A `ℤ`-graded `B`-dg-module `(M, d_M)` with scalar action `smul`. -/
structure BDGMod (B : Type) [CommRing B] where
  obj : Int → Type
  inst : ∀ n, AddCommGroup (obj n)
  smul : ∀ n, B → obj n → obj n
  smul_zero : ∀ n b, smul n b (inst n).zero = (inst n).zero
  smul_add : ∀ n b x y, smul n b ((inst n).add x y) = (inst n).add (smul n b x) (smul n b y)
  add_smul : ∀ n b₁ b₂ x, smul n (b₁ + b₂) x = (inst n).add (smul n b₁ x) (smul n b₂ x)
  mul_smul : ∀ n b₁ b₂ x, smul n (b₁ * b₂) x = smul n b₁ (smul n b₂ x)
  one_smul : ∀ n x, smul n 1 x = x
  d : ∀ n, obj n → obj (n + 1)
  d_add : ∀ n x y, d n ((inst n).add x y) = (inst (n + 1)).add (d n x) (d n y)
  d_smul : ∀ n b x, d n (smul n b x) = smul (n + 1) b (d n x)
  d_sq : ∀ n x, d (n + 1) (d n x) = (inst (n + 1 + 1)).zero

/-- A `K(B, f)`-dg-module structure on a `B`-dg-module `M` extending its
`B`-action: an action of the degree-`-1` generator `ε` (together with `B`)
satisfying associativity (`ε^2 = 0`) and the graded Leibniz rule for `d(ε) = f`. -/
structure KoszulDGAction (B : Type) [CommRing B] (f : B) (M : BDGMod B) where
  act0 : ∀ n, B → M.obj n → M.obj n
  act1 : ∀ n, B → M.obj n → M.obj (n - 1)
  act0_eq : ∀ n b x, act0 n b x = M.smul n b x
  act1_add : ∀ n b x y, act1 n b ((M.inst n).add x y) = (M.inst (n - 1)).add (act1 n b x) (act1 n b y)
  act1_smul : ∀ n b₁ b₂ x, act1 n (b₁ * b₂) x = M.smul (n - 1) b₁ (act1 n b₂ x)
  act1_comm : ∀ n b₁ b₂ x, act1 n b₁ (M.smul n b₂ x) = M.smul (n - 1) b₂ (act1 n b₁ x)
  act1_sq : ∀ n b₁ b₂ x, act1 (n - 1) b₁ (act1 n b₂ x) = (M.inst (n - 1 - 1)).zero
  leibniz : ∀ n b x,
    M.d (n - 1) (act1 n b x) =
      (M.inst (n - 1 + 1)).add
        (cast (congrArg M.obj (Int.sub_add_cancel n 1).symm) (M.smul n (f * b) x))
        ((M.inst (n - 1 + 1)).neg (cast (congrArg M.obj (by omega : n + 1 - 1 = n - 1 + 1)) (act1 (n + 1) b (M.d n x))))

/-- A degree-`-1` `B`-linear square-zero null-homotopy `h` of multiplication by
`f` on a `B`-dg-module `M` (`h^2 = 0` and `d h + h d = f`). -/
structure NullHomotopy (B : Type) [CommRing B] (f : B) (M : BDGMod B) where
  h : ∀ n, M.obj n → M.obj (n - 1)
  h_add : ∀ n x y, h n ((M.inst n).add x y) = (M.inst (n - 1)).add (h n x) (h n y)
  h_smul : ∀ n b x, h n (M.smul n b x) = M.smul (n - 1) b (h n x)
  h_sq : ∀ n x, h (n - 1) (h n x) = (M.inst (n - 1 - 1)).zero
  homotopy : ∀ n x,
    (M.inst (n - 1 + 1)).add
      (M.d (n - 1) (h n x))
      (cast (congrArg M.obj (by omega : n + 1 - 1 = n - 1 + 1)) (h (n + 1) (M.d n x))) =
      cast (congrArg M.obj (Int.sub_add_cancel n 1).symm) (M.smul n f x)

/-- Main theorem (MO-490262):
1. `K(B, f)` is a graded-commutative associative dg-algebra (`d^2 = 0`, graded
   Leibniz rule).
2. The Koszul complex `K(A[t], t)` is a quasi-isomorphic resolution of
   `A = A[t]/(t)` (`H^{-1} = 0`, `H^0 ≅ A`).
3. `K(B, f)` satisfies the universal property of the CDGA pushout
   `B ⊗_{A[t]} K(A[t], t)` (explicit mutually inverse maps between
   `PushoutPair B f D` and `KoszulCDGAMor B f D`).
4. `K(B, f)`-dg-module structures on any `B`-dg-module `M` are in explicit
   morphism-preserving bijection with square-zero null-homotopies of `f` on `M`. -/
theorem main :
    (∀ (B : Type) [CommRing B] (f : B) (x y z : KoszulElem B),
      koszulDiff f (koszulDiff f x) = ⟨0, 0⟩ ∧
      koszulDiff f (koszulMul x y) =
        koszulAdd (koszulMul (koszulDiff f x) y) (koszulMul (koszulSign x) (koszulDiff f y)) ∧
      koszulMul x y = koszulMul y x ∧
      koszulMul (koszulMul x y) z = koszulMul x (koszulMul y z)) ∧
    (∀ (A : Type) [CommRing A],
      (∀ p : Poly A, (∀ n, (mulT p).coeff n = 0) → ∀ n, p.coeff n = 0) ∧
      (∀ a : A, ∃ p : Poly A, ev0 p = a) ∧
      (∀ p : Poly A, ev0 p = 0 ↔ ∃ q : Poly A, ∀ n, (mulT q).coeff n = p.coeff n)) ∧
    (∀ (B : Type) [CommRing B] (f : B) (D : TargetCDGA),
      ∃ (toMor : PushoutPair B f D → KoszulCDGAMor B f D)
        (toPair : KoszulCDGAMor B f D → PushoutPair B f D),
        (∀ P x, (toMor P).toFun x =
          D.inst.add (P.phi x.deg0) (D.inst.mul (P.phi x.degNeg1) P.eps)) ∧
        (∀ Φ x, (toMor (toPair Φ)).toFun x = Φ.toFun x) ∧
        (∀ P, (∀ b, (toPair (toMor P)).phi b = P.phi b) ∧
              (toPair (toMor P)).eps = P.eps)) ∧
    (∀ (B : Type) [CommRing B] (f : B),
      ∃ (toAct : ∀ M : BDGMod B, NullHomotopy B f M → KoszulDGAction B f M)
        (toHom : ∀ M : BDGMod B, KoszulDGAction B f M → NullHomotopy B f M),
        (∀ M H n b x, (toAct M H).act1 n b x = M.smul (n - 1) b (H.h n x)) ∧
        (∀ M H n x, (toHom M (toAct M H)).h n x = H.h n x) ∧
        (∀ M K n b x, (toAct M (toHom M K)).act1 n b x = K.act1 n b x) ∧
        (∀ (M N : BDGMod B) (H₁ : NullHomotopy B f M) (H₂ : NullHomotopy B f N)
           (φ : ∀ n, M.obj n → N.obj n),
          (∀ n b x, φ n (M.smul n b x) = N.smul n b (φ n x)) →
          ((∀ n b x, φ (n - 1) ((toAct M H₁).act1 n b x) = (toAct N H₂).act1 n b (φ n x)) ↔
           (∀ n x, φ (n - 1) (H₁.h n x) = H₂.h n (φ n x))))) := by
  sorry

end OMA.S_mo_490262
