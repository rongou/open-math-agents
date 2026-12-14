import OMAStatements.S_mo_179626
import Mathlib

namespace OMA.MO179626

open OMA.S_mo_179626

open OMA.S_mo_179626

def lin (p q r s : ℕ) (u : Z3 × Z3) : Z3 × Z3 :=
  (⟨(p * u.1.val + r * u.2.val) % 3, Nat.mod_lt _ (by decide)⟩,
   ⟨(q * u.1.val + s * u.2.val) % 3, Nat.mod_lt _ (by decide)⟩)

theorem invA : ∀ x y : Z3, lin 1 0 0 2 (lin 1 0 0 2 (x, y)) = (x, y) := by decide

theorem addA : ∀ x y x' y' : Z3, lin 1 0 0 2 (z3PairAdd (x, y) (x', y')) =
    z3PairAdd (lin 1 0 0 2 (x, y)) (lin 1 0 0 2 (x', y')) := by decide

theorem invC : ∀ x y : Z3, lin 1 0 2 1 (lin 1 0 1 1 (x, y)) = (x, y) := by decide

theorem invC' : ∀ x y : Z3, lin 1 0 1 1 (lin 1 0 2 1 (x, y)) = (x, y) := by decide

theorem addC : ∀ x y x' y' : Z3, lin 1 0 1 1 (z3PairAdd (x, y) (x', y')) =
    z3PairAdd (lin 1 0 1 1 (x, y)) (lin 1 0 1 1 (x', y')) := by decide

theorem invD : ∀ x y : Z3, lin 1 2 0 1 (lin 1 1 0 1 (x, y)) = (x, y) := by decide

theorem invD' : ∀ x y : Z3, lin 1 1 0 1 (lin 1 2 0 1 (x, y)) = (x, y) := by decide

theorem addD : ∀ x y x' y' : Z3, lin 1 1 0 1 (z3PairAdd (x, y) (x', y')) =
    z3PairAdd (lin 1 1 0 1 (x, y)) (lin 1 1 0 1 (x', y')) := by decide

theorem invE : ∀ x y : Z3, lin 0 1 1 0 (lin 0 1 1 0 (x, y)) = (x, y) := by decide

theorem addE : ∀ x y x' y' : Z3, lin 0 1 1 0 (z3PairAdd (x, y) (x', y')) =
    z3PairAdd (lin 0 1 1 0 (x, y)) (lin 0 1 1 0 (x', y')) := by decide

theorem invN : ∀ x y : Z3, lin 2 0 0 2 (lin 2 0 0 2 (x, y)) = (x, y) := by decide

theorem addN : ∀ x y x' y' : Z3, lin 2 0 0 2 (z3PairAdd (x, y) (x', y')) =
    z3PairAdd (lin 2 0 0 2 (x, y)) (lin 2 0 0 2 (x', y')) := by decide

def autA : Z3PairAut :=
  ⟨lin 1 0 0 2, lin 1 0 0 2, fun ⟨x, y⟩ => invA x y, fun ⟨x, y⟩ => invA x y,
    fun ⟨x, y⟩ ⟨x', y'⟩ => addA x y x' y'⟩

def autC : Z3PairAut :=
  ⟨lin 1 0 1 1, lin 1 0 2 1, fun ⟨x, y⟩ => invC x y, fun ⟨x, y⟩ => invC' x y,
    fun ⟨x, y⟩ ⟨x', y'⟩ => addC x y x' y'⟩

def autD : Z3PairAut :=
  ⟨lin 1 1 0 1, lin 1 2 0 1, fun ⟨x, y⟩ => invD x y, fun ⟨x, y⟩ => invD' x y,
    fun ⟨x, y⟩ ⟨x', y'⟩ => addD x y x' y'⟩

def autE : Z3PairAut :=
  ⟨lin 0 1 1 0, lin 0 1 1 0, fun ⟨x, y⟩ => invE x y, fun ⟨x, y⟩ => invE x y,
    fun ⟨x, y⟩ ⟨x', y'⟩ => addE x y x' y'⟩

def autN : Z3PairAut :=
  ⟨lin 2 0 0 2, lin 2 0 0 2, fun ⟨x, y⟩ => invN x y, fun ⟨x, y⟩ => invN x y,
    fun ⟨x, y⟩ ⟨x', y'⟩ => addN x y x' y'⟩

theorem autA_10 : autA.toFun ((1 : Z3), (0 : Z3)) = (1, 0) := by decide

theorem autA_01 : autA.toFun ((0 : Z3), (1 : Z3)) = (0, 2) := by decide

theorem autC_10 : autC.toFun ((1 : Z3), (0 : Z3)) = (1, 0) := by decide

theorem autC_01 : autC.toFun ((0 : Z3), (1 : Z3)) = (1, 1) := by decide

theorem autD_10 : autD.toFun ((1 : Z3), (0 : Z3)) = (1, 1) := by decide

theorem autD_11 : autD.toFun ((1 : Z3), (1 : Z3)) = (1, 2) := by decide

theorem autE_10 : autE.toFun ((1 : Z3), (0 : Z3)) = (0, 1) := by decide

theorem autE_12 : autE.toFun ((1 : Z3), (2 : Z3)) = (2, 1) := by decide

theorem autN_10 : autN.toFun ((1 : Z3), (0 : Z3)) = (2, 0) := by decide

theorem autN_01 : autN.toFun ((0 : Z3), (1 : Z3)) = (0, 2) := by decide

theorem autN_11 : autN.toFun ((1 : Z3), (1 : Z3)) = (2, 2) := by decide

theorem add_self_eq : ∀ x : Z3, x = z3Add x x → x = 0 := by decide

theorem zadd_r : ∀ x : Z3, (0 : Z3) = z3Add x 0 → x = 0 := by decide

theorem zadd0 : z3Add (0 : Z3) 0 = 0 := by decide

theorem three : ∀ k : Z3, k = 0 ∨ k = 1 ∨ k = 2 := by decide

theorem pair00 : z3PairAdd ((0 : Z3), (0 : Z3)) (0, 0) = (0, 0) := by decide

theorem pair10 : z3PairAdd ((1 : Z3), (0 : Z3)) (1, 0) = (2, 0) := by decide

theorem pair01 : z3PairAdd ((0 : Z3), (1 : Z3)) (0, 1) = (0, 2) := by decide

theorem pair_split : ∀ x y : Z3, z3PairAdd (x, 0) (0, y) = (x, y) := by decide

theorem char_zero (χ : Z3 × Z3 → Z3) (h : IsZ3Char χ)
    (h1 : χ (1, 0) = 0) (h2 : χ (0, 1) = 0) : ∀ w : Z3 × Z3, χ w = 0 := by
  intro w
  obtain ⟨x, y⟩ := w
  have e0 : χ (0, 0) = 0 := by
    have t := h (0, 0) (0, 0)
    rw [pair00] at t
    exact add_self_eq _ t
  have e20 : χ (2, 0) = 0 := by
    have t := h (1, 0) (1, 0)
    rw [pair10, h1, zadd0] at t
    exact t
  have e02 : χ (0, 2) = 0 := by
    have t := h (0, 1) (0, 1)
    rw [pair01, h2, zadd0] at t
    exact t
  have hx0 : χ (x, 0) = 0 := by
    rcases three x with hx | hx | hx
    · rw [hx]
      exact e0
    · rw [hx]
      exact h1
    · rw [hx]
      exact e20
  have hy0 : χ (0, y) = 0 := by
    rcases three y with hy | hy | hy
    · rw [hy]
      exact e0
    · rw [hy]
      exact h2
    · rw [hy]
      exact e02
  have t := h (x, 0) (0, y)
  rw [pair_split] at t
  rw [t, hx0, hy0]
  exact zadd0

theorem base (Φ : (Z3 × Z3) → (Z3 × Z3 → Z3)) (hχ : ∀ v, IsZ3Char (Φ v))
    (hinv : ∀ (g : Z3PairAut) (v w : Z3 × Z3), Φ (g.toFun v) (g.toFun w) = Φ v w) :
    ∀ w : Z3 × Z3, Φ (1, 0) w = 0 := by
  have a1 : Φ (1, 0) (0, 1) = 0 := by
    have t := hinv autA (1, 0) (0, 1)
    rw [autA_10, autA_01] at t
    have s := hχ (1, 0) (0, 1) (0, 1)
    rw [pair01, t] at s
    exact add_self_eq _ s
  have a2 : Φ (1, 0) (1, 0) = 0 := by
    have t := hinv autC (1, 0) (0, 1)
    rw [autC_10, autC_01] at t
    have s := hχ (1, 0) (1, 0) (0, 1)
    rw [pair_split, t, a1] at s
    exact zadd_r _ s
  exact char_zero (Φ (1, 0)) (hχ (1, 0)) a2 a1

theorem transport (Φ : (Z3 × Z3) → (Z3 × Z3 → Z3))
    (hinv : ∀ (g : Z3PairAut) (v w : Z3 × Z3), Φ (g.toFun v) (g.toFun w) = Φ v w)
    (g : Z3PairAut) (v v' : Z3 × Z3) (hv : g.toFun v = v') (h : ∀ w, Φ v w = 0) :
    ∀ w, Φ v' w = 0 := by
  intro w
  have t := hinv g v (g.invFun w)
  rw [g.right_inv, hv, h] at t
  exact t

theorem part1 (Φ : (Z3 × Z3) → (Z3 × Z3 → Z3)) (hχ : ∀ v, IsZ3Char (Φ v))
    (hinv : ∀ (g : Z3PairAut) (v w : Z3 × Z3), Φ (g.toFun v) (g.toFun w) = Φ v w)
    (v w : Z3 × Z3) (hv : v ≠ (0, 0)) : Φ v w = 0 := by
  have b10 := base Φ hχ hinv
  have b11 := transport Φ hinv autD (1, 0) (1, 1) autD_10 b10
  have b12 := transport Φ hinv autD (1, 1) (1, 2) autD_11 b11
  have b01 := transport Φ hinv autE (1, 0) (0, 1) autE_10 b10
  have b21 := transport Φ hinv autE (1, 2) (2, 1) autE_12 b12
  have b20 := transport Φ hinv autN (1, 0) (2, 0) autN_10 b10
  have b02 := transport Φ hinv autN (0, 1) (0, 2) autN_01 b01
  have b22 := transport Φ hinv autN (1, 1) (2, 2) autN_11 b11
  obtain ⟨x, y⟩ := v
  rcases three x with hx | hx | hx
  · rcases three y with hy | hy | hy
    · exact absurd (by rw [hx, hy]) hv
    · rw [hx, hy]
      exact b01 w
    · rw [hx, hy]
      exact b02 w
  · rcases three y with hy | hy | hy
    · rw [hx, hy]
      exact b10 w
    · rw [hx, hy]
      exact b11 w
    · rw [hx, hy]
      exact b12 w
  · rcases three y with hy | hy | hy
    · rw [hx, hy]
      exact b20 w
    · rw [hx, hy]
      exact b21 w
    · rw [hx, hy]
      exact b22 w

theorem p2a {R : Type} [CommRing R] (f : BinCubic R) (x y : R) :
    f.actS.eval x y = f.eval (-y) x := by
  simp only [BinCubic.actS, BinCubic.eval]
  ring

theorem p2b {R : Type} [CommRing R] (f : BinCubic R) (x y : R) :
    f.actT.eval x y = f.eval (x + y) y := by
  simp only [BinCubic.actT, BinCubic.eval]
  ring

theorem p2c {R : Type} [CommRing R] (f : BinCubic R) : cubicDisc f.actS = cubicDisc f := by
  simp only [cubicDisc, BinCubic.actS]
  ring

theorem p2d {R : Type} [CommRing R] (f : BinCubic R) : cubicDisc f.actT = cubicDisc f := by
  simp only [cubicDisc, BinCubic.actT]
  ring

theorem p2e {R : Type} [CommRing R] (f g : BinCubic R) :
    sympPairing f.actS g.actS = sympPairing f g := by
  simp only [sympPairing, BinCubic.actS]
  ring

theorem p2f {R : Type} [CommRing R] (f g : BinCubic R) :
    sympPairing f.actT g.actT = sympPairing f g := by
  simp only [sympPairing, BinCubic.actT]
  ring

theorem p3 (g : BinCubic Int) :
    ((∃ b0 : Int, g.b = 3 * b0) ∧ (∃ c0 : Int, g.c = 3 * c0)) ↔
      (∀ f : BinCubic Int, ∃ k : Int, sympPairing f g = 3 * k) := by
  constructor
  · rintro ⟨⟨b0, hb⟩, ⟨c0, hc⟩⟩ f
    refine ⟨f.a * g.d - f.d * g.a - (f.b * c0 - f.c * b0), ?_⟩
    show 3 * (f.a * g.d - f.d * g.a) - (f.b * g.c - f.c * g.b) =
      3 * (f.a * g.d - f.d * g.a - (f.b * c0 - f.c * b0))
    rw [hb, hc]
    ring
  · intro h
    obtain ⟨k1, hk1⟩ := h ⟨0, 0, 1, 0⟩
    obtain ⟨k2, hk2⟩ := h ⟨0, 1, 0, 0⟩
    have e1 : 3 * ((0 : Int) * g.d - 0 * g.a) - (0 * g.c - 1 * g.b) = 3 * k1 := hk1
    have e2 : 3 * ((0 : Int) * g.d - 0 * g.a) - (1 * g.c - 0 * g.b) = 3 * k2 := hk2
    exact ⟨⟨k1, by linarith⟩, ⟨-k2, by linarith⟩⟩

theorem p4 (a b c d : Int) :
    (∃ b1 c1 : Int, (dualForm a b c d).actS.b = 3 * b1 ∧ (dualForm a b c d).actS.c = 3 * c1) ∧
    (∃ b2 c2 : Int, (dualForm a b c d).actT.b = 3 * b2 ∧ (dualForm a b c d).actT.c = 3 * c2) := by
  refine ⟨⟨-c, b, ?_, ?_⟩, ⟨a + b, a + 2 * b + c, ?_, ?_⟩⟩
  · show -(3 * c) = 3 * -c
    ring
  · rfl
  · show 3 * a + 3 * b = 3 * (a + b)
    ring
  · show 3 * a + 2 * (3 * b) + 3 * c = 3 * (a + 2 * b + c)
    ring

theorem p5a {R : Type} [CommRing R] (f : BinCubic R) :
    quadDisc (hessian f) = -3 * cubicDisc f := by
  simp only [quadDisc, hessian, cubicDisc]
  ring

theorem p5b {R : Type} [CommRing R] (f : BinCubic R) (x y : R) :
    (jacobian f).eval x y ^ 2 + 27 * cubicDisc f * f.eval x y ^ 2 =
      4 * (hessian f).eval x y ^ 3 := by
  simp only [jacobian, BinCubic.eval, cubicDisc, hessian, BinQuad.eval]
  ring

theorem p6a {R : Type} [CommRing R] (a b c d : R) :
    cubicDisc (dualForm a b c d) = 27 * dualDisc a b c d := by
  simp only [cubicDisc, dualForm, dualDisc]
  ring

theorem p6b {R : Type} [CommRing R] (a b c d x y : R) :
    (hessian (dualForm a b c d)).eval x y = 9 * (dualHessian a b c d).eval x y := by
  simp only [hessian, dualForm, BinQuad.eval, dualHessian]
  ring

theorem p6c {R : Type} [CommRing R] (a b c d : R) :
    quadDisc (dualHessian a b c d) = -dualDisc a b c d := by
  simp only [quadDisc, dualHessian, dualDisc]
  ring

theorem p6d {R : Type} [CommRing R] (a b c d x y : R) :
    (jacobian (dualForm a b c d)).eval x y = 27 * (dualJacobian a b c d).eval x y := by
  simp only [jacobian, dualForm, BinCubic.eval, dualJacobian]
  ring

theorem p6e {R : Type} [CommRing R] (a b c d x y : R) :
    (dualJacobian a b c d).eval x y ^ 2 +
        dualDisc a b c d * (dualForm a b c d).eval x y ^ 2 =
      4 * (dualHessian a b c d).eval x y ^ 3 := by
  simp only [dualJacobian, BinCubic.eval, dualDisc, dualForm, dualHessian, BinQuad.eval]
  ring

theorem main' : 
    (∀ Φ : (Z3 × Z3) → (Z3 × Z3 → Z3),
      (∀ v, IsZ3Char (Φ v)) →
      (∀ (g : Z3PairAut) (v w : Z3 × Z3), Φ (g.toFun v) (g.toFun w) = Φ v w) →
      ∀ v w : Z3 × Z3, v ≠ (⟨0, by decide⟩, ⟨0, by decide⟩) → Φ v w = ⟨0, by decide⟩) ∧
    (∀ (R : Type) [CommRing R] (f g : BinCubic R) (x y : R),
      f.actS.eval x y = f.eval (-y) x ∧
      f.actT.eval x y = f.eval (x + y) y ∧
      cubicDisc f.actS = cubicDisc f ∧
      cubicDisc f.actT = cubicDisc f ∧
      sympPairing f.actS g.actS = sympPairing f g ∧
      sympPairing f.actT g.actT = sympPairing f g) ∧
    (∀ g : BinCubic Int,
      ((∃ b0 : Int, g.b = 3 * b0) ∧ (∃ c0 : Int, g.c = 3 * c0)) ↔
        (∀ f : BinCubic Int, ∃ k : Int, sympPairing f g = 3 * k)) ∧
    (∀ a b c d : Int,
      (∃ b1 c1 : Int, (dualForm a b c d).actS.b = 3 * b1 ∧ (dualForm a b c d).actS.c = 3 * c1) ∧
      (∃ b2 c2 : Int, (dualForm a b c d).actT.b = 3 * b2 ∧ (dualForm a b c d).actT.c = 3 * c2)) ∧
    (∀ (R : Type) [CommRing R] (f : BinCubic R) (x y : R),
      quadDisc (hessian f) = -3 * cubicDisc f ∧
      (jacobian f).eval x y ^ 2 + 27 * cubicDisc f * f.eval x y ^ 2 =
        4 * (hessian f).eval x y ^ 3) ∧
    (∀ (R : Type) [CommRing R] (a b c d x y : R),
      cubicDisc (dualForm a b c d) = 27 * dualDisc a b c d ∧
      (hessian (dualForm a b c d)).eval x y = 9 * (dualHessian a b c d).eval x y ∧
      quadDisc (dualHessian a b c d) = -dualDisc a b c d ∧
      (jacobian (dualForm a b c d)).eval x y = 27 * (dualJacobian a b c d).eval x y ∧
      (dualJacobian a b c d).eval x y ^ 2 +
          dualDisc a b c d * (dualForm a b c d).eval x y ^ 2 =
        4 * (dualHessian a b c d).eval x y ^ 3)
    := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro Φ hχ hinv v w hv
    exact part1 Φ hχ hinv v w hv
  · intro R _ f g x y
    exact ⟨p2a f x y, p2b f x y, p2c f, p2d f, p2e f g, p2f f g⟩
  · intro g
    exact p3 g
  · intro a b c d
    exact p4 a b c d
  · intro R _ f x y
    exact ⟨p5a f, p5b f x y⟩
  · intro R _ a b c d x y
    exact ⟨p6a a b c d, p6b a b c d x y, p6c a b c d, p6d a b c d x y, p6e a b c d x y⟩

end OMA.MO179626

theorem OMA.solution : type_of% @OMA.S_mo_179626.main := by
  exact OMA.MO179626.main'
