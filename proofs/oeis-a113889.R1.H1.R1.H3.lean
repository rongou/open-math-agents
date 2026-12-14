import OMAReductions.R_oeis_a113889_R1_H1_R1

/-!
Elliptic-curve certificate for A113889 at index 62.

The kernel verifier is adapted from @irreg's A113890 proof (Apache-2.0):
https://github.com/lefttosolve2/open-math-agents/blob/c511a5052153ce46b8291ef9d7a1373eed75e86f/proofs/oeis-a113890.R1.H1.R1.H4.R1.H1.lean
Original contribution: https://lefttosolve.com/r/10886 (commit c511a5052153ce46b8291ef9d7a1373eed75e86f).
Portions adapted upstream from HexECPP and HexECPPTheory:
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0.
Authors of the original proofs: Kim Morrison and contributors.

Certificate data are generated independently by PARI/GP primecert (seed 1)
and replayed by the Lean kernel, not assumed from the external generator.
The generic soundness argument applies to the least prime factor of any
hypothetical composite link, so the finite replay needs only the curve
and scalar data, not a search through the divisors of the candidate.
The index and witness length agree with the reduction by @Interne52105110:
https://github.com/lefttosolve2/open-math-agents/pull/211385
(commit d19802cfc0bb4ff10cf894d84878c4123c8753dd).
-/

namespace A113889Index62
namespace Hex.ECPP
/-- The next binary digit extends the truncated scalar by its positional value. -/
theorem bit_mod_succ (q k : Nat) :
    q % 2 ^ (k + 1) =
      q % 2 ^ k + (q.testBit k).toNat * 2 ^ k := by
  rw [Nat.mod_pow_succ, Nat.toNat_testBit, Nat.mul_comm]




open WeierstrassCurve

/-- The short Weierstrass curve supplied by an ECPP step, reduced modulo `p`. -/
def shortCurve (p a b : ℕ) : WeierstrassCurve (ZMod p) :=
  ⟨0, 0, 0, a, b⟩

/-- The checker's short curve has zero coefficients `a₁`, `a₂` and `a₃`. -/
instance shortCurveIsShortNF (p a b : ℕ) : (shortCurve p a b).IsShortNF :=
  ⟨rfl, rfl, rfl⟩

/-- The checker coprimality guard excludes characteristics two and three. -/
theorem prime_divisor_gt_three {p n : ℕ} (prime : p.Prime) (hp : p ∣ n)
    (hmod : n % 6 = 1 ∨ n % 6 = 5) : 3 < p := by
  have hp2 := prime.two_le
  by_contra h
  have hsmall : p = 2 ∨ p = 3 := by omega
  rcases hsmall with rfl | rfl
  · obtain ⟨k, rfl⟩ := hp
    rcases hmod with hmod | hmod <;> omega
  · obtain ⟨k, rfl⟩ := hp
    rcases hmod with hmod | hmod <;> omega

/-- Reduction modulo a multiple of `p` preserves the residue in `ZMod p`. -/
theorem cast_mod {p n : ℕ} (hp : p ∣ n) (t : ℕ) :
    ((t % n : ℕ) : ZMod p) = t := by
  exact (ZMod.natCast_eq_natCast_iff _ _ p).mpr
    ((Nat.mod_modEq t n).of_dvd hp)

open WeierstrassCurve

/-- Over a finite ring, the nonsingular affine points and infinity form a
finite type, via Mathlib's nonsingular-point equivalence. -/
noncomputable instance pointFintype {F : Type*} [CommRing F] [Fintype F]
    (W : WeierstrassCurve.Affine F) : Fintype W.Point := by
  classical
  letI : Fintype (WithZero {xy : F × F // W.Nonsingular xy.fst xy.snd}) :=
    Fintype.ofEquiv
      (Option {xy : F × F // W.Nonsingular xy.fst xy.snd}) (Equiv.refl _)
  exact Fintype.ofEquiv
    (WithZero {xy : F × F // W.Nonsingular xy.fst xy.snd})
    (W.nonsingularPointEquiv).symm

/-- A nonzero point annihilated by a prime has that order, which divides the
cardinality of its finite group. -/
theorem prime_order_dvd_card {G : Type*} [AddGroup G] [Fintype G]
    {q : ℕ} (hq : q.Prime) {Q : G} (hne : Q ≠ 0) (hzero : q • Q = 0) :
    q ∣ Fintype.card G := by
  letI : Fact q.Prime := ⟨hq⟩
  have hord : addOrderOf Q = q := addOrderOf_eq_prime hzero hne
  rw [← hord]
  exact addOrderOf_dvd_card

/-- A prime annihilating a nonzero point is at most the finite group order. -/
theorem prime_order_le_card {G : Type*} [AddGroup G] [Fintype G]
    {q : ℕ} (hq : q.Prime) {Q : G} (hne : Q ≠ 0) (hzero : q • Q = 0) :
    q ≤ Fintype.card G := by
  exact Nat.le_of_dvd Fintype.card_pos (prime_order_dvd_card hq hne hzero)

theorem card_short_le (p a b : ℕ) [Fact p.Prime] :
    Fintype.card (shortCurve p a b).toAffine.Point ≤ 2 * p + 1 := by
  classical
  let f : (shortCurve p a b).toAffine.Point → Option (ZMod p × Bool)
    | .zero => none
    | .some x y _ => some (x, decide (y.val ≤ (-y).val))
  have fi : Function.Injective f := by
    intro P Q h
    cases P with
    | zero => cases Q <;> simp_all [f]
    | some x y hy =>
      cases Q with
      | zero => simp [f] at h
      | some z w hw =>
        have hp := Option.some.inj h
        have hx : x = z := congrArg Prod.fst hp
        subst z
        have hsign : (y.val ≤ (-y).val) ↔ (w.val ≤ (-w).val) := by
          exact decide_eq_decide.mp (congrArg Prod.snd hp)
        have e1 := (WeierstrassCurve.Affine.equation_iff ..).mp hy.1
        have e2 := (WeierstrassCurve.Affine.equation_iff ..).mp hw.1
        simp [shortCurve] at e1 e2
        have hysq : y ^ 2 = w ^ 2 := e1.trans e2.symm
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hysq with hsame | hneg
        · subst w; rfl
        · subst y
          simp only [neg_neg] at hsign
          have hwv : (-w).val = w.val := by omega
          have hw' := ZMod.val_injective p hwv
          simp only [hw']
  have bound := Fintype.card_le_of_injective f fi
  simpa [Fintype.card_option, Fintype.card_prod, ZMod.card, Nat.mul_comm] using bound

end Hex.ECPP

namespace JacECPP

open WeierstrassCurve Hex.ECPP

/-- Jacobian doubling on `y^2 = x^3 + a x + b` modulo `n`; no division. -/
def jdbl (n a X Y Z : ℕ) : ℕ × ℕ × ℕ :=
  let YY := Y*Y % n
  let S := X*(4*YY) % n
  let ZZ := Z*Z % n
  let M := (3*(X*X % n) + a*(ZZ*ZZ % n)) % n
  let X3 := (M*M + 2*(n - S)) % n
  (X3, (M*(S + n - X3) + 8*(n - YY*YY % n)) % n, Y*(2*Z) % n)

/-- Mixed addition of the Jacobian point `(X, Y, Z)` and the affine point `(x, y)`. -/
def jadd (n x y X Y Z : ℕ) : ℕ × ℕ × ℕ :=
  let ZZ := Z*Z % n
  let H := x*ZZ % n + (n - X)
  let r := (y*Z % n)*ZZ % n + (n - Y)
  let HH := H*H % n
  let HHH := H*HH % n
  let V := X*HH % n
  let X3 := (r*r + (n - HHH) + 2*(n - V)) % n
  (X3, (r*(V + n - X3) + (n - Y*HHH % n)) % n, Z*H % n)

/-- One binary digit of the scalar: double, then add the base point if the digit is set. -/
def jstep (n a x y q k : ℕ) (s : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  let d := jdbl n a s.1 s.2.1 s.2.2
  cond (q.testBit k) (jadd n x y d.1 d.2.1 d.2.2) d

/-- Process the digits `k-1, ..., 0` of `q`. Stops early when the third coordinate vanishes. -/
def lad (n a x y q : ℕ) : ℕ → ℕ × ℕ × ℕ → ℕ × ℕ × ℕ
  | 0, s => s
  | k+1, s =>
    let t := jstep n a x y q k s
    cond (Nat.beq t.2.2 0) t (lad n a x y q k t)

section field

variable {p n a b : ℕ} [Fact p.Prime]

theorem cast_n (hp : p ∣ n) : ((n : ℕ) : ZMod p) = 0 :=
  (ZMod.natCast_eq_zero_iff n p).mpr hp

theorem cast_nsub (hp : p ∣ n) {t : ℕ} (h : t ≤ n) : (((n - t : ℕ)) : ZMod p) = -(t : ZMod p) := by
  rw [Nat.cast_sub h, cast_n hp, zero_sub]

theorem cast_addnsub (hp : p ∣ n) {t : ℕ} (u : ℕ) (h : t ≤ n) :
    (((u + n - t : ℕ)) : ZMod p) = (u : ZMod p) - t := by
  rw [Nat.cast_sub (by omega), Nat.cast_add, cast_n hp, add_zero]

/-- The Jacobian triple `s` represents the affine point `V` over `ZMod p`; coordinates are reduced. -/
def Inv (p n a b : ℕ) (s : ℕ × ℕ × ℕ) (V : (shortCurve p a b).toAffine.Point) : Prop :=
  s.1 < n ∧ s.2.1 < n ∧
  ∃ (x y : ZMod p) (h : (shortCurve p a b).toAffine.Nonsingular x y),
    V = .some _ _ h ∧ (s.2.2 : ZMod p) ≠ 0 ∧
      (s.1 : ZMod p) = x * (s.2.2 : ZMod p)^2 ∧ (s.2.1 : ZMod p) = y * (s.2.2 : ZMod p)^3

theorem jdbl_Z (hp : p ∣ n) (X Y Z : ℕ) :
    ((jdbl n a X Y Z).2.2 : ZMod p) = 2 * (Y : ZMod p) * Z := by
  simp only [jdbl, cast_mod hp, Nat.cast_mul, Nat.cast_ofNat]
  ring

theorem jdbl_X (hp : p ∣ n) (hn : 0 < n) (X Y Z : ℕ) :
    ((jdbl n a X Y Z).1 : ZMod p) =
      (3 * (X : ZMod p)^2 + a * (Z : ZMod p)^4)^2 - 8 * X * (Y : ZMod p)^2 := by
  have h1 : X * (4 * (Y * Y % n)) % n ≤ n := (Nat.mod_lt _ hn).le
  simp only [jdbl, cast_mod hp, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, cast_nsub hp h1]
  ring

theorem jdbl_Y (hp : p ∣ n) (hn : 0 < n) (X Y Z : ℕ) :
    ((jdbl n a X Y Z).2.1 : ZMod p) =
      (3 * (X : ZMod p)^2 + a * (Z : ZMod p)^4) *
        (4 * X * (Y : ZMod p)^2 - ((3 * (X : ZMod p)^2 + a * (Z : ZMod p)^4)^2 - 8 * X * (Y : ZMod p)^2))
        - 8 * (Y : ZMod p)^4 := by
  have h1 : X * (4 * (Y * Y % n)) % n ≤ n := (Nat.mod_lt _ hn).le
  have h2 : ∀ t : ℕ, t % n ≤ n := fun t => (Nat.mod_lt _ hn).le
  simp only [jdbl, cast_mod hp, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, cast_nsub hp h1,
    cast_nsub hp (h2 _), cast_addnsub hp _ (h2 _)]
  ring

theorem two_ne (hp3 : 3 < p) : (2 : ZMod p) ≠ 0 := by
  intro h
  have h2 : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
  have := Nat.le_of_dvd (by norm_num) ((ZMod.natCast_eq_zero_iff 2 p).mp h2)
  omega

theorem jdbl_inv (hp : p ∣ n) (hn : 0 < n) (hp3 : 3 < p) {X Y Z : ℕ}
    {V : (shortCurve p a b).toAffine.Point} (h : Inv p n a b (X, Y, Z) V)
    (hz : ((jdbl n a X Y Z).2.2 : ZMod p) ≠ 0) :
    Inv p n a b (jdbl n a X Y Z) (V + V) := by
  obtain ⟨-, -, x, y, hxy, rfl, hZ, hX, hY⟩ := h
  simp only at hZ hX hY
  have h2 := two_ne (p := p) hp3
  rw [jdbl_Z hp] at hz
  have hYne : (Y : ZMod p) ≠ 0 := by
    intro h0; apply hz; rw [h0]; ring
  have hy : y ≠ 0 := by
    intro h0; apply hYne; rw [hY, h0]; ring
  have hneg : y ≠ (shortCurve p a b).toAffine.negY x y := by
    intro e
    simp only [WeierstrassCurve.Affine.negY, shortCurve, zero_mul, sub_zero] at e
    have : (2 : ZMod p) * y = 0 := by linear_combination e
    rcases mul_eq_zero.mp this with h | h
    · exact h2 h
    · exact hy h
  have hxy' : ¬(x = x ∧ y = (shortCurve p a b).toAffine.negY x y) := fun e => hneg e.2
  obtain ⟨ℓ, hdef⟩ : ∃ ℓ, ℓ = (shortCurve p a b).toAffine.slope x x y y := ⟨_, rfl⟩
  have hℓ : ℓ * (2 * y) = 3 * x^2 + a := by
    rw [hdef, WeierstrassCurve.Affine.slope, if_pos rfl, if_neg hneg]
    simp only [WeierstrassCurve.Affine.negY, shortCurve, zero_mul, sub_zero, mul_zero, add_zero]
    have hd : y - -y = 2 * y := by ring
    rw [hd, div_mul_cancel₀ _ (mul_ne_zero h2 hy)]
  refine ⟨Nat.mod_lt _ hn, Nat.mod_lt _ hn, _, _,
    (shortCurve p a b).toAffine.nonsingular_add hxy hxy hxy',
    WeierstrassCurve.Affine.Point.add_some hxy', ?_, ?_, ?_⟩
  · rw [jdbl_Z hp]; exact hz
  · rw [jdbl_X hp hn, jdbl_Z hp, ← hdef]
    simp only [WeierstrassCurve.Affine.addX, shortCurve, zero_mul, sub_zero, add_zero]
    rw [hX, hY]
    linear_combination (-((Z : ZMod p)^8) * (3 * x^2 + a + 2 * y * ℓ)) * hℓ
  · rw [jdbl_Y hp hn, jdbl_Z hp, ← hdef]
    simp only [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY,
      WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.negY, shortCurve,
      zero_mul, sub_zero, add_zero]
    rw [hX, hY]
    linear_combination (-((Z : ZMod p)^12) *
      (12 * x * y^2 - (3 * x^2 + a)^2 - (3 * x^2 + a) * (2 * y * ℓ) - (2 * y * ℓ)^2)) * hℓ

theorem jdbl_X_lt (hn : 0 < n) (X Y Z : ℕ) : (jdbl n a X Y Z).1 < n := Nat.mod_lt _ hn

theorem jadd_Z (hp : p ∣ n) (x y : ℕ) {X : ℕ} (Y Z : ℕ) (hX : X ≤ n) :
    ((jadd n x y X Y Z).2.2 : ZMod p) = (Z : ZMod p) * ((x : ZMod p) * (Z : ZMod p)^2 - X) := by
  simp only [jadd, cast_mod hp, Nat.cast_add, Nat.cast_mul, cast_nsub hp hX]
  ring

theorem jadd_X (hp : p ∣ n) (hn : 0 < n) (x y : ℕ) {X Y : ℕ} (Z : ℕ) (hX : X ≤ n) (hY : Y ≤ n) :
    ((jadd n x y X Y Z).1 : ZMod p) =
      ((y : ZMod p) * (Z : ZMod p)^3 - Y)^2 - ((x : ZMod p) * (Z : ZMod p)^2 - X)^3
        - 2 * X * ((x : ZMod p) * (Z : ZMod p)^2 - X)^2 := by
  have h2 : ∀ t : ℕ, t % n ≤ n := fun t => (Nat.mod_lt _ hn).le
  simp only [jadd, cast_mod hp, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, cast_nsub hp hX,
    cast_nsub hp hY, cast_nsub hp (h2 _)]
  ring

theorem jadd_Y (hp : p ∣ n) (hn : 0 < n) (x y : ℕ) {X Y : ℕ} (Z : ℕ) (hX : X ≤ n) (hY : Y ≤ n) :
    ((jadd n x y X Y Z).2.1 : ZMod p) =
      ((y : ZMod p) * (Z : ZMod p)^3 - Y) *
        (X * ((x : ZMod p) * (Z : ZMod p)^2 - X)^2 -
          (((y : ZMod p) * (Z : ZMod p)^3 - Y)^2 - ((x : ZMod p) * (Z : ZMod p)^2 - X)^3
            - 2 * X * ((x : ZMod p) * (Z : ZMod p)^2 - X)^2))
        - Y * ((x : ZMod p) * (Z : ZMod p)^2 - X)^3 := by
  have h2 : ∀ t : ℕ, t % n ≤ n := fun t => (Nat.mod_lt _ hn).le
  simp only [jadd, cast_mod hp, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, cast_nsub hp hX,
    cast_nsub hp hY, cast_nsub hp (h2 _), cast_addnsub hp _ (h2 _)]
  ring

theorem jadd_inv (hp : p ∣ n) (hn : 0 < n) {x y X Y Z : ℕ}
    {V : (shortCurve p a b).toAffine.Point} (h : Inv p n a b (X, Y, Z) V)
    (hW : (shortCurve p a b).toAffine.Nonsingular (x : ZMod p) (y : ZMod p))
    (hz : ((jadd n x y X Y Z).2.2 : ZMod p) ≠ 0) :
    Inv p n a b (jadd n x y X Y Z) (V + .some _ _ hW) := by
  obtain ⟨hXn, hYn, x₁, y₁, hxy, rfl, hZ, hX, hY⟩ := h
  simp only at hZ hX hY hXn hYn
  rw [jadd_Z hp x y Y Z hXn.le] at hz
  have hne : x₁ ≠ (x : ZMod p) := by
    intro e
    apply hz
    rw [hX, e]; ring
  have hxy' : ¬(x₁ = (x : ZMod p) ∧ y₁ = (shortCurve p a b).toAffine.negY x y) := fun e => hne e.1
  obtain ⟨ℓ, hdef⟩ : ∃ ℓ, ℓ = (shortCurve p a b).toAffine.slope x₁ x y₁ y := ⟨_, rfl⟩
  have hℓ : ℓ * (x₁ - x) = y₁ - y := by
    rw [hdef, WeierstrassCurve.Affine.slope, if_neg hne, div_mul_cancel₀ _ (sub_ne_zero.mpr hne)]
  refine ⟨Nat.mod_lt _ hn, Nat.mod_lt _ hn, _, _,
    (shortCurve p a b).toAffine.nonsingular_add hxy hW hxy',
    WeierstrassCurve.Affine.Point.add_some hxy', ?_, ?_, ?_⟩
  · rw [jadd_Z hp x y Y Z hXn.le]; exact hz
  · rw [jadd_X hp hn x y Z hXn.le hYn.le, jadd_Z hp x y Y Z hXn.le, ← hdef]
    simp only [WeierstrassCurve.Affine.addX, shortCurve, zero_mul, sub_zero, add_zero]
    rw [hX, hY]
    linear_combination (-((Z : ZMod p)^6) * ((y₁ - y) + ℓ * (x₁ - x))) * hℓ
  · rw [jadd_Y hp hn x y Z hXn.le hYn.le, jadd_Z hp x y Y Z hXn.le, ← hdef]
    simp only [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY,
      WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.negY, shortCurve,
      zero_mul, sub_zero, add_zero]
    rw [hX, hY]
    linear_combination (-((Z : ZMod p)^9) *
      ((y₁ - y)^2 + (y₁ - y) * (ℓ * (x₁ - x)) + (ℓ * (x₁ - x))^2 - 3 * x₁ * (x₁ - x)^2
        + (x₁ - x)^3)) * hℓ

theorem jstep_inv (hp : p ∣ n) (hn : 0 < n) (hp3 : 3 < p) {x y q k : ℕ} {s : ℕ × ℕ × ℕ}
    {V : (shortCurve p a b).toAffine.Point} (h : Inv p n a b s V)
    (hW : (shortCurve p a b).toAffine.Nonsingular (x : ZMod p) (y : ZMod p))
    (hz : ((jstep n a x y q k s).2.2 : ZMod p) ≠ 0) :
    Inv p n a b (jstep n a x y q k s)
      (V + V + (if q.testBit k then .some _ _ hW else 0)) := by
  obtain ⟨X, Y, Z⟩ := s
  unfold jstep at hz ⊢
  cases hb : q.testBit k
  · simp only [hb, cond_false, Bool.false_eq_true, if_false, add_zero] at hz ⊢
    exact jdbl_inv hp hn hp3 h hz
  · simp only [hb, cond_true, if_true] at hz ⊢
    have hd : ((jdbl n a X Y Z).2.2 : ZMod p) ≠ 0 := by
      intro h0
      apply hz
      rw [jadd_Z hp x y _ _ (jdbl_X_lt hn X Y Z).le, h0, zero_mul]
    exact jadd_inv hp hn (jdbl_inv hp hn hp3 h hd) hW hz

theorem jstep_Z0 (hp : p ∣ n) (hn : 0 < n) {x y q k : ℕ} {s : ℕ × ℕ × ℕ}
    (h0 : (s.2.2 : ZMod p) = 0) : ((jstep n a x y q k s).2.2 : ZMod p) = 0 := by
  have hd : ((jdbl n a s.1 s.2.1 s.2.2).2.2 : ZMod p) = 0 := by
    rw [jdbl_Z hp, h0, mul_zero]
  unfold jstep
  cases hb : q.testBit k
  · simpa only [hb, cond_false] using hd
  · simp only [hb, cond_true]
    rw [jadd_Z hp x y _ _ (jdbl_X_lt hn _ _ _).le, hd, zero_mul]

theorem lad_Z0 (hp : p ∣ n) (hn : 0 < n) {x y q : ℕ} :
    ∀ (k : ℕ) (s : ℕ × ℕ × ℕ), (s.2.2 : ZMod p) = 0 →
      ((lad n a x y q k s).2.2 : ZMod p) = 0
  | 0, s, h0 => by simpa only [lad] using h0
  | k+1, s, h0 => by
    have ht := jstep_Z0 (a := a) (x := x) (y := y) (q := q) (k := k) hp hn h0
    unfold lad
    cases hb : Nat.beq (jstep n a x y q k s).2.2 0
    · simp only [hb, cond_false]
      exact lad_Z0 hp hn k _ ht
    · simpa only [hb, cond_true] using ht

theorem lad_rep (hp : p ∣ n) (hn : 0 < n) (hp3 : 3 < p) {x y q : ℕ}
    (hW : (shortCurve p a b).toAffine.Nonsingular (x : ZMod p) (y : ZMod p)) :
    ∀ (k : ℕ) (s : ℕ × ℕ × ℕ) (V : (shortCurve p a b).toAffine.Point),
      Inv p n a b s V → ((lad n a x y q k s).2.2 : ZMod p) ≠ 0 →
      Inv p n a b (lad n a x y q k s)
        ((2^k) • V + (q % 2^k) • (.some _ _ hW : (shortCurve p a b).toAffine.Point))
  | 0, s, V, h, _ => by
    simpa only [lad, pow_zero, one_nsmul, Nat.mod_one, zero_nsmul, add_zero] using h
  | k+1, s, V, h, hz => by
    unfold lad at hz ⊢
    cases hb : Nat.beq (jstep n a x y q k s).2.2 0
    · simp only [hb, cond_false] at hz ⊢
      have ht : ((jstep n a x y q k s).2.2 : ZMod p) ≠ 0 := fun h0 => hz (lad_Z0 hp hn k _ h0)
      have hstep := jstep_inv hp hn hp3 h hW ht
      have hrec := lad_rep hp hn hp3 hW k _ _ hstep hz
      have hscalar : (2^k) • (V + V + (if q.testBit k then
            (.some _ _ hW : (shortCurve p a b).toAffine.Point) else 0)) +
          (q % 2^k) • (.some _ _ hW : (shortCurve p a b).toAffine.Point) =
          (2^(k+1)) • V + (q % 2^(k+1)) • (.some _ _ hW : (shortCurve p a b).toAffine.Point) := by
        rw [bit_mod_succ]
        cases hbit : q.testBit k
        · simp [pow_succ, mul_nsmul, nsmul_add, two_nsmul]
        · simp [pow_succ, mul_nsmul, nsmul_add, add_nsmul, two_nsmul]
          abel
      rw [← hscalar]
      exact hrec
    · simp only [hb, cond_true] at hz
      exact absurd (by rw [Nat.eq_of_beq_eq_true hb, Nat.cast_zero]) hz

end field

/-- One ECPP link: `(x, y)` lies on `y^2 = x^3 + a x + b` modulo `n` (with `b` recovered from the
point), the curve is nonsingular, and `(q - 1) • (x, y) = -(x, y)` modulo every prime factor of `n`. -/
def jcheck (n a x y q : ℕ) : Bool :=
  let b := (y*y + (n - (x*x*x + a*x) % n)) % n
  let s := lad n a x y (q-1) (Nat.log2 (q-1)) (x, y, 1)
  let ZZ := s.2.2*s.2.2 % n
  decide (3 < n) && (n % 6 == 1 || n % 6 == 5) && decide (x < n) && decide (y < n) &&
  decide (2 < q) &&
  (Nat.gcd ((4*a*a*a + 27*b*b) % n) n == 1) && decide (4*n < (q-1)*(q-1)) &&
  (Nat.gcd s.2.2 n == 1) && ((x*ZZ + (n - s.1)) % n == 0) &&
  (Nat.gcd ((y*s.2.2 % n)*ZZ + (n - s.2.1)) n == 1)

theorem cast_ne_zero_of_gcd {p n t : ℕ} (hpp : p.Prime) (hp : p ∣ n) (h : Nat.gcd t n = 1) :
    (t : ZMod p) ≠ 0 := by
  intro h0
  have hd : p ∣ t := (ZMod.natCast_eq_zero_iff t p).mp h0
  have := Nat.dvd_gcd hd hp
  rw [h] at this
  exact hpp.one_lt.ne' (Nat.dvd_one.mp this)

theorem log2_split {e : ℕ} (he : e ≠ 0) : 2 ^ Nat.log2 e + e % 2 ^ Nat.log2 e = e := by
  have h1 := Nat.log2_self_le he
  have h2 := Nat.lt_log2_self (n := e)
  have h3 : e - 2 ^ Nat.log2 e < 2 ^ Nat.log2 e := by
    rw [pow_succ] at h2; omega
  rw [Nat.mod_eq_sub_mod h1, Nat.mod_eq_of_lt h3]
  omega

theorem jsound (n a x y q : ℕ) (hq : q.Prime) (h : jcheck n a x y q = true) : n.Prime := by
  simp only [jcheck, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_iff, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hn3, hm⟩, hxn⟩, hyn⟩, hq2⟩, hdisc⟩, hsize⟩, hgZ⟩, hH⟩, hgr⟩ := h
  by_contra hnp
  let p := Nat.minFac n
  have hpp : p.Prime := Nat.minFac_prime (by omega)
  have hp : p ∣ n := Nat.minFac_dvd n
  haveI : Fact p.Prime := ⟨hpp⟩
  have hn : 0 < n := by omega
  have hp3 := prime_divisor_gt_three hpp hp hm
  set b := (y*y + (n - (x*x*x + a*x) % n)) % n with hb
  set s := lad n a x y (q-1) (Nat.log2 (q-1)) (x, y, 1) with hs
  have hbcast : (b : ZMod p) = (y : ZMod p)^2 - ((x : ZMod p)^3 + a * x) := by
    rw [hb, cast_mod hp, Nat.cast_add, cast_nsub hp (Nat.mod_lt _ hn).le, cast_mod hp]
    push_cast
    ring
  -- the curve is elliptic modulo p
  have hD : (4 * (a : ZMod p) ^ 3 + 27 * (b : ZMod p) ^ 2) ≠ 0 := by
    have := cast_ne_zero_of_gcd hpp hp hdisc
    rw [cast_mod hp] at this
    intro h0
    apply this
    push_cast
    linear_combination h0
  have h16 : (16 : ZMod p) ≠ 0 := by
    intro hz
    have hz' : ((16 : ℕ) : ZMod p) = 0 := by exact_mod_cast hz
    have hdiv : p ∣ 16 := (ZMod.natCast_eq_zero_iff 16 p).mp hz'
    have hpow : p ∣ 2 ^ 4 := by simpa using hdiv
    have h2 : p ∣ 2 := hpp.dvd_of_dvd_pow hpow
    have : p ≤ 2 := Nat.le_of_dvd (by omega) h2
    omega
  haveI : (shortCurve p a b).toAffine.IsElliptic := by
    apply (WeierstrassCurve.isElliptic_iff (shortCurve p a b)).2
    rw [WeierstrassCurve.Δ_of_isShortNF]
    dsimp [shortCurve]
    exact isUnit_iff_ne_zero.mpr (mul_ne_zero (neg_ne_zero.mpr h16) hD)
  -- the base point
  have heq : (shortCurve p a b).toAffine.Equation (x : ZMod p) (y : ZMod p) := by
    rw [WeierstrassCurve.Affine.equation_iff]
    dsimp [shortCurve]
    simp only [zero_mul, add_zero]
    rw [hbcast]
    ring
  have hW : (shortCurve p a b).toAffine.Nonsingular (x : ZMod p) (y : ZMod p) :=
    (WeierstrassCurve.Affine.equation_iff_nonsingular).mp heq
  let W : (shortCurve p a b).toAffine.Point := .some _ _ hW
  have hW0 : W ≠ 0 := WeierstrassCurve.Affine.Point.some_ne_zero hW
  have hinit : Inv p n a b (x, y, 1) W :=
    ⟨hxn, hyn, _, _, hW, rfl, by simp, by simp, by simp⟩
  have hZ : (s.2.2 : ZMod p) ≠ 0 := cast_ne_zero_of_gcd hpp hp hgZ
  have hrep := lad_rep hp hn hp3 hW (Nat.log2 (q-1)) _ _ hinit hZ
  have he : q - 1 ≠ 0 := by omega
  have hscal : (2 ^ Nat.log2 (q-1)) • W + ((q-1) % 2 ^ Nat.log2 (q-1)) • W = (q-1) • W := by
    rw [← add_nsmul, log2_split he]
  rw [hscal] at hrep
  obtain ⟨hXn, hYn, x₁, y₁, h₁, hV, -, hX, hY⟩ := hrep
  -- the final point has the abscissa of the base point and a different ordinate
  have hHc := congrArg (fun t : ℕ => (t : ZMod p)) hH
  simp only [cast_mod hp, Nat.cast_add, Nat.cast_mul, Nat.cast_zero] at hHc
  rw [cast_nsub hp hXn.le, hX] at hHc
  have hx : x₁ = (x : ZMod p) := by
    have h0 : ((x : ZMod p) - x₁) * (s.2.2 : ZMod p)^2 = 0 := by linear_combination hHc
    rcases mul_eq_zero.mp h0 with h | h
    · exact (sub_eq_zero.mp h).symm
    · exact absurd (pow_eq_zero_iff two_ne_zero |>.mp h) hZ
  have hrc := cast_ne_zero_of_gcd hpp hp hgr
  simp only [cast_mod hp, Nat.cast_add, Nat.cast_mul] at hrc
  rw [cast_nsub hp hYn.le, hY] at hrc
  have hy : y₁ ≠ (y : ZMod p) := by
    intro e
    apply hrc
    rw [e]; ring
  have hneg : y₁ = (shortCurve p a b).toAffine.negY x y :=
    (WeierstrassCurve.Affine.Y_eq_of_X_eq h₁.left hW.left hx).resolve_left hy
  have hsum : (q - 1) • W + W = 0 := by
    rw [hV]
    exact WeierstrassCurve.Affine.Point.add_of_Y_eq hx hneg
  have hzero : q • W = 0 := by
    have e : q = (q - 1) + 1 := by omega
    rw [e, succ_nsmul]
    exact hsum
  have hl := prime_order_le_card hq hW0 hzero
  have hu := card_short_le p a b
  have hpn : p * p ≤ n := by
    have := Nat.minFac_sq_le_self (by omega : 0 < n) hnp
    simpa [pow_two] using this
  have hq1 : q - 1 ≤ 2 * p := by omega
  have : (q - 1) * (q - 1) ≤ 4 * n := by
    calc (q - 1) * (q - 1) ≤ (2 * p) * (2 * p) := Nat.mul_le_mul hq1 hq1
      _ = 4 * (p * p) := by ring
      _ ≤ 4 * n := by omega
  omega

end JacECPP


/- Lucas checker adapted from @ehsanmok via @manolosake (Apache-2.0):
https://github.com/lefttosolve2/open-math-agents/blob/97cb9ebc2a9af8effe42ba7042baccbeff7e8b78/proofs/oeis-a113889.R1.H1.R1.H1.lean#L602-L647
-/
/-- Modular exponentiation by repeated squaring, with fuel; the fuel-free fallback is exact. -/
def pmf : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, a, e, m => a ^ e % m
  | f + 1, a, e, m =>
    if e = 0 then 1 % m
    else if e % 2 = 0 then pmf f (a * a % m) (e / 2) m
    else a * pmf f (a * a % m) (e / 2) m % m

theorem pmf_eq (f a e m : ℕ) : pmf f a e m = a ^ e % m := by
  induction f generalizing a e with
  | zero => rfl
  | succ f ih =>
    simp only [pmf]
    split_ifs with h0 h2
    · subst h0; simp
    · rw [ih, ← Nat.pow_mod, ← pow_two, ← pow_mul]
      congr 2; omega
    · rw [ih, Nat.mul_mod, Nat.mod_mod, ← Nat.pow_mod, ← Nat.mul_mod, ← pow_two, ← pow_mul,
        ← pow_succ']
      congr 2; omega

/-- The computable part of a Lucas (Pratt) certificate. -/
def chk (p a : ℕ) (L : List (ℕ × ℕ)) : Bool :=
  (L.map (fun qk => qk.1 ^ qk.2)).prod == p - 1 && pmf (p.log2 + 1) a (p - 1) p == 1 &&
    L.all (fun qk => pmf (p.log2 + 1) a ((p - 1) / qk.1) p != 1)

theorem pratt (p a : ℕ) (L : List (ℕ × ℕ)) (hc : chk p a L = true) (hp : 1 < p)
    (hL : ∀ qk ∈ L, qk.1.Prime) : p.Prime := by
  simp only [chk, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, bne_iff_ne, ne_eq,
    pmf_eq] at hc
  obtain ⟨⟨hprod, hpow⟩, hall⟩ := hc
  have h1 : (1 : ℕ) % p = 1 := Nat.mod_eq_of_lt hp
  apply lucas_primality p (a : ZMod p)
  · rw [← Nat.cast_pow, ← ZMod.natCast_mod, hpow, Nat.cast_one]
  · intro q hq hdvd heq
    rw [← hprod] at hdvd
    obtain ⟨r, hr, hqr⟩ := (Prime.dvd_prod_iff hq.prime).mp hdvd
    obtain ⟨qk, hqk, rfl⟩ := List.mem_map.mp hr
    have hq' : q = qk.1 := (Nat.prime_dvd_prime_iff_eq hq (hL qk hqk)).mp (hq.dvd_of_dvd_pow hqr)
    subst hq'
    apply hall qk hqk
    have h2 := (ZMod.natCast_eq_natCast_iff' (a ^ ((p - 1) / qk.1)) 1 p).mp
      (by rw [Nat.cast_pow, Nat.cast_one]; exact heq)
    rw [h1] at h2
    exact h2

-- Each finite check below is a Lean kernel reduction.
/- The compression routines compute candidate coordinates only. Their output must still satisfy the
   same elliptic-curve checker; no primality assumption about the input is used in Lean. -/
def forceNumeral (n : Nat) (k : Nat → α) : α :=
  match n with
  | 0 => k 0
  | j + 1 => k (j + 1)

theorem forceNumeral_eq (n : Nat) (k : Nat → α) : forceNumeral n k = k n := by
  cases n <;> rfl

def packedCheck (n a x y q : Nat) : Bool :=
  forceNumeral n fun n' => forceNumeral a fun a' => forceNumeral y fun y' =>
    forceNumeral q fun q' => JacECPP.jcheck n' a' x y' q'

theorem packedSound (n a x y q : Nat) (hq : q.Prime)
    (h : packedCheck n a x y q = true) : n.Prime := by
  apply JacECPP.jsound n a x y q hq
  simpa only [packedCheck, forceNumeral_eq] using h

/-- Modular exponentiation used to generate a candidate square root. -/
def powCandidate (n : Nat) : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, v => v
  | k+1, a, e, v =>
    if e == 0 then v else
      forceNumeral (a*a%n) fun a' =>
        forceNumeral (e/2) fun e' =>
          forceNumeral (if e%2 == 0 then v else v*a%n) fun v' =>
            powCandidate n k a' e' v'

/-- Try a small initial abscissa, then multiply by the cofactor and go affine. -/
def seedPoint (n a b x s : Nat) : Nat × Nat :=
  let e := if n % 4 == 3 then (n + 1) / 4 else (n + 3) / 8
  let y := powCandidate n (n.log2 + 1) ((x*x*x + a*x + b) % n) e 1
  forceNumeral y fun y' =>
    let (X,Y,Z) := JacECPP.lad n a x y' s s.log2 (x,y',1)
    forceNumeral Z fun z =>
      let u := ((Nat.gcdA z n % (n : Int)).toNat)
      forceNumeral u fun u' =>
        let u2 := u' * u' % n
        (X*u2 % n, Y*u2*u' % n)

def smallBaseCheck (n a b x s q : Nat) : Bool :=
  forceNumeral n fun n' =>
    forceNumeral b fun b' =>
      forceNumeral s fun s' =>
        let (X,Y) := seedPoint n' a b' x s'
        forceNumeral X fun X' => packedCheck n' a X' Y q

theorem smallBaseSound (n a b x s q : Nat) (hq : q.Prime)
    (h : smallBaseCheck n a b x s q = true) : n.Prime := by
  simp only [smallBaseCheck, forceNumeral_eq] at h
  cases hP : seedPoint n a b x s with
  | mk X Y =>
    rw [hP] at h
    exact packedSound n a X Y q hq h

-- Candidates are reconstructed backwards from their cofactors and signed traces.
def N246 : Nat := 0x37964b635c87d
def N245 : Nat := N246 * 0x5d37782d99 - 0x1cfec24aad18
def Y245 : Nat := 0x1125dd8a6bafabbbb4028b5
def N244 : Nat := N245 * 0x9d753 + 0x4b0b9e64a98b1a
def Y244 : Nat := 0x2e16c1532a6dc6d9c5406d80fcc
def N243 : Nat := N244 * 0x2975d1890c9796e9 - 0x276fdb79f0716ba0bac452
def Y243 : Nat := 0x509ddb39d4a9521eebbb08207dd720580efb605705
def N242 : Nat := N243 * 0xbf39aafcc + 0x1f46e92fa9b24897b80ed1c0bb
def Y242 : Nat := 0x12abcb4fd30ace5e9b981a7015302c95e484a17c2558011e80d4
def N241 : Nat := N242 * 0x17ea15ff7b1 + 0x8052ddea55f1d90b9d6ffc80ef66e62
def A241 : Nat := 0x67630ab602909de174432089f4748fb88154b0ace2991dde48c08e521d883
def Y241 : Nat := 0x5f6613fbf7dc0ff44504b5fc89b2505516ec0164ec5cbe250116dbd4ae6a9
def S240 : Nat := 0x950ac5c
def N240 : Nat := N241 * S240 + 0xe22931c5f73e3958700bd52e8d607cc731
def B240 : Nat := 0xaf8f6647f10e642277a4d44ae0cd1688898838c534a0e8779cb7ef0c459331ace476
def N239 : Nat := N240 * 0x212 - 0x14500e10872baebbccebf1eb6f88a6685d9
def A239 : Nat := 0x162981cc81e0c0a4689571594d3b925f4dd3b2ebe3d4ad1f1dc28acf8d84e2150e92964
def Y239 : Nat := 0x114d39af87a52f3464e49ea330b2b34c44b75e6b7fd46c826b7262473cd849a0a307112
def S238 : Nat := 22
def N238 : Nat := N239 * S238 - 0xcc459e29e775935c8ff38f1758ac417dac53
def B238 : Nat := 0x342970c55a102a8bbe718a8e71152fb9b93cd7c9eb85a9dafe8874553e5c5efec194e29
def N237 : Nat := N238 * 0x3e1 + 0xbc7146600a46f1add1a4bb4d0d73fa234e2b8
def Y237 : Nat := 0x9566988ac46c75fbaea028f5352fd6b6dac2807d4181632055a15efd3ffa90870981c823c6
def S236 : Nat := 0x91a6
def N236 : Nat := N237 * S236 + 0xd64bcf627eadc5166f4c3557ca21a7d524b9ead
def B236 : Nat := 0x520d86ea1605de248593d27f7952ec3aacc61226208dcaa50123d04411c43d52452130d695580d
def S235 : Nat := 0xa027
def N235 : Nat := N236 * S235 + 0xd80d0f7d92c1ce5fd8017b87fb525c762cf1fedfa
def B235 : Nat := 0x18667f126b452b6ca05aae884dbe4705c905e985a4c2d2b0f94d2cb5875d6b990547aa698900806e7b
def N234 : Nat := N235 * 0x99802f909 - 0x383890b42e270b8076e360e0ec531822e49e033082f6a4
def Y234 : Nat := 0x6d0a9642f14ae79e4f0762468a163cc63fefc606e40bc63af1b1df78582c357ec41193a3e04aeb6e500d6202b9
def S233 : Nat := 0x67814cc
def N233 : Nat := N234 * S233 - 0x66eff73538182933723e1634492d248c445c594997fe2658d
def B233 : Nat := 0x6f69be891bcee8048642060c8538ff579dee7690ddc19fbac1ff3e5522e39fbeb51932f4499a7584c1049d59dc56e60f0
def S232 : Nat := 0x7d1d
def N232 : Nat := N233 * S232 + 0x496380de6eaff672d07717ef24ecc223547ca6380196fda4a3a
def B232 : Nat := 0x153b866c4ae0a26d71569fe9c7e51f366d069877ba8db2867a467d4340933de7d4b6ed623a0b6c06d20e958d29cd574e33a66
def N231 : Nat := N232 * 12 - 0x155920c28e6cb9eae419f5cccbdecb4776158cae841318048f25
def Y231 : Nat := 0x3a333f20e6fa29378d6fe5af059795762e875dc29a30abeb2347147e36af9e11390135430ed0fa5421e573496484cfcdda4e08
def S230 : Nat := 63
def N230 : Nat := N231 * S230 - 0x62d1633a33f15370b57669bc8ff3d35eb01af053723f845f0556
def B230 : Nat := 0x1bcd09d563f0134140fc5f693f360af0fd9084182b03dd04871e7bd089e28bfdc0c0831665f7de69490357311200a29e809cb0cb
def N229 : Nat := N230 * 0x1a888b87 + 0x1de52b27a3a384c2bf8f1911c0b3b0a0e7d3bc817bc3fe9b86853492
def Y229 : Nat := 0xbeaf60d8302b04be7693699546773fc2dce9d71b83c424fa204cb5ece73cc36874a8acd49b728dbdb702cadf90f465f80d500daf3d0476
def S228 : Nat := 0x10bf99
def N228 : Nat := N229 * S228 - 0xab83f1cb53cbf60bb6ee4143980a952b7e1bf9ed1f17f511970b45d50a
def B228 : Nat := 0x1d1b63ce8a29e446e1f824571479207715b1e6acd7178e5b04504fa0e9e532d1666e5981a28cfbc0befefc6e48954567e1028de86bb43d20c54c
def S227 : Nat := 136
def N227 : Nat := N228 * S227 + 0x349197511241aa78ff3e679a9df4f9979c379b3df4b25e527509c6efd85
def B227 : Nat := 0
def S226 : Nat := 0x19f4402
def N226 : Nat := N227 * S226 + 0x1c67c44f9136fb9900772201ba12a9afd2ceb8ce46828ce5ed65feefa015f3
def B226 : Nat := 0
def N225 : Nat := N226 * 0x196b4a - 0x407d6d6c5b51483b2ae8cd2eb326fec876085facc154f9e0072d9cd0d5df9f4a9
def A225 : Nat := 0x1085595ee318fadc0b514016c875991f8e70a779f232c93601ce71b650e54e1b193b703594a0d3e92fea73d237802d8ddb72e9c52150c1319089da699740c5fa9
def Y225 : Nat := 0x315526ed5fe7ab9fc1e0600cbd40edbaf57abfdd4bcada128dc7e6eea544a8643985cb9895d1e5f77f8a267757fea5c5fa2993bc54c2d021565107b8709fe1920
def S224 : Nat := 0x2ec4c
def N224 : Nat := N225 * S224 - 0x6543afffdbeb01e6d8c1cc50823a38b3a975bd6a16aec8e3f62055dd2949999eaaf
def B224 : Nat := 0x2f4b6135742c8d4407c2998475619533e3da8b17d5262c61b11d81f9ba90cfe3f8ca8b9762d8fdb712e1cc8e8d5ef453a64dcd6e8d4fb72f65e7c82e7f7af878fe1d7
def N223 : Nat := N224 * 0xb0ec + 0x5db432d433445c62dac7bc31fd21e84d9e61fd0207694be92abde8ff486d22e693713
def Y223 : Nat := 0x167c1f54568a6e4c36053bd9a66e381eb72c383862a32f8d84cc33bd3ba62817a08a3b5ee6f7026569f0439d8741bcfcce96063547a741d057f37ea0a88c6c4fb0dbb9bc3
def N222 : Nat := N223 * 0x206fc5b0 + 0x2021050de4d1343dd896ee60fae7d2c19aec7bcbbadfef0b10d0472d6977afb0932436999
def Y222 : Nat := 0x4e773367de47e79c86ba24affdad8dca1f937a111a50d2d523f70892ec042d81192e50916e213fcb2826bd4246b2d46d19a97616be32fefd76e7a811212a55d2ba219a017ae995f7
def S221 : Nat := 0x2235
def N221 : Nat := N222 * S221 - 0xc2801bac4b3c9d0a8b33264e94befbd3ec8c665eeea705f046d437e5b509ac37bd4c804ca6
def B221 : Nat := 0x10bad1cb2419c85ca9105294ee3860b830d2cd2acb808513ce6abdd84c842aa657981f370c329d9df900cfdf4ff7a723b2a50138e1a55ccf4aaf9b7aedff7738ccc4938126c9ed194044
def N220 : Nat := N221 * 0x8e46da60388d76cb + 0x6e7ae1a19cdfd0bb1c3cb92f88e08eea00e50d655779196231a87ba469aabd8471d54cab5c9694decc
def Y220 : Nat := 0x13826366e75481da7bcb4e12ee3e575ec7c13b5a80c5409d9d0115a97675e222bd458d8b96864e64bdcb0eab359601c4cf5a3f7bf7ce02c737cb7ec094b0baf92731b1f92af4843efa01312a82294cb21d8
def S219 : Nat := 6
def N219 : Nat := N220 * S219 - 0x12a9d6e305acebbd567160ae2420e4e43f5057d24243dde7a02b894ab49cb3591303ff8eee3f2802113
def B219 : Nat := 0x6594045f7de3eba2679a6f5e5b614e63709a1e02b3951bf4aac95cacbf89d0abbedbc6a74b1cc98be6f82f4893c221accf7b3113ed63d348abbf065bec5572404f319f736385c4e8d2aaf622dd1abd732c3c
def S218 : Nat := 8
def N218 : Nat := N219 * S218 + 0x3e289bc823fab302242108a2c4bc1adad821910c5b549ac19cb6af4930a0aff5b8dde9342b2edb918ed
def B218 : Nat := 0xc96931eeed62a00446f5995ceb98d28ff7ab2eb5bbcc6d9296346fb6037d0df4c9bcd9feb3e9cd69a43da1272a9a177b8a739c20f58fdb7b6eb6f1e21e7ade4c08d2fad0c295d74ad28c705743654f481096
def S217 : Nat := 0x170064cf
def N217 : Nat := N218 * S217 - 0xf5fe2808e59b49f81682cb7973a42551b34b2e6f5437b57044c1e12ffb77414703d825326798f808314e58
def B217 : Nat := 0x3f7de72fb08e25ad4b8031a56a30027f90773d95c7b8886996e914155d2754d8505ed5844275094613500d1881ddbc62ffba031f26a151bac704f3323d3e1308f226f19252c0211055f2410b384c6620b73d91d4d38f
def S216 : Nat := 0xb204a2840
def N216 : Nat := N217 * S216 + 0x3ea172fc48fd93699369484ada4e61bfb351a96b37354c8a60390cd1eaac7c5def68605dd1609ef917f2c529963
def B216 : Nat := 0x17cf30ae5657d1fa58dcce0336daa2d1beb6de4cab2ffe267b69aae2ccf8a0ecbf6f5999a655bf200666dfd26ed057747752d9de70de39efdb2567db65ed8f989b37e27c51f783356105ffeaf1233668c33f4aee62d5d8f461fb
def N215 : Nat := N216 * 0x1e9a8048b8d3bb - 0x12303e7ad4db4c2b338ba0ebd3dbbcb46feb6258a2702ae88152683622bc000b1add433ac2c1946ceddbc8c5cece62a18
def A215 : Nat := 0x60bd912720382d53f8a0473befca008e6dd4725ed2f2e18d2514452f493b302f1229c454139d051242bea8cf54dd6cf1c2457a9823ffd7c3a01ae98f210e41b43d41e5c02bb7c76c77b7b87767b806dd77fab8a56d8abd8bc579ac8b607b29333d
def Y215 : Nat := 0x2f7b3ccd5a3c4a904253723da8e057cdfa69390ec8113ee6e9e4d9358033674e5cd4297399fb96f46997eb91dd68f0cd04c77db687d052ddbc099ebdf601a74ae4520d473a8682170321ab948f3fa976eac0d7c4d7e3b84d8ca0691efdf0c7130f
def S214 : Nat := 0x19a0f3
def N214 : Nat := N215 * S214 - 0x6c0020b2f482aaed979fa911d7be6a521c5d8608df376a456b24cc758dd744f92c70c464210e1dcba9c4b2a4536ba02f9e68
def B214 : Nat := 0x12f832efa7580d9b884029d922733c2d799575968f20abe7740de8e1e16ba9c7e94c52dd5a7f94bb360ad30c0648e08689dee485fb04c8fe20e4ef58cd03254518993f798f2684b62e52b06c7d3f43004b1c30fd280872472fb9bef9319cba56824b6e1
def S213 : Nat := 9
def N213 : Nat := N214 * S213 - 0x36282c9745d2b8661be48889fa3dc3f501d9bdb918ced4fe773363888925308589e84d04e59df5828038b7fe7c269d62f244
def B213 : Nat := 0x14b927f450148681654c109b1549f3ca4c0e851f03801cae9a9c00e9564c5189e97d4488c4ec9216fd00014408aaf912d31378bf0293aeac1d0988fad07687b0021bf993c58477dc5a83e640c0e7b80c7f96baf6f781716130a753f1530cd103136f53f5
def S212 : Nat := 0x5cfb
def N212 : Nat := N213 * S212 - 0x8feecbea4309954ead2f84954017172d8131c0a685d3a3331985d1f079961992c114a770b6c6d41397699a4c25d2550242f360
def B212 : Nat := 0x1737c806414037a43d71fc5e01ebab0391e82f7058f7ff27e4549392e189e50a4dccd80f31fdf11a619860fe08b60ebeb06e43041f7dee2010d0c67586c1f0abde72c2cda2503bbe39fd4f22dad9a2fe52442d319e2be0e7f8eae532af0c7ab2c173efea1037
def S211 : Nat := 0x1c7c59
def N211 : Nat := N212 * S211 - 0x2b56556bb8e04f202be2c8be5182414b5864a36d4c9aab6f8efcb19f073981a76fe2823c12271e472dca2f6d168baec65331a21ca
def B211 : Nat := 0x25369724977166ddad635324b752e559cd55d379beb71178ad236e886afb431d25c6e46d078aa5104106915d7e787126477e144d3e1e9864d7a1223f3f8f40ddb4c0bf864c22d435f87a5be1a078ad283734a0c90641be08db7ef7f215563f0840299e6c9d4009fdb
def S210 : Nat := 0x28c
def N210 : Nat := N211 * S210 + 0x141bb04fc865ceb11bb461c2611322bbe1e712adcc0ebdc7725a86a016a8a10f198a5fe6ec582b905962aa075a53844b0e8b4962ab
def B210 : Nat := 0x5e4f14d5f6c674c9244cf85dd7c2d9c5a5b9170e55bcd1c405c5a2a6afd703229d253e852c65a512122e92852ee6f5af17e30b13618fc35f7ffe3d32498f5f7bd14b32b60a5ecf195158e93e73a6ec244dd8c223e7686e2f20f231e665632096039284aeec63ed15985
def S209 : Nat := 4
def N209 : Nat := N210 * S209 - 0x123e6a171b2039774eefd4c2fb8169141df74f69f2435e2ad03a2e71292d38f57d50713f17fb835c3c3cb4b852fadada023f2c0425
def B209 : Nat := 0x1485f68667babec03e1c2a97111237958243b714a4dfe8965cbd2fad85ab15886fb51488bbd5981137232db0f23021c8d554bf7d3462efc46ad11036852ffb79c11fc442c37d3e41e775554ee91aaa4b837ac3a96d2af10ffa68cf26609ed1194d0c6b63b514f2e1d87d
def S208 : Nat := 191
def N208 : Nat := N209 * S208 - 0x69be3380ec0e39edc81fd0c41e136fbaa96a4d36c92c1ce81484ac377b1ea4a0e57bc3084781f8542e09999c1da3551631894cd8f26
def B208 : Nat := 0xfbc280cc24cd13ba59a7027e80546d08053dc86b07ab8241b02661a4d132191078b856b81bc640ca344cc0e841eb6099b78ad292e4a4b3cb3220bd9f958de3a2edde65cec506ce8becb406fd68b7514ae9004ead02f5a1fb92bfdf24be1bb80b9179bd97c660e38b36e5b
def N207 : Nat := N208 * 0x3ef985c - 0xdf6b846a1eecb41526529c019825c34de7e3631af1bd505bd64de08cb969a6b7f6f91f4d533baef12ef3856b3570ba09b2dbc87d0a0deb
def A207 : Nat := 0x7eb41b812130addc4e8dd6e56dac306647cb4dee450b0f51220d4cbd1ff153bf8a40f4df346639484bf990bb462f14c2605c0362e124c84ccf7546b9f1a20c96c608d4c3533424122de922467b9eeadf1b62044e5dd7389131f3e1ce5e3a67cfa40d3bfe553ad79fdb782fd22b44
def Y207 : Nat := 0x306b65811e32d514cbd0bbf7388639f2c07cc709a2208b0d1cff4aca4f24400af6127dc1d8a80881284b12a41228396d001ba14c4660df093dcec65050c22855b8657c6de7191c6059685bcf0153ddc5797b2dc6dde56170e369db137035f64e105f3ab7b1420f371e6bbf94bb46
def N206 : Nat := N207 * 0x57cc + 0xd1dd868a02f3ad176ae1f28fcaf6f8e5ccffa8ba58ffa50a5fe9a7fb9621c2d652cbdc5a3f70e1dcc193adeb5d44cb7743f5b3bb8c479c7f
def Y206 : Nat := 0x1afd627310ba83418918091e8e282c3d7e6c6568c10eceaab77238c6f70fa1ca3f9fd23ef2f3c6c386d4401223b448c32fa23756ca745ab84c0430685a57042a947e4d3c7fb392ea52fa64a4841086e17d0f601a1fc6e0acf7a657880e8a5af9c3642c7426de9b1ab655e7374c294874
def S205 : Nat := 0x94935a8
def N205 : Nat := N206 * S205 - 0x16c9c5d43341cd49530eecb351476bac584bf78b9600a87e3d5f5f5b6c8eb45a1ecac85cfc7fe4496c6e2bce4682153fc42eef28f875ead6c431
def B205 : Nat := 0xfe0dd43a9231ca0b7dd2711992439869b1e00a443e01af88fdd29a05f145d8d9fecfa3f4b642d00e8f7d0cc749dfc59e53c4c06329bc0f6a137c8e4f39572c9a81e7b6d2941838684d61808e8191b7d599163630b12424a1be2de4ee5b7e13b8b597e73179e77e7635ac26a5b48c3cbeda482d
def N204 : Nat := N205 * 0x3fde116960 + 0x3deeb4a5af8f9e8575fbd1f8b036ef4ba8c31049c8630c0cf16146dd72143a1055e660c837ffaf106bc1c952d9b61482ae0f33989cf2cd63ec8df7d1
def A204 : Nat := 0x39fcf8fa991af9867aec957f73f0f9e8d4c3c2fde7dc79203edc6a552ed63404cbd3646de6e5d99ee908bb1c9c15e9f5401361c5336f6b1aaab147805f8f0a7564cb3a43be77539478c0ae2e7c15de536e8a54cbe982993b684b7840910f2107fc8d307bf1f31fde6c17f2d60573dfd40ec016e95888d7d7
def Y204 : Nat := 0x23734f30a91b130392c8dfb6dc95622ebd61d5ba2819e279bbe98b929131544cdda1a83a930ef4b886dd0705a7086b9222757b90df8b541bd019c19486c661b178e23f326ea302f9206704f7f8aa514d6d562bedcde795612cdd0a7afa376a88fb731f83fd9f774460b2df4dbc238d2e8f40fa8c5b0146ac
def S203 : Nat := 0xba5c1aabc
def N203 : Nat := N204 * S203 - 0x20f8eec9fcd939900af6ab51a6945be7869edffd717a364ae833dc397682e5b8a8701e8a94e6a8093cc3aea3052ce7e961e5abaca5784841044c75e7d4d17
def B203 : Nat := 0x3b0fb0f48842bf4277ed60452c5f43f61ff3549230197c1ec03e0cf84c0a89eccbc74e67a85b23fdaec67c044c3b5029d22352530aa3b47e2c7f92b7257e01d1ba99fc046a093ace140be8700a81110a5e23b1331238cafca61afd068ed3775fd7268067926e3543ac2434a111f8cc15669d2af8a62be411f45d90c57
def N202 : Nat := N203 * 0x5529 + 0x27fc805e7d83f5957bf11054712d0d54d52b16438ac8853070e6ba84f0632a29b99b91ad1adef8b7577dcb34d6fa53641fe86cf058210725eeb74064a6fd924
def Y202 : Nat := 0x1714327a85c3b27632be1486f47f5f58ce7476d5e6a17a84312704a18e64fd92c05b666a0bafddda32882f6a140b6e4e5cb365facb9dec6452ca3a6650d0708107b03bf82bc1509002be018498e92a8afdaa8a49d44c13eebadb764c072a36115461bbd2a6c505f0f8c8d460b07e2ace27be0ad667418047694e3a3f176cf
def N201 : Nat := N202 * 0x498d + 0x1448ae78d8a2a0f9cb5fb1a2e2334af3af03f5068eb260c4fd812fbb2805eac6639bbdaed18d9337e21392a1dddf5b1434b91b8a61ef013709097f5656f2ac1ba
def Y201 : Nat := 0x167e072a0d25d5af36a57a60e005c7b13cdad531eee2d470e5d8d2fedd4431478d15b06f46c7a4c0e23e1b61ac56116b8edcd402c663b425ac86623f3cc712d64e82b4db5b482122d77eab9ff072d3dcf7eb2077477050b61208b4963f70adedce22dd58e1d9c5e7b4068b5514ed3c6115c1162ffb9871f0a1b16e8b6a2a9b25
def S200 : Nat := 0x117938
def N200 : Nat := N201 * S200 - 0x142a1f638c9d4975b10a7469273481f3817895c5aaf54cc90a1d080b490a2fb1e78769917be406c4dd2f148ee1622d29d204f1b54f6059e0ee3ebaa6ef87542a9d5
def B200 : Nat := 0xb856a7e227dd725343fd3b7b47a7f848e0f6856bd5c5fbc5907936b5b3a1c08d6015410db26fffdcbbb2b51de7b8d79768421719184e010b3c3592e9d87cee4aeb1059b2f1938949d9c1f96ce5fc10b8f2851a993fdefebe0d525711554ad999eb78e9b7bb20ca4aa04a85ea398c5f468ccc1ba22d216fc51a521ca4ec308d498094
def S199 : Nat := 0xe340
def N199 : Nat := N200 * S199 + 0x2f1e79dc9446389541e8f1709dc663bb45a3e64612e9c00a8dbf743f8f8845f040b8ddd3b0e3affc5a8d62bfd3bb169c0726d45f6af6bb7bb3c9c7f09c9bc0bc5d915
def B199 : Nat := 0x31478d5a00377f07c2e1fe7566a629e14778bee228551a927fa90754baf459607411e237882b520bcc001fb2506ddca58e202eb5f8d498788b9932ce896d5980074a6319217677ae9d4017c8a640c9fe25ec48064e09c6acd80b9f9f79f205784a02be757599d9c091f7c50fa5989778c2b77541ce6c484e68ccc4e41689c2cf307a32c40
def S198 : Nat := 0x607ebd2
def N198 : Nat := N199 * S198 + 0xb2003c6716be3d029ad659b7c6dbd5b1950190e854845bf0ce0ef8c0c331a7652de93846855283cf5e7b305f36f02a5aa825b0525093792ac91636734db7fa4e147c7b4b
def B198 : Nat := 0
def N197 : Nat := N198 * 0x2146c2fe6d8014 + 0x6c14c7d75f1c6e17835b0d4f837200ca5ef43089c0a2d95ae918b912361d36f1a4e3527f8e16fa600eb668f617393e96fd431672409955cde51d17fca93b50d858d76b28b29615
def A197 : Nat := 0x207d425aa4a92bdcf6139b33b7e2c4d3d862bb10209175bb102b7d40610412ea09df2061193562a82424108ff36ae843372a215c49dc874a775f408a7251ecefbb7395d14ae261879c3a1971336cd1373483d7e4e0645a800417ffb9ac5bc69b3a8e4af0b3e7cc3320356ea9e8a4620d413b7e64f56623c8a2f1b2334e6911785cb8a920d68a0a470a80eab21589d
def Y197 : Nat := 0x2cde2db2fc61bd657b27934fd897662ca2640503bcf8037d9503fc89f531522e9d7b70601b1cfe1fd8ee1be3ad00e82497f6e075fb07c389f7df997c364e72d049afcb10184d75e0390a2c333205ade90f461149846c9f6e9ad9def8080aa069d58e5fc9e76c8fd8d904c2a823ae972b320893af4077a36f2c764c7b3b62e04473b8b64b0e7bd05d269fe40fd71ee
def S196 : Nat := 0x5a13969a0f80
def N196 : Nat := N197 * S196 + 0x16c551136522a60fa7150d202de2622b2001d7eb9f8852eb8bc6793b9209df6d12d1d982aee640c490f666ea95c55ca460b74d8dbf7b9950c815c7e3dd4507828e0b8a360bcbc59a808bf
def B196 : Nat := 0x13f9ba39a5316d987d89fb3ed80188837cf846c5e18fc6d3eefc18f14205abcde7bc3514f9774dc0c1885cde2d0f7edb29a2b89ce16b41f5ed2553c2f00aaf6a6368c8f695efc4d3baeaa812f017ca908a9ae412b1daca945101b06ef440acaed3c9dc1bbe47651acf2236c63e4c9756f7e1f7e02658c68c1c644831ca7d8f73ad08f1a9d50cf9652fdc0094bc50290bd36fc6d7b
def S195 : Nat := 0x22a6fe0
def N195 : Nat := N196 * S195 + 0x36d551c11ee1d9c415e02ebf79c306b95e4605861dad8ef67547018bd61001542858d69948f6fc5c766e0ebbc8840fe8872c99700c186d16d8a7bfd60f46b01c84fa467ec40a1ace88c7034d
def B195 : Nat := 0x4249dd0bff463e2c07372a5efce31a075a317ed9dda6fec83269bd6767ec037c45812a33888f5216fcb4501497b0affa0303156847ab573ec59cb23f2553049293a8867b59f1c530aed663ed86761775a0298afede50a6039387dc5e3e8731422166e7f66defc6019a900d6961d22795df750e8f991fed6a7a5a58497bbedc259fbd2967d81a9b512f2edb697486eade982df3729b27362
def S194 : Nat := 0xdb0611d5d0
def N194 : Nat := N195 * S194 + 0x3766906c6e3a37bfa762d4e298f9945374c8ab74d80bb82feb5833faa06af987984695e6d23bb189eae845701d138528a508bd0020dbe26e9f2077d8dd8f5032f4a47c3eb270962e804b71e4c7725
def B194 : Nat := 0x30ee572e92a381f3e415d2fc4d8df8078e2a7319673b7af4dff251166302b40ba3db89029dba631bdb5d63fb8e7ac015bce8aee62b730078c340ccc1871b72e5b9f44f12d83a7f0ad9df66dd09b6f05418c2bc69c8ad703d4a696f3ab116c55a95d7e1e7b46b4ca6ff69f25cff55908f7061d3b9a3ad0ea155484b5b71a2ed63f7c652c5db840975ca8fdbbdc3e462af86737b88dc600726e568f0548
def S193 : Nat := 0x4177a208813
def N193 : Nat := N194 * S193 - 0x62ea51a82d4639633d1e9b6c70a46df955fbe7bb8cf6466ffbc50ca902d799724d837f00112c9e42da76eab54dfc8eac9ee477e8fcb879a984690ad2ca8a470842c0f34497e704d998a9b919b89b5c3244
def B193 : Nat := 0xca861ebb84085a6bdb1f14ce6a1769c97b0424652e8cd0d95c2b119ed666b7511ac33c11fd2909b8256c90922e1943221734f6d3bb8727c76d929389a78187a58959561a67aa48e35d31d7f9080368b12133f941846a433fa4fa36129b4bed6f5d141da350b7dd86c4a83eb7a5ea354669d58a7dfd56237d1e44ba0dc8c07fb06cd5a2d0f3cd37d71412979615dbd1eea1338cf6ce0c15db4e940cca4db33603048
def N192 : Nat := N193 * 0xd4212150 - 0x299a146a59822be3b49c1b2f59d25dee49db872aa0435217e680fb5b0b31e275182a8e79577d28a879dcd63c189c63108da637f163505e138c47a641feddc56e2b6084aa95c3de876c0ff7f13d21bdfa185107
def A192 : Nat := 0x583c40ece7eb395faadc598c9500f6b12e14aae5bee84f9eaa91813e3bc0805fb457a5d9a6337e4780fc4124543876107cd7b3da69806a7e0e3f2939fec75bcf831e4d99b6ef00aca328102fd89442d150e437874eec1ef0e887b72d0033c7e64f3c4fbe7e1c777ec5d2224b24fcafc337bed856eebf452f2d96d472e5f9f0a1774b6fb868963694a43cf4b1123f5d8e304bee8a46f13532cbdfbf54e4cf07319a176c2a3e9
def Y192 : Nat := 0x3aba004f595a94a2112f223a94a5b5af99e0e3867ce50249692a352cdf7d01d7f23eef6591de0bd537de6087bf7e28bed0f208d8ec24c6b991846ea3aefce1e10d22d25b34c8a0555843525d6d38eca0f07654a34132791ecab1fedb131a5291a93b5527e04fd932d559a3e569690b35ece281e38511f34ad9b30d7ae34387cab3c2b45da46e2cf5ca3f176f864a7bbed5b30b22fd1228b7adc8e42a744c23314a0b82a427
def S191 : Nat := 0xd44243c12b
def N191 : Nat := N192 * S191 - 0x5d2a0a818c55f1ce2a94b21bc81b437f77f7c677f937d0f7352e0b4d3009014951e1586726850b4f710dcaf99db863ab339c476333475ce9bf2476cd7316a04849ad1f79c0b80b80514fc015277d97edd9f5bd9ece0
def B191 : Nat := 0x226a108b78cd4aa6d6b1063c14caad12a71b774fd978d6023e31229edb4510086282af3b384c8adbbb941d935618ecbaebcdd72d3238719533ee43105e984cb8629e7e3781a90ec7be14aba511d62d687948986b1427c2bf6890cffeba4a0cde81a07637e921b3763f77258e93386936ec9989410935c88e6f95d44b79d5cdb455c76e0d9f0deb098b0924fecd27ccc6ac7eb08d937d0629d96d315e0e94309133c93bb51c1b0da16dfc0
def S190 : Nat := 0x19d578c1ddd9fb
def N190 : Nat := N191 * S190 + 0x16bddda999735f6d28395f5255e95512cd74e769e119cbe892b092980a40ee7dda61d3beb626d928f001513b391769f42228ec3839bb12d934a2a9ff8637fc9b466ea9727536b98a28ffc81cb1b4f92da398ce9e47b64da166
def B190 : Nat := 0xf1c87da62d3fd175da8f9f39d51a4d369ea0c3d70181f51cb94c4305521a8587d22828223523a6ec31abb47b480cd8c7683fd4a9e32fcadf7a1f2938459d8694217de1108efcbf01673daebcf10a69a9eeacbcb0f911ca26d7e9ae54e9d674405343980ca5d88158b142d6d63f1679237dabd5dce900652300667180ae1d10c7d66a60a649fb3633f6e786c274933da8f9ca26752fe82ec9ed64237f7c7b42e061f8f43b725fadadc03ecd4df74153d52a
def S189 : Nat := 0x3600
def N189 : Nat := N190 * S189 + 0xd19e17972c90f5ae1b155b2f4678d6cdeb286cdd3f1b5d4997083dd55dcb01b94cafc20316b69328764256035034833bb7937d02eaeeb2d4e4ab2a870241999a59cd44f5c7b728df62e016d510d5117aa293dfaad4a35eae885
def B189 : Nat := 0x3350d669028850fbfcb8f0383e360ce5860657b01b908e28d3f4cc6faf160e13959e9dd15916443912872b7db5359843d355cec10d486028ef0b44d2b0f3884216093e5069ba12705fbd15de72d56ed7b1361744750987633e9b145753bfadb777bcedf5dea99addada57a91640168573e6d02ddefa99d1f8999c48a0beda44bc4941a8b3c3880def2182028255b00ad456a835a7dffc4f60b1dab28841ae03443bb86c0ee0b45e565d59c86e94141e8e96677
def N188 : Nat := N189 * 0xfb94515340 - 0x9ff8c2f5ac902389535a80d7f60286258deb87754c532117fe6cd509a706bf660c5d6b2380055a3d57c2a76ffb0a9e6654512a54a5e671f2b1a9b8d4e02b9809d4a94ccaac726f2bf468f2bd7bc5bcf99d4f5a5a040e29b7ba994c0f
def A188 : Nat := 0x14a350b170ffbb9079482e2842f76578b72223aab50c40bc51d3939409644ca85757d2adcd3a95996ed0d8810d27d169adfd02e9969b66e622b170462b03b726a2742ec9b5f32dbb88241ef3a42d662f212854620c0b4f7f4699e5e830c5366a8ae00c5a60c013bb119d93cd574700f6d5b5d9f0dc68e4f12186d49727ee67c0f64220e38786d20f68a150c8e6f08c51dd2abf35e830c4e367c3631fcda64bb21d728cf31de6faf9815b05f5234f7666f2579655539ae837
def Y188 : Nat := 0x15e5b356d8abea412fae25ea0dade6d62ce007b99d838606d92f33660bca5ad59d4e7568529d8e3600dc9696868d79f46a92a49a74d664ba2ce84b166cb0b39600851f3e1e7ebfd9dd29f6a3c220ffaba23b2f6347d3cd0a59f2466cbe9fa5072c66837c72fd92d58354f7e370345e87ed7febb945115ceb61cb7edad482656877d00273b28f7c6151ccd9551f4814cf71cd985f323ab3227d3ae7455b851c6e68438c2b562cffd544bb5a095145d96f9e3f78280781a358
def S187 : Nat := 0xf2f8
def N187 : Nat := N188 * S187 - 0xe3d595de9c4fbc6716164235b477342f356f517fc95d7f1e92f43703ce4672594b1b4e02b2d2cdc7b28e570a926e4666c6531bfa66fdb3bb3979aa7968a072764b2719b6b1d6adcf8d1694ab90a1071e81a7447a8c015ddba99b25f561
def B187 : Nat := 0x297693eafb42bf6d8fd731f8cd0171cbaacd6102c5b569448b6b1b05f0cca3c5678c56098f12652a73dc4587c262c5adab6aa62489c2fcc9ed93187848e304098c77576e90ab85fc9adb6e74978c424bcd2affae923e38f5bc1ae73da1fe0473f936a3828da80256b5f1cc3769c50b3dcacb311ca04d7059e61da56648eb7383953a770d02b059bcd51b289cbe56a057a4d9c4e6f19ae50cd4bf3a32cc76a7294f80a522a7f9f6941b5623539027115db6305f77ee98e2759312
def N186 : Nat := N187 * 0x1ca335 + 0x49d82aa5cee1f21deaf3065d88df144fbc3eef1dce15c5c87644e7a6cc3b71a1f671701f3c74f9991076dc15ac7f5812a753aecdb0186d4a71ea9d3a3196a1403f0918a440f581161b20f521ae8d75405ae95c78e97d516dda55f033106cc
def Y186 : Nat := 0x43dfdcf954cefcbb15251e0948a117dfa2365c3c87f171b9bcf23ec5819fa070f329f6d8366527926814f5756d6e431e291e0098944909dc40d356e3aa8d0449e8f52842f6f81d93449169d21dcc939044d59e0a27866411e14debf18a91b02e95b058271e48fab9bd6e2a74933adc974bad81d932d73beb9a9e1100724eb30e8b9290ede165658da62f5911ef265be8cf46dcfb509cb2229639e1a647f1076a13f2a6512f3213dcc0d60d3891a458dea8764d178eef8edfa11892964
def N185 : Nat := N186 * 0x36037d81dcc4581a120 - 0xd83f875681160e7f16c2921132d5cf0c0bc21a5233828cea9448bb964c297ea4b95510831f9e0dd9449ace45f58e6f39db890ac7d2c18706f548126c2f01bdd30efb208472bdd7fc61e5a2ff6ca0255bfdded2b5a1048b349cfee9adb7264f0b5afd7
def A185 : Nat := 0xd7e94c0d2de63e496965d8fb0231f2754847f25cb8285ec5e9a610993f9cdab7365de4dc38f2575db8d60e49fbef4cb37d335d95907ce5e5ee9417096a3275fc4aad89d7d1f2ce2936ca8d28114a02e9b3ae27e4ed2af2ce8d50a59076d0c2ad131410555eb49e201fc028de468ac8316fa1c981c8f30aa8a04b6df61ded3b182ad1857ba36ca9ea2dd51025fed3c0a1db27d545ea271ee72f52bcfd33b8dfaae9cdeec4d0d3a83e762aca98ab1ff749192948c4b172cd8d2c4435f130ac8b6051abcb6be97
def Y185 : Nat := 0x55cbcb5652554bcb882392a1abc2f98afd8b558fd7bb5e1b5e49d151f30110bef8f3727250b68e894b36cff2826a525a089b84e655cc451f4d516a1d37db114d4574396ad6026873f9ce95b6dd574971d5a8960cd25b4f07f22db824276afef826f8faeb1be906e139ab9648b0eb4bca780ba8ae563d93f5fce9706f97f15bd075d9068f4fafa212673bb5a9261ec625131ea2bfb8f06c294936e69758c18ff55b7b72c84ccf812b71d6b6f272c57d6f3c784505a5514f23fde24faffef422a00837a4cdadf
def S184 : Nat := 0x16b
def N184 : Nat := N185 * S184 + 0xa645854c194be1430939382803fd5cac22639215b9a03f46112dca1e69812acd72fa8f8b024550261c9b827c18803ceb7c6f25fa727a46a0832ce5e0900e46caf8175edb4049c6469c8b2511d8883f74d94a4e3df159e0d0a6d3408b38e544ba6a06880
def B184 : Nat := 0x134d8f11262b11bf881e9aefbeb718eb5f31c0dd55e0755bcb3cc47abea79946bba2bc04b9e3443ef9522b86e72154522f9c4c51f2626557cc9bf93fb8908a244117f785101c522f9f86d78d0cc14a090ca015687f83317da0dd1d2a7ceaf1babb3a32177cc2d47565925a1512e1c934ef7d349eac3fd72e6d27a82edf7e88934fd76d351ffcda271bc27d82dda69f61ec5fee96fed369f8b43840ee49f8afe80b2c038257770df717965372ed05caff157800e4b5c3f2206eadb18fb4e21b71d18d48a32501f5
def N183 : Nat := N184 * 18 + 0x2bec879d02f38971f22efff6b25ef0e68b1ade2e046440a03640421e16abed06fadd33d0512fb37833a33b0d5e704e4ae0e905709f36ec24e8465f06fd1b0c851f77046110f8a8917c7a87641afd57bf22a86332c22ba90db3fcacff11090c71d2dafa33
def A183 : Nat := 0x16c4e9fe48dcf835e8fdb7256e4abf04d0c0e511f7c4baf410013db57b75b46672a95103805690842aa50ee45a9f8111e230b057bd1ce2c593934b268540f71410047069a8a034b81b43f6d38266cffcd7b303ae5c7db16bd6e36331ea043ac660caa49ef3a5f226b496cb943d0f3058ffa8f085cd1559731f8ce11acd1e849f4a46e908848cbbc46fcf73eafa67a0974549d7974ff4a00ecb1203c6066eddaebb2300c4a2d2646fbf5cc0283b553a574da4d5ecbea3e5313ada5c10bed7736d944c7b684e83ae5
def Y183 : Nat := 0x152032cae1744e3f1f0fb397d61950f09986ec503fdabf8001fb30edb09d8ef2517fbbd7f400d7140622f565d9ca760dcee52d2e92904c5eb51b85638708dff8df8f6af47bdb5b39fc2e20f2006d685ba7747311c076926888a6148cbec92c10ceb10886c0f2081d7277f0e51f8691eac0b69bc2d30f5b06229b839753401bbc7a2d32cdf4d4b8b7a29c9afa51e7eaf4ff2ef843caafc6ce9f32942077cd31a671eda312133d8e40665f7fa7ebeb1ae59c3d78abf009db99f7dcf7c04e19e75db3603b93a136b8a
def N182 : Nat := N183 * 0x2439d + 0x2c8303ea0274182b6ad9a66eed43f1ab4a93ae084084ce69878ed620fa53293d8417a7dee106e3a2d1c8d47d9178354ec2cec8d2f2546c29211f2a749d0e2ad137500b0f3d43d1b0695c9c655d8ee9efdfe2628c6de9c38dd781db7bfdecece6a1601df4f4
def A182 : Nat := 0x398cb3e6ac3e561fd637bbc02de2f1b1085f13ed7edab75c12423b71d28410fc58daf13dee52ef86ec2fa7f2fb69c6ea0977cdb8b78ae9774b53641175a86ca81a1219d7ff2d3784dff4ff2304dce3db908c329238b4ba11cbd275cd6cba95b31f7502821cab4be8fff1e6565f4c1b32bc0d9831234cd3ea5a4e28d1860d2ba56b640d6828d09c3c82eb56342b5b0933403ad2dbe2613d1ec376ad93f9a0cd3d6f8cd2e40b5a87f96ef159db9fb675a34e1f5e544263ca9d084f6028544715e527de5be88f2c3ab957e
def Y182 : Nat := 0x36eefbfc3883af4b419cf83081736802ad0fc4728bcb45b8331ef510af5a06cd353b3569b6dc3f89b46bbd257a9cae4d5fc78754b05f41430def8880056f6631dbc9668d970bfdd8c98b4f61871e57e8c5d19040dab9faa569f1e8173ab0c69bb1ff4775b602d48c2545e01e0ccc67ab2e7c5e6c0589c7a306aa5f8eead06e74011a2761c5a2bb3290ed2082663c010ba3a5959e1e7d3956ccc3b1ca086c06ad9aab160be219af2b932714aa1fb87a3522a37945219c72e4d4ffb5ee9f09a3bafdd017eabdb52dad82c
def S181 : Nat := 5
def N181 : Nat := N182 * S181 - 0x491204a22fc6d567b9258922423a95372fa155a516d015a8a0ea683f95f21f9d797b5169906f41a83d9bbd8f541c09f78e9d8008119f483d1dbde68e83135c5ace6fef069a96c4b10ef3b54c1e54b32e290a7f95677627606ec656bfedbcf6baa84e8ed3c2
def B181 : Nat := 0x812dfe11d2a04dcb320268eff5400e65ec2e477e1207d9c215af3c81e0609b77446d0a656708dec97256d71789edc6d0cc2eaf0c03fb2a9c27d4efba19baa32c3e0ea236a9d74fc017d8a1ff5ade7f7be5446823f9735a61044b8395eab44330bf4daf327592985038df31c1109e81ad0d6da32fc9c03078fc9b4dd873860bd8c995b0190c4ceade91390e13c6311df6478d0d3458f1ecf11bbb874833b7bad838958c75b047631391025d9659210e6c599d3a584ce5bc53230d12aa50b9930f2d8e410ffc72058a1fc
def N180 : Nat := N181 * 0x3a722c05f3c831b - 0x106636241a9cd0433b5292f091744a96df7df4b4ed8ab9351697a4e2b24c3e5ace161e53a6741579585b2be7525f7404aa589b991baf782e304a04c96538e9c837987a55eca809bb8a7eaa72c8abeed12da618b6c2d4a327727618e50c768c955dbafff3d47cb89fb0
def Y180 : Nat := 0x4528837d402812eb7b07385779f8e170384f326a3c587ad2d0f23cac09a9fff2d7a80c6434daab9008a2e4131f80dfde638337a319fb1b9d139b265a827e23ff5184124ddb1165de2a2fcfa5cdc8c017c9a6ab9a3e50855d2240e95c802e96012d6069bd53e1cbf61cc9b61a7f8517e7745b974becf4d9e9e02a8a93fd7918f7076a8c851fbe31f95c0a5b09a9ecbe11947e800ac06507f609dd4171028096e8f58ec069083fc87c5fa0bc1d485182efc586ae2f7ee5fb81d4a63b720bc46563b85e463087a628feeb10794be02d55299b
def S179 : Nat := 0x4ca72648e
def N179 : Nat := N180 * S179 + 0x758283223246f0275ee35e78ea1b27764fbf2f96d877d9648a109e7aa29d0a23094e51fb7762bd8d5a2060de113245a62f074ea1150ccce8fd8b1ffc6f1ab3d8145f798e564d665c2c6769352115e6d07255cb315e3ac721b35ecc4e74a18f31885e77dce6bf3b11617df
def B179 : Nat := 0x43a5f6dabbb145113582e6deacdb6a0b49abf94c496ecc318a51a6dbc7a7e1bfad6cc6792ed374984c964d47af3f66fa6c9ab522f25289ff3ab67482cd8668be23e99c19053a9b6f5b493eee9a3ab97a8dcba63564a438fe21aa77276029b3f7e97151134d0784e0fb56ef73fcb3fbb6d16ffed8ab4aa9fc6bcbc86f2bd10cd5731f3068452a462a637c3157a41aa881ff6b2875c8bc1f340bb91715943f65f1fc0764ff0245ca1b4691a0d181d9212599046eea11529f0960de6868661682de3425a385bba665d2d39f37c30e2cf6c1f2d8c3aa2e
def S178 : Nat := 0x43bd155bfbe7626a
def N178 : Nat := N179 * S178 - 0xd588fbd9095c2915d1648b8d32859b4c41c9f2f82c8c46cfd12077d61d51e32007b6c68966825672920affd6bbc23a2e8a1e301eccf00278c8a3d017a604c5bec81f3e72a566d48c48282e17a2d6cc26cb8cae739436de1b1433a9a7070fb1b3d36283e32aa50048b641aa8ff04dd
def B178 : Nat := 0
def S177 : Nat := 4
def N177 : Nat := N178 * S177 + 0x22765aaf20ac8f900b638afd772bf2b64f7ce13c20ecc4317addeef231bffa2240313aebb2bfee1ad9ccb23e33a026b4ad22c336e7e7031fd77ccdea1931360a44033617db75edf2fcd44f351c7980137ede11b306ca71d2a5167110297e74081b5f0106b90992e810079d48466a17
def B177 : Nat := 0x146aaae3f8a4cf7cfccf645d3a9c71e20069088a5d2deb49a3971a60731c092b0d3ce3f4c484547bc47ad81a4015874ee085a1f6f58b2b049b6b44a74870cc2c87afb6e471e549d460ab6f04d59cd2fdb49f7a4705ba54964c06908bfc4031456a8d830db9a4d115127a8b6f9383cd6c9004b3eb0f4a3d05eb48e6201586e420760d685597332a1a6c3c81150825ced5e14301fda0e8de6541a6bdaf9ec46ad0a094ebd0d242746d00daa748c4546ba2cc3623a19c49f8e72d35630f4e2de9d4cbdf57d5909dce180db49c4718d852f868770687ddf1ee97344100f96f9
def N176 : Nat := N177 * 0x2471330 - 0x33670f4addf07e4537b3293d075bdc8ba1c2b106071b838203ac3bfd53ef25019fe7017e092d47092a83658f5524936fb1df2667e919282eb7a7b6c9818fbb8b8722bb2a49b6e1591b9b951dbc494645a604abb2ba4d40dc7fc4baf255385fc6b96a59fe0006d56beb2532d6e0eb0592f
def A176 : Nat := 0x371fbbfc6674d2905e042e6214b37939992282fee52f5406230bba8256b42ed8707920509990e0e01998a0538ecc290622313d2754ae7b3954851782f091f9d1160d27609597c5b7ae90f8c0f87dc17402c36af74db9537f1ee0213e83ebdcc13e9fecfc97570bc2caa5ed5f846781af7bfaccf433321915c873f2f8bf88c696f0a620782864dd26d1d00a11206ca3a42d882562dfc19b6b65cebaab605d8599fe1c941965c9ff8183dc3762760ed10b32d4a0f459f801573472248b6fa64d30902323758cb69b999c03e0f92d7bcee447854cd19efdf8bf0f9bded85262f0b26
def Y176 : Nat := 0x4a858e9fd5c912fe403e2789d6040135fba1b5d5a29576e26bb89f657a5b53819971cd093215276c7dd52fb51b34047a33888274cbb16ba59b348b9ea00e264cd6b7edc63cde13d1a612c569a92c7f3c3c629af7d81edaaba283ce5bc3f2831712c72b517c2240c5240268d05571d3b6a02a46622cf7875c17e3a6b9e014ec2779e25616ef075b413bf0c9f41698e021966a0d66d09de3fcda2fbe9f58ff2190ca420c772c602cb04f5d2b41ec05cd2fb0d06917d636d8b58f839d21febeca3fe7653ced5f2670ace213009a97c7c3aee6b3b3ed81fd4063f46e8aefdf354874
def S175 : Nat := 0x7d3
def N175 : Nat := N176 * S175 + 0x4946b9c76fd60ae37d0cf653a4e8f1510de9f555ddf0a2f92af613d6814b0c07411524857cfdff8c4f7e8e8bd5c9a3a5bc9947dd09f4285d4a4a109d73ca06f7a0009fc8e901bd138d57c0fad22964d8e502b3b89ab3f6aa64033c827f048f5ef906f0e5b9c1df06aba02a998ee788ac7c
def B175 : Nat := 0x6fc86313d60abdf35385212601f60bdc098a7ef67b20c5ef38d1dfbc1354b6a550264800d270761efa8913b5c48093c343055cb522aa01e71e3d646d604ef4472f1de87d383a19419ac178db014bc3db348d306ff63eacf43d7b16e93455c9f8e3ce8c22ccbab3947abecf3090af2bf53333efcfc9bbe3f4eb41bf46bce71c19530886d24ec472f578ed79839b44b6adc4fcb6aeea3c8c0f598fd56ccf296b26fd518bbb52ed98530c0184bc604f2f3dec32f4b0ee69cf57739992e20b3913263e578489875f395bcc998d6cd04d754af4611b258d2ce3d5c7288538c023e525ff4
def S174 : Nat := 0x87556f
def N174 : Nat := N175 * S174 - 0x3d6be797afd1992e4c2f93e66e7a00ae4bbc9da5808bbeea749a60fb7d93ffd2477c7fac106ea60e70fcba0176a61add4f6268ca51080cb85cf4ceb2c23115ce8c32fd3562c369ccfdf6c0c4ae8efb0d4990f714b85dbb1092dfc72af10aec2cf977bfa1518ed589a44724ebc1a96d9e53906
def B174 : Nat := 0x83265c6dd6a8b133bc7fca09ccb01df32856dae720a69c2fa30dae7fde28771f20323f12e75bd3fc69e9c69b7cce2ac4fc7bf82f0e1729a1310083ddf348221ccca0249c6201dd5ce3ede92f02d7cd6e2d4bbaed8d1a22b22c8c855d2581f2e47bdb0999fa3933f43c5ea8e7bba3f3f45d8f67123687aa634099fb96ff99f0b35f4c9ff845d21e882b9133400c16e11f9a737ad999d6953944adb24ae06ebb90f044a5277a33ec88f262b354c9e5a430442174c6eca22052b77878e5ab870d0685fdea15c3a0d20d1872791dc8119d813f92b38051a2124f2923747cd2fec52f6636857db
def S173 : Nat := 0x2b7a
def N173 : Nat := N174 * S173 - 0x2a09c40aadedbd0a8dc337e0f89acde09ab1bd657a5ce93c09d13e6e097679453ec83293154b661dafc1508afb5ce27b8e310b4e164e870b95319db0e5187ba66ed6afa78f2b4fad2acccd3ef94f8a52080d27d47dcfe82ad177a151b64d92990631ea3985c3ab387f474e9a8657cdc7f247999
def B173 : Nat := 0x1f64838dad95cec2301a07e6ddf4f3647b94199c4f8c3e9708ea7c54bbcae0bd075b028db810ba19efd72e9ac9bc0bbe14b544232267279c49eb7814bc677c360b87a7e6fef4862e90f56b4232a0c6d27b0f56f6a152fb6f3542d744dc50dd11d187fd8cf0c0f04a2ceb5fd2828e7a8d361f0aca24a5031950ad3d563e59242de36b2d58eb7f9d090ddb922a04bfa45890a703c3f4db04c6f671424b373fac37960ef9a3c343b27355658a639b2e9b93c98a94c5f5fc0fd08a804d4e68cc96e48c8383f9ca96d4c3b22b91a68e3c77ec156c7f621297cc6ae233ede293a0896c0f4249e6b6622
def S172 : Nat := 0x3e90cbd5fd5a57
def N172 : Nat := N173 * S172 - 0xf759db40562b83fd167145029af138e831279dd13986af0f1e9419418f9f92f3800b4d08ca3ddcbfd82a15948a07f0d13a2d4e13227dbc8635a11b4da5f32a2439932e391f65c5ea084a190169acfb9c12761f87911e8640f302868bc75fd1c6a623b53db48e7ef4e0b52fe2fd0d2e45b1e5fab76f410
def B172 : Nat := 0x7339c27f2565d1f84d8413b6fde64cb1e83824680d20de80133f3ec14565317cff65ab0c717c8d697f70241c18cf78807aeccb3e90a44fa931e1dc6aa2ae1078744d75a6310742a16ccc878bf2262f5af03ed3cba27142592c3149e5b838c9f9d6e7b48ca5e9c64bf5ab655a370d21f49eec0c6c38ca30b40b6ae198bf9d80dc59f09ee92daa091b9aceb112095642393ee6631b197a520a1eea19818bf702e28b362ae9a9dc7af753b5637dc6be498451cb21218fa45f50953d1c9e883edd30d3ed567e46b53b03e4d61e6ec6f6f5ec57ea806a9bf2e128eb6f74b6f61fcff9e0e7a8e1be02aee5cbd9f62a53
def S171 : Nat := 4
def N171 : Nat := N172 * S171 + 0x267e36d727523eac8aa6deca6ea1b3b4a4afa094b467f893da39b3fc5ec1502257c0b48d37f4242b110925886d3502a8a9219a83a3035b41bf38dab7a19d69fdbbcc37d6584bf1da79286e05b38741cb3813109e83f2264f8e4c09b0c85ec667e8feb5d9723547da8bbfb2046a06c3d4669c5b6b8c8ed9
def B171 : Nat := 0x1c109ab6e9106793cfe63451adfdb4062b88889f0ef31005415ad17e6c6780c6b7d5d178ce28cd92fa98b8250b9762c6cfb97dcc6fd67b0745fb517f92df74293857edfa95897a4633ac7ffaf9214e92a6c6ec26f05b55e5b39181eeb6cc90e9d2af23fa1bf1f747a31c97a66beeea99c6584f45d52cfa0986ae67839d6dede547670e9e583967a71dc3ff34ed12e632add92b9745dc02d5a03f03ac25fd3e231ffd62bd3116f85a627a05136642bc4e46c3ec2b0c44e2b47c9e40975c0046bc2afc21b0530837e26aaea4cbac3a1120e21b938e6bd0b84b34f408ca6e695542c48890c78e15a8ceb973627f79a
def N170 : Nat := N171 * 0x2a88cb9b6a004 + 0x4442193c2761bd7c101b0f6d46b89969718a30e09c4ac0b9297e1647cb332a2f6ccd4e7da907946a0a53b04edccba24782e84019d5f469929fb78154aafcf4aaa0cf8a8de79f8122ac860db142b0d1b24b561e550a9756beb2553f30049e38a314da4e4c64b5ad60bb1663b1b2ac671e16eafb109f25646533fd
def A170 : Nat := 0x1b33af5d162fd4bfc1797752cbf66fb9746f8823e5cf2a395e3a88b111675626a22fbf0525e10c46e3b86c6e532172e2488636d087e6eafebbee4bd82d4496cbcc6b991c6305848980859672f9a578801e233fc75a79a5246142407a04e498e30a87ccb9321eeb25e58b006ab12dcf48471d927e8bd777c3ef3cefc9630eead685d2eb47389958037052c3280e30daa256d53b06d3089a17a9be1f61404e02fddedfea8e72315c1276a38297bfdf93e43ff648979fecf33b337ad1971f9d147f47590ae3a99fe25e71fba41d57281dd5bda081523c3f0b9bf83a092c7fbd7af21e426d95b3d5072ae8d3a2eed409210ba3722b6
def Y170 : Nat := 0xfdcceb2a0307643e77bc442439735803a9ae590ebadbec146d525c71f36fa11b1b10b4ed1be6346efd7488e65a7b925c91879aec1480bbf29c5c60c12320dc444d7d4f8897e19766722c1b77b692c0b52f3be3eb06c4f3d6edb8caf4c7cfb429ac9e089ed971d86d7749d6647abbd5f9547309c31219cb707768d2c7e744c0a8c8c9aac62c6b376bafae9255e184a5505165852bbe08edc63c990f632cd75ba904c08d6c0ae504a1f4f2e9120fa5750e0256003266db7452e886d8099ec4e5f3c0a3b5bf107cac53a481edf1551cdd581ec2bd365ab529375d46e970daeba8b67e27bef493dc407be451e8ec01356311246d7d
def S169 : Nat := 0x2f34
def N169 : Nat := N170 * S169 - 0x815cd978795406b4974d0e4b09ca871bc0eda1d3681a0afd7c499b32e354dceb906d413b8a301c8b6ed936b89cc7a72f2b39373722fccbf184a506a576aec78a6ffcfccb8f7c1f9e184dddf4adf6f9dcb0d6b6f2747e03bc0ee38320f37aa5866a5d108668486e620f3fcfc248050d1f2926f2b4c0d705f03de89
def B169 : Nat := 0xce2b7007063f008db2db550386f3f68826cf9e4eaeae9295dccbc3127ad0125764ba873d94804ad2084417a2859d350b262244e3e6278bc2cc6826633f7a460a34706bf9afc81333061052e561e769083d26110ee8bb1ad37cdce7d81c70c7d15f2032a018aee996432cdd79a008bc73bdfee29a15168fbec333b827455b83221959c22920229b3b566187204736c64301205aa0d107f49bb195950eadd96aa58f7ec120c04afdd89c6a518bec2821cab45b2cc90c0d0a59662e10378f52d4768649b511ad3abb237aeec3d93b33991da97b786ec06a5c4b680a9b6417a6db98d96a614f955a2d62bbdb1fe915a05f530e87444f05
def N168 : Nat := N169 * 0x2f5f0 + 0x271df56abdff470c54ea0a13683021ba988b94a8868cadc5ec946d825fd03e827bf8e115a4b4e5e2e884a2721d6b9b7860cf39cb3098cd2ffdc5fd22850ea16c9be79437e71ac581898c7d27b43f93fd6d8333c0e0877f0fbf7991506bdf3ff58d005c587f0ed48197d4a1a996d55b95857ea917bb2c1bfb995fa451
def A168 : Nat := 0x153504890bf1a84b10edf91231bfb1fd75f654b542141815e4574f1b99cf3ee18ef9799b02f5480bbb970958403f86f6c9149e9a511d2dabda5842ff178fe3046dca458b5e5249e232db6318221f41b5ef2d3b5945046cd8fd1cbb678eed9e333e52e3cb6b509a9970b3a4745cf2e71b1e4aa370a980ca73b420fc7c6558df8152ad28509e483585a7da5f0c2d14c39b22660c5f86ec18fd6355065ee1de724a8bcf3d02e8addc5b2c112662a0345a5c16a2392e09158a0946749630323c6102f7bd7ead1949b0e908e0a8545295e9e909fa58489864c3d3ec9ba6c325b1a7c054a531e36b75ef2dda2198571448ae609cccdbe6f55cf0e
def Y168 : Nat := 0x69f8ea6088ebdc8196178a996fbd783d9c9b9747873d7d970f4a0a245835cf28fe9599001249ab0c658fe5872bfde460cc57131b45d60406f5c88c4ae5704d4f0c928b5de53702b501ed159edafd8c8401ce37cee80ee9459e9da4c9bbfb430a3d6739377136cf7446cdf5ae98634cff4d17d2785bb549c70874ece8ca8d69e5f4cb5beab6f33f9bd92e0d3716f0a00b831a3e8c21519e3c1518cf5b69697c055fcf159b3d69149a26266a4891501c2565e86fd00fb171214aa06b22d524003783eac88e8de059dbf84483910d019c6d1752f687e56c14923af4c655f12f529ab7ba8b53907dbf149e114926095e97c4c3055d0eb4efc6
def S167 : Nat := 0x49aa9b
def N167 : Nat := N168 * S167 - 0x1d46fe0fb747094ad61c3fdcfc7635bf94211b1f25030c20edf1781e0c2b7d0b727a0629c76b71581927adc16d2735d092431d61e80cd22a053d926732d01fe4636ad2156052223641768e09611c4c25ea3b453c86082085e9e2c6fbe9ebfa2ee8e599d8a56efd6ad2e948b240c2a057e0a35c726d5a35220b9d5277bfe
def B167 : Nat := 0x756ef40f3030ccc7310ad5ee16ec5edfcbc0a348a0b11ec13062421f4b76fda288d1874d9159ea111224b32ebd800eab4ef41640c26e36d1a22272abb3745f03e8ab2e3390ef5b3f76fbb32f3ee841e1c40d17dc53c5b4113a1918af96ff1812ed6491e40d90f4e424be0c823ece9553ac11ef0e66d94b588bd59c0eeafdacc5ffb36e6f6777cfcf2711e717cb605691e51af3c453885fee560d8c0ef6643e5bc38c6bfa18f5d3b44582ced6cc73206756e7c39727134b8803f2af66386e8460648e2ff1c4599a3aacb9612b1c62857362f25bae598b095ee1ad7851a5fc9bbc3debef1c444acd1a0ec5a1e2b078479af0fdd11db4cd8e4fda68
def S166 : Nat := 0xcd4b25ab11688fdc
def N166 : Nat := N167 * S166 - 0x1cc53cb186cdd4ab082d71101ab837bcf56c02f0d066364f10b96c5d1b7e8d949939e45e551b3eef63510d58ac972297e26daa5ba5033414622e318d12c2d1708022304930882d9c83311d179b2f0e4a7a73708b7ca11a3360e7b9698e6ec91bfb71c5c22088a11b7a9a4fc26918fe97c9dd3c53d4629be37e587bfb33855359df1
def B166 : Nat := 0x999acf4e870a1e0a8e8d62b03b1a79c8b5dfdfd986f568f20fc3d80fb6117ccb4fa2acc2ad32676462b441585c880eca220aa581b1294f06aa87c7ed67d63c51ee9468e8949b1ef988d6e3fa697eb05f6cce627940cba1daef7d5b3faf0fe51b13e37705d21cec1f7b5ed11d6d7e679922e18be185a09fd960bcd48fe1184c524beb651f08665bcce4dad6bb12543b385a482a784f84b7ca89f817de796f7bafefeb5622e24fa78e7241724b6a9f18379d20be576e1caccd4f7c0a18250e9f515558f85647d183f8fa478ad81c7411af7642dc6094eea9ef67d2e0c6a42171e0d3c9e18c45e84efd7b1aaecb22f7673db658604da6be3dbddc3502fba64a40f0b9fc
def N165 : Nat := N166 * 0xf53b + 0x19e02538bec22da06b5d4b8cdc62dc5029560ddf322f139a8909bf0350c89bb989b1f516a451f435c33848018d413527664283b6a381df5e918d39a238763a352216b8a90f9d577143caea198014a125e1acae4a419dea3f8a1ef7f455a029f8458842eb16402a0940787ab27b579af903f5ebc977e3b283061ec3b2af5d508f3e26c
def Y165 : Nat := 0x3672e60f96b91cc8e404cb7ed8dd4c5d4e36e1b176e15843babb100545f7cadf06113912d90c06ddda41c2d775ccc6140045b278a3de2d76794d595b2230bb20fc9bfebe545285307c6e7bf31255ba8b60578aada99467d6de575798fbc897d3dfcb21327fc340c702af9fa5ac47d388aefefa48bfcb9b2da2220eddfc7c5d56a8a5fd183b0879cc4da05624459f718258e8971eb86a6b2c53251bac496155af58d6399cf8ba6f09f3fd223df79b6ce9dfaf3ada3067bc2445cd3283bc0389d44f0dbfc671a097e7fd9b505307a0c89b2e9ee8be2ce4e158bc42cfae2a8c0fd58257e7d8f6bf2f9eb0c271f01455cd0e6b6850fc16fec309fb4ae84711557bcfac144b7b
def N164 : Nat := N165 * 0x3e28694 + 0x2a3cf3a9ff4edf11388721ab4747c9d8f8459fad50709f02a9a21751fb0f3c8f0551df9e134b5c5e1a9ca9094c1a4b298df37fb4855ffc0c14d14ec71ac07284714494b9e57ad8247133b9eaa9f354a341da639801f8dfb686b0b6209a18305c201f4e9a652c40b23c68165991e45aebde5d159bfcfe7bdc3b99548fc5079d6297a0f14d
def A164 : Nat := 0x132c4abda2a21a5a635c6beee59577cf7956c0a20c5c6f2aa115ed16a01afcda5ff5b47f361c1e566dce489168d35c590b3d75f1e7c8d1fe451e82de20ffd7aec852f2821f73de101ce4fc591ac7811d2988933c0cdcd01aa55a00c761d9ee721e16a19d3f00ca37219c7485d83b6eb239e4e62d41665f4abe39eeb514f9ed5006ac548e9a11d8e3c2dfc72abee9a5ca4e5e437fb3cb665bf3963eb273dde282064617c1d48c75e4901c34fa956d6ed2b05b2a4e3ecd2823be058dca23b19ff02ca57c36ceda7e01a94ff13cb8ff8fb109dfc86b185199e443c5d557469c666c78ec5fc3373e086ab106287ad7a971512c13bed231d4b5e3f1fa4074df324459e4ce81e8d955d5d
def Y164 : Nat := 0x18f17a956619216df43256d2890788cc4b752429d86627e31d6c9cd9fe6842ba164b8eb3bf2093920c8b605dc7fb7e5f4bb76a7c8e9674a07672e68ac1ac78dd48efd96ee7e089eebb8f6f19c92157e8ab20518a60b3ce689b2478b5cd826d10459b74a85af199b534a4b6be1a988f90b0217c663c3117f2067142ec7a1552917a0a84479db11266e33a7b51e8883a6d070c363449419b27b0f8fb9fedc70a5dd57939c73b9ef7423f92ed5daeef6268d74447cd1d4e9071691db89e3814faa4af68737ea45f3a6fba02dfd840f522f7a3f2bca5b15b7dcbd59e5fd08abcaede847fcd02c95fbe4a844f88255450f33a5db2ee1284f8156e81f24bbe00a7b50a4ba7ce787369fd5
def S163 : Nat := 0x6d53c47c54ac
def N163 : Nat := N164 * S163 - 0x2148ab88391b6711bea406b6256e3a4b5d9487e8f1f38771752815f7521a559a6f9ccc470dcba5b69edb0ea88ecb039d6577379a008841bb30eb23b4e0b4f779dd0ddfeb66fd9582090312bf57047af532219660a3ed250ad086ba290ad546a6c9b26fe05fa0ebe62fdd625ec1840de6bca6947d5e25bd695dac894f9a17eef29964beb3d864fd
def B163 : Nat := 0x147403be053874b0ee49779f3dae2ea1fc9f309d205cff58fae9090d49a416da7e280708ea2c4d307ec6cdb68c7f8ab4d33c8862209a332e6cea776bd9ae9f4aab6f93c7dabeed4bc0445fb5a0a6011d4136da7e594654859a40b1a4db943e7f1b03ec0e8250730e006753168da663c7af6423e310c52270f7b41cf0d95234c96119d8284e4cc47414bb97d1cbabe5970b46322468a8d03e07c082bd495f8250d03d5debf9a38bbf0ef6cf35b1dc49a850078c764be1811d05327e575093fc221dccb714b0b4ef219e85bc7dc68c088014a50b5900e176cdd8eef6f3b41ea72bb332eb7888d37657797daf2beed738d61524e9062cdcb97732ac3fabc91f4ef3cfbc2e23d38023976d6e83b39de
def N162 : Nat := N163 * 0x5da4 + 0x99980f662f6479efa2accf21fba1430e6dfe95f2120a66dccc84ff7be8d3b43e842ac6c3985ce575c0c9748bf095e29d41f21b9bb58af7dade5a962af80d9be47116663ff2c37544f2045c03b7a822740ce01b69e333724415020d860f25228ec442f88b8b48e445be3eca4d20793d461f0fe3185e9d4321a6788bf2972088abbcec4cc1db3451d
def A162 : Nat := 0x75885f466d564524d4eeba5ca559059bbc3ea18d07157fb9c0a7fa2202cd8731c1bf04e22e2999ee3832c0475e7834549411ca8f139fd94c037193dfaea97aeee4b752eebe369b8eba6c8a3c6000a348a820a41bbcdacc1d356458e379be4dc2fa285c99e8e000731d4e33d74466cd21788331a4b668f2e95c0cf7cbc8a563f2f8f9a2fa553229bfd6136079baeeb46ca0376ddf0f72194be670760d7150475c1e25609d33ae7c46f4591f9c927f021503802709960550d71b9933380e0cb7bd960291db7ecb9524662da6cf2a9f2ea2b7d5222a17029bdaa50b919c8b7e987a039c415dfbf54182756bdfce9ba743b5d6cc7d23289faadcc4317b9a05ed16833c7be7809c2f630f146194fde3a4a8
def Y162 : Nat := 0x2a7add65071e14374659df67f287b7cf11acb552c98ad696b9cd2b4059d98b0a0831e7bc5921d80e56543823a6d47552362e64740f81c008f0ccdf1854b44694c0fdfdeeba085e9566145e266f139cdb66094fca71a6458d6ed1130a58e080fe059485747263a333e1360125a7d3e2e5c4e2ca274ae60244de4aa7fc801cdcf009dd5602702ebf7a8842aeb325819943bda6b3663b10fb1f8868e58542d9db171c599586054481c65de14e120d1940d721ac9d357b42e9a9f2f8b2589825054ad29ea70d23cb10589802073da518a5ace1c71b56186b4bf8bf92abf3fbdb12e9d31e3c3a08374060b7c7b1045b7da6a6c004e534fb1bc6781c87d91da01792409a1e8935d2840caee66caa2e07ff2b
def S161 : Nat := 0x203bb217c
def N161 : Nat := N162 * S161 + 0x1f6298e1dd3a132b0032ea50e4f24021be32872aeca82d634917f85506e6f38c3714aee3686c25131357040605d92c55b5556726cd54a13c1189699ae6288eb176697b1deb05115f3431bfd07c281078b62d7ac39723a9f7310501ac281d31710fbf09945613af9f11f5563731df52e76bcded905c644df87f4906b480e6f569c136f3448e01f3523e93
def B161 : Nat := 0xc81481810ecdf62e17c500c1b402ad6fccff413c803b0a19825a49bd1cf235d660241c3e0cf7dba4ba16cfd3b7e96e4a1237c2bbde7be8a869ec33c9ffd30bf7c84a1a0a5ff39393b2122874100c6e9b142de8bac5c20aa31156ce042a38034a5e0e82b2dff9510522baa874c786f578a92217c7fc8a6904ad37270bf1ebf340e79afc4b5e909ebb05d08a29951712343785c3a0d42703fd8e241abc37e089f86280212a2a90bc83853d664faadf01bf7ea98e6711b8e2d5cc6e5169b555b5c8ff56944b4dd742fea28fc8942797b051010ce6a9308333571efe026c62a6c3348ea5e5c29368314f98bf735a4ea07f1279f742cce294df6e60882f8cc423ec193eda9dca7a629cfded4a130162878dff192ba1
def S160 : Nat := 0xba4493
def N160 : Nat := N161 * S160 + 0x4f094fa0cf1c280d06a4dcd5f83eb46f3b03d38d9b2f241e9e6fa07af206e2fac1cd5df067225d9ef685a09f776453ced1482b95402ed600393119d79ab919e63ad5fbd039d656c3320c001d53238ecbc9984ae232621a2467b3c1663b1aa3de2488253c1043e3a536a3650ee3556f8dffa0529cfa6cbac7596e6fe2be1e84c4c20e4e31f8500e640844c6
def B160 : Nat := 0x4d9ddf63db5916b0637f3e77c648e5faa643323fb07c6e2a05d920cc397e796da507503254ee19ad2b7ccebc52d737ac46f5cc1c6f1ebd4995d3d43bc6d372ad1a4e57c96aa17dfdd1c93282e5e0d80902b2ad01b3ba9791fca2ab13aebea4c57bec584b3442ac9125fc75804788a2a45d93a8d915a9aa9ae8b712bbb3c98753efe1528b35369b6c05738ec78a84aab3d879a99d28e4192c141f51e211266a07fa52732326e2edacdaf5e6461e4cb141f96f122ff5c999d2c4bb59d8958dc1a0a8528a6528f3c2ed6d8db68f13763ff4d68fa7f3392ee2947e0a1ec2fe4383e3c77a138b94a8b02f61818ee7b7acb0ec98adf1c17148f2eb0c450a1c336e880385ad5e0909ac4c1eadb772c2d3e66400727ade65f3f2
def N159 : Nat := N160 * 0x100b7b452ff700 + 0x2beb5c47257192815a7e25bafa7ff341fbcf7535d83c66d799e4fa4218fe23032aeb423335a303fe1d0eb0862788b23f7ec8e7cee61e6a58124e63a0ec64686f9c879e96f3f7fa9d4bf57d6aea384c02462c375f678c3b1a32d9b1608c4408fd9ba41238ff0a72cb8329b0aab987c72a76dc309f1fedc1cefb6faf74d30d803774ffe4a47833b60f3ce2ba8025b71
def A159 : Nat := 0x302e19fdc506fa0aa41c90569511f0bd8679917337809b6cd3a5d817b1f365bd606cd4dfc534fff291c3efa3dddf8079f93b4be6c49aef2b2f668ffe3beb568cf3141a73a2e4c2d4527224217539b6090f5efb81dfcbb64bcddb4e69716d21eea0140b7a8d12035cb1741c7493b5f14d6ea551ce8b6560a46cb7f8e01316115decc2b668a12d4619f7b22ba44516fc1956051c6c1299120c8a405b9cb8c04475cb87f759480aea2bf537e4134f9dd8e67bfb4f90d233b89a3e673d17672303f6a1587e684139ae03caeaccf5e298a5658b7cf5c6b19e1eee2fe844320e5096a4cb6777d73f14e025e7a171d72fd1e7a47a98945bcdec57a3cfd6574ce7fa03d90180ee3c1f33f11757d8fa1b6fcc2adb5d1964929d5804e4207fca943
def Y159 : Nat := 0x729c8b7ace9bdc6cc25cfc9124f4a95cfead2620d56c656f14df09e00316ea51d49880e2bb55addae8c64e0e009607b44d251bb2a6887c9d1333d8716d314e4d4ef207007a7c73e8a8f4951721eb812f90b5d5a36e34742f37bc8ee0bfb98674b3e38e36fb1a8d72e759725882ba0d66dd432e2c353770f58828297d823009a76b240a0282999109c092bad742a812c35b068b5402adacd1089272671f0a63eb9ad9718525ffdaa53838487afef476878c88f22f64181cc4b59c2c878be1820c987ce367cea8c5905f3cf15549e7e46f02f1f3d6ab642f4b2edce1d01d41b2df34202b7bd1e72b64e99581afbdef9cf547eecb120579b087b057a0ecb93a1f062da3eb49cf8039aaef56f2b4884e190b41e916d5a92a57d4ec4e922e3
def S158 : Nat := 4
def N158 : Nat := N159 * S158 + 0xc2f9eb2698ae0fa5948dd77c959a5b5694c9b6228d48c0a41e9adbc464e6e4fbf4c7adfe61fd9e6f6b5425fc3e5e61a042eea66f3f96f6865b2c5153fde9b48316f0a9694a9a2fca9277b2b58d7b045885a4072837c9f29862e238a1682a839085d5d43fe3d7108b588898e0f804e18e5ef043f41f022d8b63d913117c8ed46907190468386f5b1e6e72d553e6b83
def B158 : Nat := 0x1243ae2b11741c27382e71949ec6a33598c179ac7432540ac7cedbb01bd222accd976dc00bd701a5225b318d20502dbba659e9e2d7bb2f38aef287ef10a5df231a3c47bf00dfd7877bcbfe1c041262df34677a41afdf70e15c477dee0cf833bf99284f056c85654871ac86daf6b4fad04d7c32a5b3ddc430a47c63bc0b93e89f66f08b59139e83cdd50d8f19ecf16e3a5f0b370e0d0fb01898987da1b83db68f9fc751452c5dfb30ef722e0a22ecd6e68aadde6fe408cb8a4a61432ba4ebdef480aa8b49776c63a3858cd209b94e03a2614c8cd0645d911507985938a584e255c4c8cc24225748125a1bdbaf3f62fb4a0dbef83a2658d437e806cd67c4496725fe6bf33fd85e7da4bb86c1b40473dafffb1a4fd6332fd10b94c492f6c8
def S157 : Nat := 0xb8050aa
def N157 : Nat := N158 * S157 + 0x25ed3ddf1841c6a74f99ce4be3663b90d83262018e9f896bb29e2e42e89f61b4a72f11a4bc460141a6fdab0554597750dc78f6accf9d09f12c492195fc9a6a66c26dce1427055397b394d832363019518b778736fad64e14107dc5c4f46fb38c93d6ac229c1e03e4ac01181f41089827f739545893dca3c06e58a55155914cc1410fdda3e0cd759df3a143f803cef3b17
def B157 : Nat := 0x133409afab0aef868906b0d50015a250680fd27a81878f9414a3ba1fbc686505455e10af265cb4c99ee82a57752840862210d2129fff2fa78111766c23a55997d274bdc4e5e5e280f894542ea60fb53988ff0655e1e7c3cc660c267fd747f57d0ec15870082164da68ec10140756d1fa5eabb6122bd54bbead30752a9f0b171e0262ecc9f277d67f3969e74fe3b4cae5846019036fa1b97d5d3969b295525e0044f78cae18e2d335d8840b4a8d4557e7472338a32bcdaa1a36ed002c34a85b1adc3de8fcc0b666e827ab464311306b4dddc8c021a1ea20232e6bfb169d6a4db8fec4b1a71b7855e178eeb0a4ac3251343865bd88bd76e4b201a4b363f4dfffa09035da756f4287b231bb641426f3d0740b97e2b7148bc80b3b4b36b5bec733d62
def S156 : Nat := 0x1e257c94
def N156 : Nat := N157 * S156 - 0x49e53ca42004a97e53dcec2ce05cbaad8fcbaa3ce55b229e92c12fbd258a0734483d3de3cc7ab7c95beb988f3b1e2e1baf9256b66055d2a5886aed2bcc85d651735325a70fcd6125c0642b3b8dbefcec0fe07aa6fa7391c04d98f36921e58e7b5739a432c5cb0b1774f19879d031ac9034b657ce02443c293a23e00e69481b2f4679f7810cc5884b4c40d9bb587d6c2f955
def B156 : Nat := 0x190825b9dbc0123362333b4602c477c22c609ddd9c6d7e1be8c60152cc2081f54e33bd41f997f6c068c30e83d5b0bd29e29083c3e8e1d5c54ed181e59ca73a6314ffbe7de343f3d3de8d7aac6a691c09270ee5d97177f1657bc086110193ed43ca5f15d6e8fff8b5f9e8165eff26e434fbfe1f3f02b5296ad9558f4a014049f6d6993172e0f0c1ed5c614180db4ce2bb00a627558a97bcf04a47b58505d88774a3cd1dad960d0b40bbb86de1c1e296927f3a743361d9748bd285bc57a8475819dc70e073b60d2662bcef23dfce6463f6b8b5631d7378c0a9808e69857b43b1b3e40b57f4fa7b2097b259845fb5a2f146655be531971a5a02a10bb432ea5afcdfa3543e1d33dd6085e990e676873eb4ea634be920394fd13f1ff5591eeff543947f43ac31
def S155 : Nat := 0xb590
def N155 : Nat := N156 * S155 + 0xa09290d758e1f8e0359a4ae4e0bc2f070f203f9845c1d8e6dd7477c9e0db6c02910305a3d6dd182c9e19e67c69f4d4876af159e902db5c417110749eba9972bbbefd9d280a97193eae4025896c56d8d55eb4e877292811e0f70752e35baeeeeba09376897b8461cdc145bc17fc968b7800876e523a957ee17c96a2f0b221f7cd2e2f27532d040129f36fd768947c53ff6a76e5
def B155 : Nat := 0x1af9dcb053e152f120083fa88d3c94f5ff6de6f67db5adca9f442026f96ade496ddff287ebf8557eece0818b0d063412aefd82ba39ed23bf2483a03318bc054125f73c0b8a5ad3243f1627d6a6a598208970682d4c5d2f4cb9eae89677e31e6617416f060a8d4f132d322941329bfbfb676d0f8289cd97afd15adc7df9772534f16798081fbfb059101f89d21448584c53cc76e419986d35284f75546395ba3187f146d1853842da937dca87f56ca6ef30deb46dcc8e154c7597e6e7d54609f581e8159bd8d11b7fba2c14e512ce33339cbac99a2fa1f0e6040623f062078197f42c1790f9844340b412bed1555d3b1d815ba47122a00bae4dfe9a8f352dc76ffc1463eecd9c494e0c86b2c1abfbb067f4bad05a2a88e13c9cca516ae6f4bb7a5ab5e88d48aa
def N154 : Nat := N155 * 0x3114 + 0x2229ca1a34f681757ed98fa584827dd77a00b471dff4bdece59fd8cb267961eeddaf271e66112e58a58cc799a60c9eb8ff098011a53b3833e8d574c42c36f1cca39c062fa603e261385929dc7d1448ed4e25822b30455c2434e6d332f775aeaf0ae1537bf3558e695aa15e2cff6ba5b8ea89b33695fc2c5d10d0851dc01e12db14a3c6a3fc5ae772abe725e05e5fea6cd14821f5
def A154 : Nat := 0x38971c9889b94c006e6fe038b2ee8de04d5fe2de884b1f54f70ec457dc841bb5fae5d6701cf9cb878da1b2b65bfa7f18f6a873dcc156dd9ba7dc1785ca208550fd21ee76776d1b7723d1658737944bfb54c1e1ea0ebf1b5363c25b2a22812dc3d09d79a8423c5f9941b92b7a764e34f89b07238d91e2e41e34635b9d90d229f16800b622e31f1c56f38e77169d701416a5ccffb14af5de0b54acb5691b58890f2e9a926b7020a32697ee09efee2b978c34cc1d11f266187c9de9741e6fd28c3424260aee381ac05d2b897904b995756058364aeddb6edbd156750d56f8c344bfd799245a7ef76eb5cad9a8822a6f60c9aa826cab910f9bf312f0289bf362469f37e36f30cd59310a7a34d4c4773a69c95e56cf45711bb55ea876c864c11f0eb390cf90a1bf883be
def Y154 : Nat := 0x431b1c0bef6aa65db724bcff5564e66f047adde1d37ca6d5892937677a69341ba6473ee15757600a2160de27c1e45fc01f6f306367f589205b90937b6f3c47f6bdfe3c32753054cd39ba745c98e1ad4f136bbfa73734bf0949b3874ab57e6bce22aad8ba977a0bfcc03225b17231339c151d6bc6a631cf54d3002d8fd355749d278439df8cf30eaf4b727c38c25658acfd7ed71200bc4edf0e72cf61a345cad0046b8321500a7f629eb8efc63a21be37851d53ca882687bd06f162c75adb18ea768f71830116e5615c0a7df1c459d1a1233c354010800b3335a9fc5e66cdd2496b14948c111d09882e72b884e78a29ea872ae58ec929b0c61ddccf32f1a31cd2cf755817fba36b7d47716abf36dbfd63923e1a118aaabff584261d0509553d07e67fd22b68e8778
def S153 : Nat := 0xe12f80d
def N153 : Nat := N154 * S153 + 0x14e2f9bb7823d92e4bba50512ea3edce9e7d24564383b6b9512eea2591c4fb1af10e7cfb73a64010ce07287020fbacaea4f7bd5923990679498f82f4823d6a231be1e2c11546e63fc68db3e1d598f2f24d41647928a1d135c6f3cb7b533f5dc8ecbdac14f512cc44945f53e0ca26c97475c36231f43a3ba4cbc99be314587161d5c77ed99af5f8eac24daf8291bc769bd83e868d247e
def B153 : Nat := 0x36ce2f4972e2f73305787a38fefb2079d09a405d7b6452873d97391557093b4271e8a74fa280e1604fa4565bd5e3befb6aacaceb8d3860d32b3b52441767f9e7678d803c35c9da9c62f52cc1564b0644b14c63665e20d7236316cf5251866cb40987ac635fe887e629fc44033a823fbd6841e2189ac499e255e0a53b402c0736a6ac6d20a50127db7f7f4e1469de5597a0bd7ea09f95e7ea83a8a96605d5586a35e54855a9d47a00bed8a4257c2aabc39d7b43965e3ad13ee0dbbc326aa9181989df0a92a94f247705e40d0baf3f7fa171dd8b383082331e955e3693923245f3055c0416f65d543f3ec4381ee58d8a6684d4806ef18d0a7447801efd9276e47f19deacc7347eada58aaa0693a5a5e5f6ed4b3e77ba7c75c71ff91ac355565ccb7f753c7fffd2a7bc0c9ca6
def N152 : Nat := N153 * 0x6e8a9100 - 0xcc8776996ab62564a35f61097feab7e812650838d885d497d7974eb2e23b488895194f2c417c7af9c81e313c08c7c9ff5517a4739eac41417f80983c61b7ad44e428214df41dc00faa0bd569a33a1ea0d1c3e9b279be0ccf0f91eb9b26482d349b3f00a070886490fa857274250512fca57085cf444411a921fae8f829f254d9a31d207792006be0a4c1db38c6fc8a586badff301986fdf
def A152 : Nat := 0x3190e7c971dc128b4274afb3a149cf7867f2c8e729d29ae3eccfb7e509a74b8817195df7c6d0b7172b52df57ea8e1e401fe79e908b3425a15ca8b5fdbb2b508dd4cb99b9b6796194622e847975699c0fdedd5203b0c8468624c1a843828ff3e7de6df33e08aa5e5cee6c6da7ded0a80a5a2d564d3bf254aa7d950c2bedc43b871dc95d4c854fdbc588c1e8fb433884eee6cc0f266312bfee0d6380465a9bac419b1d406831b19cc3ae3fc102a599c139c8026d3517573f9ec668dd1c2e851455a244b137071227794a1f83d446eefeb54cc793d186b108cab6d0a9a5655dbe2f4992ab4149f8d52fdc790383aa122e18e44503df9b65684a5627a2c6c0df4f8872c6d844877dc6ea0469269760a982c5cc1f41eb5afd9ee66b7dbf3cec5bff5e79012afa175a4dd7c813b70b9121a
def Y152 : Nat := 0x2c9eff4e455479af86920a9a0e8c5304dcf0d2c9d36fe2f2312a508c118e6d9a89e821f8c783828fcd495e0bb52dafaee3b46ef944569b36987fdc521f46c715946f7c2aa9e0c05f3943051264dfeac3a647eee610aef40bfb71ac6af3c69d7b3b949e124521113d8b7a52c60e934126dc7caf00f91f822bf757f6d222921be0f9b7d901cf488ba40575d1418d00cd52b0c3ea3cef8ee17eff197d32baab7f6071a355903cb43ace949a03bc652c399441600010ec87d6156092099d6f3d91ba298249b3facbcf86d12f114708af7db8f44a16b9bab50b7d70c55f69bdfd3670d9b45f4d353a1b96385470ee24886cc325aa12c1bd03ab74911792e268318ddcd144d359b979da01cfd004389af6f614456cf4bfa234eb4a54ee0762e1faf57e8c1a05cc20946dbe0d318c11e8679e
def S151 : Nat := 0xd311081
def N151 : Nat := N152 * S151 - 0x3227d6e3e8f433c80b2467302b9109ce311d1db141a719fdeaf16abc00e4a03e82edcd88e99269fdde0900ff55bd8a7946d75045ae2280773a5da3481abe8a19698d03148728039be7339ec04a24d702be975c877bd593c3298e13164da81d240bbe7dde096c93a2ebcffa7b6f11dddda1065a48b4994ff42b954a5429c3de25d6a4e0b5d78571c0801d63a341644cd038ed8c76cca1e08820e
def B151 : Nat := 0x26b1518fb9de635f98582becb2cfe5d5ade49c91dc202af1655b4fae54df82438f1d2d92b2ebeb0ed561ced51f297ec4972fa4a9aedae42e431f1056a2e554c5efc08765820b92a0539dc118003ddc0e36049e06d8bcbe1137aa25d9610a964a3cb8a82e9dd23b4fc32b59de0647657ef36b1e7632565aa25030e531badc5928a0f0d783cc79084b7720795d49e245824227a4b8b09be17d61289783944c55408b10d7e0b2f244f90e330524c30c6af32840cc2964201e2aed9497760d5969361fe9e70e1dc99c41ba1efa6ae8948ae1e3e2992e22c5b2a227a4286425dd2a365e08b538e3a42295b3ad577b00b0d47f4fff8107a8d2045eced143d47e0b567e604dc947580b276e6a56562b6eefc3f1c02a02822b0340937e29b2532bf4944a1e318fa19fc814b8f6c25d38a6082ef85c858
def N150 : Nat := N151 * 0x2224d6b74bf5f5a + 0x418ab0795099d6569258f8ce58cdc8f64f413ea93e364aae4a84d2f01f2481f071e3086911edda9e873a90bfe450e5eb7e41b26a17f21126b65f41aaf7d739e353a6bdbf8ca22622b3bc16c36b195e8e64f036e1b3598bab403d21b427e2f53ce6c58bb531c4427c8b68f8938d0493097562a5057daddcdcc096445bb8d9df2a9c32cd02cba5a3a19f299ce71a61d725fda56cbd4c739af45e7c4ded5b
def A150 : Nat := 0x328074728c22da1455502644bb9650fdcf67b30e41c9008dd1426cd5a0a9a31a77a498fc62fcb2a073376e57df11d137bab98d399deedf4f720209e5eafbd3b873e66d9343c9b68993f7854c0db385e67b8a49e41ade08d5111fd3a17417d3a656107450e3e72ba5faed7f6e69ef3a7b4541680aff02ef95a32661492f03199c8fa5829b67251fb5d81cd7b25ee40b694c00cc1b8e982a3b51896b46006e50b1e3659acf8eac95bde9e1b852bad085a52ec2e3bd2f8aff3ceee361925c1ffb709d9221cbc14a35b2a571a5cf052448cbc059f2b9ce4cbda90e1da6accb252b6ac7b46338b2832189f37591570a3523de07247e84b83e52349621698b61743cf83c79bbcc1a1536c7247c314065a36d43c05b867cd626bfe349cc761e9410b0b0e91747b85de563d3cde31ee321b706a0b43984e6cd52e884532
def Y150 : Nat := 0x2d3f6e5d49b2bc4aebbb187c0ed365f4a733b753a82c974f0cc3d048c3eb29e4368637a4bbc2f81c752c8752b8f6c9c24e53724be1075f365fb10e805fd71c3982d53b61dc0ec5c864160871415a04f417144cd2722312163798f04fa63a5484debb10dc7f422c93395c0729677ede1b01dff4539fc7d6a26be7c7fdbf3e7845acc711058749e48215bc1c164c707a981dd8c014072581fb0419f314848532bea1d92ff7bf4e85e9742c992237b7172a85361854a2867646978abaff4a198040133250b3f2e80c856283c1e68872102ca6dbd30cdcef34d49ec8e545a8383dada0c92b4e60964a5f8a775a57b924d2a447bb327af6257e8790c68142ef6c9758e87f7e211301b386b2e3be08b99cb8ef93ff548ecb6964ccabf76e30543c82513dafd22d18dbf88382bb2544111d5b5e965d9646f7d4a2ee498
def S149 : Nat := 0xc1312aa190
def N149 : Nat := N150 * S149 + 0x2ac62462c70ae6ec05626f1bbcc8ad291c5181fff80eb0cde7f108a836734c5000773da9c7473192cbb2b2b189737fe9e0434d583f4a3b0147042dff58684534e74d9201f9f706c5e69c209d520c5494d67575d80157dcb7658acf899bcf26f9966a305c8eb7bc2478e5375b6fa01b483bdce4d552446c38f1720fbf06df79c414c2eaa227c4c31c9c3e3b9c2c20ee05f3913ba78d0de406898fa047b20586d
def B149 : Nat := 0x1484fe409bbb18e25d6cd3bd0e02435fe5e9fa9f1d14c45f941f3edb7983b3856f722690ffee46a99c6aeae3d9926fa3f5f38a13b599a80b071a509682a8f40ab856556e175debe3d10c404570089b56160f21636a4fa5f0a935981a52c5ca2798eb6345b48eb933db54a37b9e9e22dbb16ae289432fcf29ddda4eed73bfb0ca87496bbb97a5772d96166e22622a820b05e311490c54eda71a4f41d5898ac393788583625a81632606914a13f2bba334a9788cbea93c81c2665f4d9f40badf9db5bdeb340e9fe2df3d432153f66fe7f6a17753fb13353a7d63287cb139a4524b0f9e8c657a28eba5ec9b9cd3841adb0ecd4291da310c99dec30e4ff189fccf471e3c2ec5578df9700352a1c31d5954805ce58f76a714de1a8a79785b1ab7f298510e8fa441b61ab8b609d02b8d30096ee53d62fc6d53fdea4b8125229e0ad
def S148 : Nat := 0x100655ff38
def N148 : Nat := N149 * S148 + 0x39b05c1d1454402d7e2d8c5b1e95df7fad9aaf11e83bc600f0fd73da44245c0c6b01d8429f8a5501d0b8087f9655528eaa4aded3059eb2e28a987eac97e9d223dc0edc020f45b0eeefc4460a6b5e57feeb4963257b8ff46ac6da77b24b7d10a9c00e2594a42ee1243d596f3e292d7e96e3a13a8a926179e3fa78beeb3fc92dd3dfbca9aa06da43dc6e06536c1dc000669d20be325fa08410467c738f243a4ba8a3d
def B148 : Nat := 0x4059f7491dec7fa9bccd89bba4f7d75496b9224f7f8c90de839b5778f981ff9877708b4609ba03f776b8e7b45705b32c7390834e1b081950039624d2d25aaf1ade3afe2f80f1ff85e226755b6e9aad5c32676ec5a6e689c264dc0dfc0428b7e340974f69e30ce0f3c49a683fe7d5a67dc5a2c1ba25f91896543aee77e79a8dd41e902220e392b0a54fea7ae7b879a5987b12031a90a870ed366df9fe2f9808b83fa423cd9cfbe772feebe179a03b70212b4a4ae428218626c89659b2746e8c7eb214e26f794a90abebaa2708ee118aa2a5e24a9cd99299d5a900f78dd164aac099b870a24fae442558f864e0ebc98b3b0b0801859c855dca6b1abc169258c4050c68c8e845f32bf71c87345f954940bac3fe637c0c30e353372ef56d585a462f294664f509694a5e5aef11845045bb468d1c2e64c77348f0728fe35db74046404ec02d
def S147 : Nat := 4
def N147 : Nat := N148 * S147 - 0x14db7e5aaee3ffda89b38d569bb46a1523b6daa2670ab8c7febc40f8488a59bb6c1b89eeb2bcd8b0a8b65c048ac434d63d89fd1863774515c5bf7bdfb644fd54579e1365dd4a026a558c38fbe079640353c2a9c5817ec6b39348aafd5f814338eb1657d5cd3c5fa0799b042e7b3efe69e568f0ded839f40c80025595fa5383067376cfe142d52d7a984d3db2589d79f38a3f709e974589d4edf586f34222df66fc55
def B147 : Nat := 0x8f57ff4f8bd5d826be908169790b5bc2a6f8def3ec2ca4c69d2af85559d7cd41dfc2b4897b9e9d59c21656fb46ecaf82a7433a060e62e74c12455c5440f08d7c6d2b004f1fcb2677739e056ed5673c28f26efa5d3d90f89d07a4047ca9fe96655ca550e0c55e6bfaf5c4185ff3a4b6cef8b43f82383f806558242b83aafdc823d5453c360d8baddbee95baf445d48fb2c967850567dfbc5019738708488087251e68ecddc7420005206f404979934f2a8d323dd42dd73640d9b43ea7a1468e447f3966b4bc3320c031ba74b0b15acc8907706b51276cc8e23c95f7d9e944b134bc8d291345f1aa63a0b221607550fb06368be79003787f5054088c37526c5a726e0574b038d765d89029fe2c6c8e326d26c66b2a5a8c282966df8efe3c24dc5e47bcd01113f171f143f7f3563d666e7baedcb3b843ff9e251673d6783cf6b32d13adb4
def S146 : Nat := 0x17d488
def N146 : Nat := N147 * S146 - 0x7c997ec1d95cf37ea99809512e95c10bd133de668990519e4795287df819ddbeaca13c21fe74201437eb19d115ef14625032af5b5460d0e2b23f82474422bf992c6b3c6f3e0a013bea7a4cb4ed2f383d0ab6fa145b53e411304b81a2c75ed4876e606b44e6f7fc5fde3a38791664f4a259e1d544276a6526dc76a805cb5a99695d48b8276119248b99ef7021af551cc813c98445f675d0aa01a717127d66c68413e949
def B146 : Nat := 0x6f072cd79091bd14f3df85b68d0ea84e869814f94b2cef4a2efed18ed3b0962331599b4793d9b57868f6da434c496bc0a2e127ff60ce333dcce0bf103eb01198988e0232416659251f9a397dc31fe108886e5faac577af8e62f58ed652396c8c9319627513328d8ebe000f5bf715568afd4295c14594577a9f699dea1d2cbfa2b8dc5ca71f046bc4ebea237ed1f36ce5523da888955d3354c5009f4770b6abd4a1449a2ffdba6393f55634b9c34d5293152ba94f822305a1a2f42c76859e43dce6a9c31fba58d3a1a9cc673ca9ad8d1e992de38731aa1a0ceb5f80154ee0fec7aa654715fa884f4590ef97607639de704c31eedb11c88aa5e26c38f20bf5852b8637440d230176647a3149a2ee2d597aed0c539f160e986afc12a1847927974ad0ab778a987fa4d2db629c5d984edb680e01ae0d048efe64323e53374490c463ced492655f6
def S145 : Nat := 0x40a385b
def N145 : Nat := N146 * S145 - 0x140fd19d506544c1b99ec985ee379b902397dfea685ff8373c4d503598720fa51067cccdcf5b8650f04358eea55773457152b0f251d1c4f7ccf17ca6973fbd094bea4d37788b7c2040bec68a2ff18d0b1471b5b033ad801b70ca292357082761455dfc25af854feb65210f8d46d84722e35118b47362e796531bca62825e8494fc64f1539cc187327b28c4b7b33153009bdbe9be22bc8210f4dd4795d24a7fa697e7361f4e
def B145 : Nat := 0x5343899a5130fcad018769dd2b86f5501a2c553e57fc40746e68feddb5cb1449152a0328540da8402f09730b78818498024512e854a60ebd897fbbf300c4195728dc1625a0cb29667e82f6accd6689deceeac4715e331c14a4d7cccb184463e1f87a0ae296a0c81483d0b9d22e76a1084b91de55720d078aabfa465df0bffdb646a853fec42f20e8176780a4c34c0aa0cca6de73b5ffccf0468ca84815ee24c3c646e6f2d2b33e7f92a61614a42e3417054e73cdd32d1961f36f467a3259364da18a624a3c92ffee830053e16cb0f967e39f4d668ed838c8be39b9cab4772b03d5b800a4ca48f01c3907df374b53336c72a0aa34da6f1ed7ab1b22393914a517136bc364e238bf0a37402dddb495fa9aba87e66f6efb04772c08b360603abb5ff19c616870a7b6eec87be552ad907ee42028849f21bb63c12e12af0002911df96a6f6014455f94613a
def N144 : Nat := N145 * 0x484ca6edf344d0 - 0x98e2c16f84c8b9932a506c904625a1cb532d0ebc07b64ff993870fa85566f3104a1666626572d06dbe61dde0545843fbf9a497c896162ffb1b89e9aa30b228b86a3447d6197396dc7e514731a91cb7d7ed6f6b221ce7dfde7014d287a8418065da92610526bc1cbe657797d95142e8d2a07d9b6c5e0af5922e6a35bb94f2b593fad535270ba84bc9b329588ed35944bb621162db5045ec39421f2d3dca0f1c02d56ae7034dca95cf
def A144 : Nat := 0x168e2a090e1eae4db11f8b663adb315a99d6c72b616e39d44975c9793c0f7f71a80c4c8d59e342cf516df7db2320a89bd69d1694d02ddd74c43dd45cb589e60c23e658077e12552a0df0577f691f2bced6fae032175b622a3cbd00cc9ec97658dbe28c3e7d579594ec61850de5137748c0dd182d3101af4d75e5b5fa9b9d25b7448dfd475ec7c37dbdd76a0759aa908e659b34f19b9e85e32a5e0527299567c84f1d00ecf694124eaff3dce45465ff38893197a647db78c48aa8e1be77db04de8892a47085a15142e5fd1e2ee103e15baa364bd2510bae7719a2a808ffa02bd985121b7f029f3dfeef3034683d2420b6ed4327b8ce5b36adf155c96da8df0b2f83254ae08609732b6753d483e68640383bf8703d091eee5133cd3a81837fd2cd017fef1cc996737b0b1a2ff976bb343682c650d271f18d9cf200f700dd2445321d1d10d2a1e257e564ae08dd5ce184f5
def Y144 : Nat := 0xbcda545d9d1dd068379183dc1afc2e90ff2914f322e384094dc61b6baa53a243ccbe750997a1dfb97d73782c2f0bc4d6965c2b6c4c71e7d01edbe93fcbe28ae043ba590c871595f9df1e74d64c465e45b6b0a4754ea7ae140295d6c156edfa5d5096431c70760d4a2a6181674d0cffb90aee093c869da8e5c08893c8e7ab842a92ec0939656db6ea1653cb3ff10ed2a97f2caf47a6e34685ea65039c217cbd545bf5c5cf193f74d04d19f6429d51484f48d2f20cd899273b34c3313f30677e681aef779302ee4235b88ac708feba47202a30954c36e5aeecce9a925f94d693464bfe1bbe0b276ac3a1e15454cc6a1c529ca85d8eddbf322896d5603193035c7c6f12a1eb48c27fb68bc3454e2e391c418602fe88007ae3035e2b5e54d222b790b2d4f0616b06131696eac822a66d04143a30c662cddd8e818d955f38abd553220599b1777e9cc94396accb02fd1ca96
def S143 : Nat := 0x3e4
def N143 : Nat := N144 * S143 + 0x3cec1d0c70cf7dcb0f82008883276f0b41d17e7650f1b5afb105a96e9fc8080826320864f2ab1ece2e7478fa0761699e0040af962d6199cf0b8ebab04f62b655ba9491e438908278da9a1311dde43e465b3de6b7fb6c2b99489e8749c1d37eff0e7e381f28c16a36c1f7ad32d58d66baf80d9c8c3048aaf121d3ee87bd3d2df82fec0c208128f5ee0a05a3ae08a0fa881f7dde482b889731402cbdda78433e030ee74c2cb5f21995f
def B143 : Nat := 0x14acf47b7e915e72ea374df5aaca5a185b320ea5e834c1ec06d795e357d91c610e5b8d50985a021b9a0245d5bd8a20fd13460bb87e4e9de3f914a598226b76e0627002e13e9ef6cd817039c4c0e52cde233af3b8b34b15b569c358990bc2dc5ab14f4c12bdb12fe74d54a6b5317f3a8f150c2539cf965d386b6a1883fbd5ab7adcd4c9dcf07497454823648b7640c81156c1579ed02a9294d42b9a19072c249e3a5b4043edf6713286fc9d0a2e2669df48fd638318896f4323b50d786a4840bd6362ad27f747ea85d2e87346603cdbbade89a06a029aad8be569dc8586ae8fa40d3a274df50c46837638a78d78e71e7fa05f1e236b861fc1f88d5cd1f1672be700253506f9ccda1d04c750a62a89400c9c1530089b0b4544fd2db9cc862b2d764cfb732c3a75064d4b3cf234e9df308efdd77ba30526a96ccb0ac09e16aab0596e3ce364eeb5864c696ed295b7ba8d3fc2
def N142 : Nat := N143 * 0xaac + 0x445f897f13f4e0a4448043c69273877e07fd28286e6a50ca2843a44a479fe38d918f966bc6e2e6b028859955715847537179661b562212497b8a06f70f1c15074212182351ff6b1ec4616fa3712fc6b0f6ed5c3369fe6df246d9dab8711fc0c2bcca933a291b584ffedfd4521cb68710dc3abbc5e446f40db86e565c78e49f3f20d4bbcbe05c9712ed1a15a23020dd76c2830b6b4faa0459c5ee3e7eb008559630f39f35d8f6648f4a5
def A142 : Nat := 0x2acf03e7ac0a04a6e520c30e2f2b5be530882c7b77b30032d8efb67b40d43517e946b392489dd66978999a5281e5df991b2a4525c30f49cf0837e2d63e7fac29897e08d20ceba497ca89074a226e555260364e7a9dac3e8a18c0c28480eb33234b1ef0738c89a9c71442899c78f0f96aac747645d3a1128f735e4e79e8f460b42b785beb2458faa0c5467d11c10f9521cb81fae4fa3a01811e41134d7df068af4a6a1de47ac5490ed3ce6640feb25d72811ea89bca529e988d845dbe75b0fb5e703f91956285e8424bd20802fd6586840a25909033de2b9a3cf727a6089d9dde80fc14faacc4b8e90a469abc7dd6dd47f7d174578fb47a32e1d27f21a71a8996cd3ef81745aa7d74f71f6eb5686f8b03659c45c0ebb6d29d7418d7b2d7733d2959de885b47418401b94d31a1b3ac66a421902ad1a8b313245039cb6f46c70ef7bd30bc6a9bc216eb7b1db7f9c937ca6156d4e
def Y142 : Nat := 0x364f116adc77df515e8957b3fca779a514f0f6b59bfb19e992ab64d48f2525b8502b0e29f1d3df2ec46a069113800dc1b4006d1d7c646c76296bd4e76008aa531b08b194c0f8d04b2b0d7bb47a9900313998dcd500a4c3e5173d0528d19b1113be3cbed2b50a396f57f21bc9355b0b23debf264e9c090705edc9e2bfd41553dc004986aa157ae8cf479784938bd2459d96d172d8cab9530ff8dcd5764bdb3a9eeed5cc5627a060d4de3b46d1553e50a9644a229dfd9f56c5453560359d37f7261e1a89c5c5aed2680c5f130cf69bac11c0d3b628f36e1bcb07414e6768ad3206a6a3fff1225065557c0fa85e9325f68e468b0b3e16a2f1b3771559af900a4b57ad9e0fd3c7dddc55a3827df817b2ca1045d046606d09e4617d0066a0b16bd8c600217e39e8aae8a0f6d02c9aad5b3b6d1c09cd07fe17f1c6a2ea1e564aad43fff636299964407043afdbd90eee850850af496
def S141 : Nat := 0x11541f2b
def N141 : Nat := N142 * S141 + 0x1168357ddcdeb2701ead41ed92e0e316afaba771e97fd8505ecfb11f725da5f6072e4d1893da5c126927fad2966af181cf7e0190c30934ac80ddf52fec83877f8dfd5e6ed23690874681499ff215b146850cefefdcf26b1143ecef7ca382b6b84f934a219f9311819f50098f53d1461d47941b2e017267b8d8772d5c106acf5dd94ddd5f0a9109ff1850fdba602474f69215d59d9ccb9558d7c4dcd1e079a7988577839d357e185a59b550a
def B141 : Nat := 0x41e7de141e294f437bc01846959a3962b79aff5bb929dbd85c66e55179483bbc41ac9c3263ddbf35a51724554e7865ea4aebc39061f9f712a9d73bbe553712845ffd264f71938cb65d4b7a7037533cb88d2bc769cffd33d4968832c9cc234283710fab81392db2d4b66ff673bb56ec5473944c3f6e1c31b0a220563043267a3c1cc14040d149b28f4f168b9449ee15bd8f96605c2f3c32ec6c2cd7b685a1c69403909404b499a5b76a86cfda594e568970d3dc9c62965af8fb11628272a403cba472e26a810385e2f00aa653049413364572e8ab200b3e9988a347801d4199e2a32ba0c4e40bf2c25fdbbb169cf044a4c5a1155fe8c198ddfc7a5e08a8547dba100ef25916259047368231e2333be10d809ac9b44a6365c2f8e5bbe223f1c31212730b575cafc3a519c0beb80f24a9059651c2776574d8b625002a675be74df66fb55faa6093b5d726cdec741538723542bbecd7f87
def N140 : Nat := N141 * 0x2c51f + 0x4efcf5115a5d844c0842bbb1240d6f1c92f759d3435b313b5535ee9c7be2b6310cce0333801dcbf8b1a1dae65f6a9ea76d7ea46371f4fd234636f3d8302c537a4dede2cb029d55f6de2df5b46511a0fc9a9fedee3573f73840621407ef6ff1e9096eedb02ab115891a512ce4229f66a35b47c22ca5b8a29b27fca63ddcd23ead823bab964758dbff0ca283fe6cdff960ef5d84ff926793882e50d0d28306971dd25b7d879575cebb200f1116
def A140 : Nat := 0x7837524c2d7c883dae5e83f4d4f15c03429405361e6c5e985b16faa7cfd4b4edfa4e56d3d1bea856620a32ee37fe8e262ddb63f779552ded2ae44a92507c2765a85f13cf163b7a0402cc3d3e3487f35103a29d000f16063b623ea4c5d2ddc5ae8279cf8ed6a505d4a8de27fa09bda508163acb52bf9e18537fc5875b6384d8f29c450bed3a21d45fa8c08dc82285ba4efe6ee39e6fdcddf792e65e67f2ecce0a0f7f7fcd3710fc7fbe9aae3824889b4bf54414ecd7e61757f5dbc769e6c1101a890d4b7ced4c7f4428893532ba1e82ea54f44bc6b49dcec5e9744d4c4190e9ff157d7c13d6d34d244cc24b656e10fffd50db10e18d5dd5b9adb32b990a26bb33b9038479f30794740ac7f3ad63d9c89ab91eebaebb16b02c4ea0aa3d7099ed49d6c9470c2c348177266fcbbf61de1838853d2d85b0180f3098b2ba8a5ec5c11fb229a60a9474463003f77baf5a63e86f52d83e4c7d430e82
def Y140 : Nat := 0x6fecb521e420d052a8e7914605f6552397f35854434ea63e8376e4c6e3de130c50a222e191e36d11995689923e1dc1ef403e50605eeb0567d419ac3be29e1342959324c46c9782a099dd173cbac2fa8aa273cccaf7a4770ecb8ff5f94c47e3fd74230ae34d537287c7ef507d992020e242ab303587f96721f22688245d26a4350f57c7eedb1545e398562211753a946ea64890b143362fca3ffa8a03aa3ad4cf36d035b8fb803592501c884ef6d5872521f608ac84cd4ca49d3c35d519ff7b8318d96cc2e64f356f34ccb276d7eaa7fa08125b255ad8ae81be4693d39091e82b83c7cd018f3e71195b619180e288942644653477e29075b5279ef9ab5ded688f9fa0b6d395aef95adf96e44638d9243ba8408c236970d99f27e09124a1977f7c014b1f63d3c55e28b82ef550abd456bfeaa91469bca2435aed7c35fd069db36a0f2d7d360648a29d8894ee3947171805dba5efc499fa776b
def S139 : Nat := 0x306d3063
def N139 : Nat := N140 * S139 - 0xc65a3e3c2c4250f9ce9e477f6e23467337e266a64280564c2c072ba0882e421a7982c7f2ffb098dbbb16c3934bdf09d01d7f44dcf4159d237c1fcb412d8ab85a523b08bf98decb83ba5ba2e1c6b7f2ad4c73326b47ff4a61e7000004e513a8efc3dec27e062ece855333e47d62052218918ba65e9290cef68f4a5055cab082fefe47c277feece8571d2f1014c904ba84601f397f7f63ce555abd22ef4381f0df8b60a114ddd78f2a36574ef722ec
def B139 : Nat := 0x1eae512591fbee64fc6ae1f5072af572d75886a3a6e517f11f00d59a44dd3c9624d87efcf8ac0c2f11c316665167021a0c2e8b9d507e46483a7e8814c2df6dcdab8c046812626cf4750afd3065132d640e3c7e38164c8f1b351020017a0ba04ce10dcf55829e113cd298387438510c6705a05fa61aeff4614023d470fb211561b52dac97340f66d05dcd8658cf0c6a7855b70fc21b3826aee7fe103910b018146f06d1834806a69f9296eed747145ab41ac81bd15bd376f136574c17eb2de91886883ce4856bb5c2bf8ba98882aafa6d2eed10c8f05b805176256089ba6f823965dce3fc325a02a4b5f14537e2232da266bdf9682c1320efb2733763729f65c68c9767d09ae2a0e4668d19ca3472201df053876873a97daf322160310dca7a3935a916ba973f54d2f2556c383f91cad3abfb83c97f55b7734a642f8fde961b735e3d6ccd0cbb50fc6975dd7a6254e6aa49e316aa30c2b74829ee850a
def S138 : Nat := 0x1562ec3519f6b
def N138 : Nat := N139 * S138 - 0x104e70611f457ee36af790f38e352d89916d070341a519bc8ffbfcbe803946a42501efc923573171de51915781259acab7aed8cbd63d93810f7db468a4ef53afc41380637b97146de9189461c07c1954d5ac273ecbfd181a3791228bb9d5c7ce1efa36c227b90d385fe5f052a61fde364b7ec2cb18f6933a03d342b5832c568a19b8c73f77f3a71645ca7b0b3442067ce562e721e2b6e0c678d123ab04b42ba48e6ba11f917a751d90088ad05d98a01008
def B138 : Nat := 0x20c673b7c3a9e85faaff33f3eadf8bb502a4a4e8fea5bb045781b4a08cbc65375dfaed00493c9a1880483aef0c2212f224f4a20e1c251b96c9d661fbaed6233e2acaaf4f9e2f0dc2b5e616711ad2ace4dbd212c7350cb1228eaa68bca224c753246ff74467bd717a22585740e6da191617d13b963f89d7463fcc035b8a67490162986b2578f91d061e88c23107166362624ae8494dddb20f16f45358ec5348979fd74f272636c1ea11dc346301b6d8683b7138c3e54e21dc18663d89f2225c8c87ef2cc782e2c4bd1f3de5b09a4aae36837e51512277fb9fcb7d91ad7a16e07c3fbffe0f8d2c46ae72a8b595a34daca7eeec988d1bdddc210584cc4ce9b1345c67d6f9bf20d46e4af0efe834c9867705fa60ac0fb248e159036a724072d7b53f0120eb4175e9fc75968d2df6c55e2e62a00896f559412e91d1f01df29dce91462479e3d52afb3d07bfc301e199670aeb16da91f49f908e89f87952af016d0850fe99
def N137 : Nat := N138 * 0x1adb0e3 + 0x131e6f5cfd82df9c037f7dc1ffa5ae2a99a2124b5cf880fb20f65a553c8c799fd99143d02ef5e97494879ac31f99e2ecec38dab02c06599b9935e973e97c208b863e69cd669eb97889f1da637a48d06153f9043c6b17da2fd52170bda3de4bf4ba9882d4218be064e2ce1b19bc7f71b2cbd67bb541c086956b3f7e99e255cde6aa07b0f2e2909b6000719101091c071c5013044e222d6c873935271e5093fe8333aa287744e0f3d388ae246c6678a80842ee92
def A137 : Nat := 0x21038ad4d123d972a8f1ad35a7c86931a223405df87d8144489eaf525c266e49b3890cd8fa49f3082b53412f0cd15717802915939a7b4e6e9d4349800394fea1018f9602cbf5c0a1c146f30f46c23d2b9893844ee46587fdcee778e293a5830c83213bacfd69db0556d4347712f02cfdfef6f30aebd7a1d5e52af217e9cd2a405e76d0e159f15acf5ed7acc95c00156e4ca5a2db2cea0ae794688d5d3becb7d1623f9485ed22f50a637be4ad57204ed70f44744b6039b08b065448ac3ef532fd90e6a697a97c915d0d4b7e8a06196b0dbf95b5d7994b2041b26db64a247b72b5a3f3e1d315f367d4e84e6fa4a2b8f4e0c0b218a27a8cfb35f3022bb32c78b1d32f4f24f064f908fc297904e45750114d7edffe229873675f827313301be4d07c1e14945ffd25bd9c4f9af9da3f69f7de5aca76c8c247edd19df7984b69a60832edfff725618f44fd646e906dc5b57ca2b10c68aa7b62a4f30ee58efd81950922505805eadd
def Y137 : Nat := 0x1fb5a041db6bdb5dce4203302a46cbc1d1126afcbc422fd6118596e8a0cd421c265bad46078642071e5ac54e7e262b5d5a049159664c4efe24b183fc9808f5029cd6e35d44455fd4bf209830b2cc5afce1afdf5bf91319cc3198cc85a202bb1ca63b490d969164cab221be7b3135b652c504ce66859ab650a69f62fd5bca900858fdec3ccb67e1d5592626844c5bd9557032c33995b75bb4bdc4450e0362d752fc53170ef99e496543e79acccb1f90735087c6c177653f72c5269470c13596b1e8377c0a4a807e09b92d28df8dc11c279ab43978ced9d8d9df50497968ce3aa026745e9b7a661e46fba660319cc51044d206278d03373c2fea655bf5f1defbca1515f7288ad2cb3314f6a3aa63ccf5a6dde08c5ad7ec48fbfc4db6cf51d2086e41c15759fe39cb1167ba867b0fc45d52823db76da7cfa63261bd089da23db1399279bf18d1eba693d99c2002ed13e5b83460932eeddc25a09d0619325775148206b49f8962
def S136 : Nat := 0x2158
def N136 : Nat := N137 * S136 + 0x602e769bbf4c467f2288756db7192a6be988d2349e7ac90310aa110aee6445ac2432f14ec8ac869d978288a9f8a4f229bbdebd1a3edb19a008b1db0b49ef353a89123a705deeba196915a09101425c3c81c18433941ef20fbbed05b08371d84ef5b166c1a11e45b440a70dfeee4bb57cc2de02cbcd8ca15d4be0b0e2ba3ea0c3e9dbe4008d39021e70758fe919ff639bcd6006d95a21b6ab2415a0248f326a09cdd4c326e97a8f42423680da66c0aa32b56d427
def B136 : Nat := 0x66c5fbc1c4b2c7d0bba0785780094fac59d2413f8bf8498c962567a751e9ba4bbd8879cd6f9231491613c8a650752950669673ec8edae48587b19ba45051fb742a76a84316bd18eb7e888885326ddc41bb34c7ff4fcc0dbe0cdc7b12dbc8648b8859bf4ff02e3c409ca04d1f7603d0fc57207720f880a9fe034c295d18486c8051978d5b1769c00ff272b86b35bf61a3990346cf5200057316259b7460e4f07f98d11e0323d2003c6ef2a32126f437df2c43581c88f48bc88b5d871f43be40c9b0a80a45aeeda4debd7d42bcc0aa7df335a6e8abf50a44f107ae42aa26d063659d17bd36415624529be55fefadd9f45fe85dd5d06b3ce6d01a720ca8dbb07aaf8b26ff919638df9584c8ed98e5ade4038e864e3fd3e01fda741909173acdeb492cae60c4bdbc3b6c711bd1eb6aa03bdeea0c6cd59cda29351dd5586749cd2a33f636a32a547e788609c2618b60b02e656fc2170ffd7cceec7d66e5fe4f34cca8b6e8befbdae06
def S135 : Nat := 0x510ae4a2
def N135 : Nat := N136 * S135 - 0x25e29e40bcd7299632267d17567bb6594dcfc3fe7384061fe2960adc314929997a34e3808819695339093156976f4966140a90d3c4343e7c9359d791effce50bbd6b09f362415d4c0b42542300d3f0946df8e160dff828e4709e20b5350f7782f563e934dc9aa72cfc1490c81c58849b6c9c29323e66923d3209f1076890d014a9f2c9786954ee5e674c5887f5ca2fcbe7dba297ca3b947e4b254ce60be660a9d2f1fc7625d19e06d7b464f810de2d663edbe874209
def B135 : Nat := 0x39c01cc592b35235cd0e7afd72d45131b7c335783b2f12cd63e063932de8a2217bf7f3933e3fbc433aace8f94124da856cda02f3a16c54fe7d6627f4bfd64889bd52c0778f7bc55a021ecc035047c4afb72f4a32924ba4ece10cc0f167a2095536aa541d8081aebbc77bab55142b8a1158207c66f304bc444c8e9adf0af98f10c7cb387ec975c686fdc631529beec9ec0f12340c2fda8bc591b5e6ad570f252dc4bbc8d6efdeac8dcf7b91fcc2f6ec2e7785ba346c0e0cd8049ea1a49227b4ccd93229d2722b501d5eeaf5cefe00d2dfc2b13759e354a14009c267ff4b16cfa03c93c03e0f4ece3ef36bbe1c0a1eda4c89cc6990316760558dc5d9f474b7bde5d668073320aeeee1049d9f7ecfc689a732d35616bebd3c175a2683ac414e8bec729858e749fbf21e3a9ff59275659fc14b7159c7ae36c5a1c11e726a8e9381740d7f4678040f8c1ba356bdb61c6b01ae326c84a4bcec75396f9e3ee1ec18afe537eabcaa538562dc9f977
def N134 : Nat := N135 * 0xbf4 - 0x36d4e14663a522618d7e0de83a40d9c2581cf0430c8dbff3d66b3b474e195adbefb86512f53e3dfb67692a98b8a81511fb8ade39419bd54cfe3a71e4cbc329bad45b12f7e8ed7bf39bac5d9f6571e7150d3ecf17e16caea9aff5c3ea6a9f94a81c09b3a03a3eb8012fc1372082d54b6a3bdbc95a7b025dfbeccd33613f55091fd71d11b7c4ad86cd38483c82dfd966e97712b6f880197004666946e647149bfdcab5892c7aa3f244d466bc3af8bb9994457118b09623
def A134 : Nat := 0x2d4060ad7acad4afc791775da3d874eecec1ed1635976e30254c5fa220be0409d6b1324d3cae870a0d37e146a6990efb368be0d0126e2c3b5f18af516c618bd13a6c80887b0071413e6d7c228e7d96022840e2dd04dcb4bebc726f04c3e020b4898b8d5ec129cdce37af4cd32c4eae5d6905c01464267b2c0db2d3dd648c76654f97122271b357f843adb3bbcbc9e39ebb0f8d2e2d3510288e1bd66523409cbe59c73cc7cead4494fccbbe00e4d5c1bb83ff42250f73bc9ea6ebbed50c404d6beea1237bb616c12c5859e6b26ed7c070b4efaec748882db43fb67980709b336e716f4f992b931e43bf9b5a4732ca397d207a2e87bff36a91a8588ff23e0b4440bac1742d6bb2ed66d3ce47a8a0a9a46d8b8bcfad038b753b7da0e8b4c72c7678596bb95b522b14384591af9da07f3a13b6025a79f0aab0611c288cc08a24141a13dd146d779c19f2f9a6057107a892a39850cc74557e7c3a2785788bd43d643cbc43224d37b46dd59d7a4741
def Y134 : Nat := 0xf27f5f9a26e7fa43cd42d89f3ec715ebe672b4760cbf16e472435447d9e1c3e4d0064ea2fd2bf7d3a82cbd77ea1a15c040b9c78af6f3239de645bb289b23d1fa7d56700f3e7477223d77295c016f68683d9f99f9913475ebc56e94ac084c8a32822a5fb33aec198c96cde1e1f595a2bae606fb77b39f6e6e5043f453d7e505d3c8d7c242a6cc1e90dd062eebbdaa6b8d2f3c58c21b6f4c608907bb9e0423d6956089fe7ac88b4bfabdf7f57485efdd0d33828762aa51cacc32bd61be94dc52944669fd6783bd86dfca9f655789eee7cb2ed027089a515656ab3499d82f6e1d6593ac8d32db3c6e05b741e0a3392fb01808e7f40d632b1cb0e748f66d545336710906ba57503ecbf6f8722829c8a0d4c6a89963973432b59a6b0b83afce7023bc25a95ee434e8fe53f94bdd4f0a7e5d72c60541252c9d438298db449c34e21fb580d037a88d26ac17eb98163dc1ec5bf8f02646433557fecf85a60f63520d196be4cd8f3095bd6bbe75446da
def N133 : Nat := N134 * 0x3438e5dabc8 - 0x6d09672caf9f95d9ce551edafeabcca3989f6288a3e4e8d64b47e98bfd6ae329e5000d824fbdee1e5028da7481ff68dbf91cf62552eee954021661bcfc09f00d2a40db8c2af1b667b7e7674d979da16b1c8f0f777f75b6b5e5dea684ed96359d4df5b4493f91cf48ee297d89e88ecdce023ffdaf7d161cc325e33203a80862012b740909dbfd6fd593bfd13ae4e8ababfe2d5f08b5c6d8e3693f0303330824e96d917f6e51163354ec2ce0bab6811d871071690796174b01f
def A133 : Nat := 0x4faf52c0b1a34ba9f4f282101f522d1286f064d1541701eccf00079aef40858830915af75b32390c441bdda261b7efd5d5bd0464be6709c830b882b424a2db9982a9ca988e3986c844bf736e805a22028d065c62d8544492229b99deff1e1bc765f6445bb79dc576baf158b847097d65bec19eb1b62ad413317876e09dffb0f6f37627968d3603020772af96e57984d9aaa90ee12c55cdd695b770457a61a3469b133cadec249e1958723f3f9dad2c2e393f1a6d791c938646608f949e6c197a54c51316eb6c3ee45c60dee40c07b6da95f2563811c5569ab8d0f3359e153c305831878c99ed345b0fc6b71951b439603336ecff5886ed04e0f13bfbe12ad192ccb57130f7219b93d7d4d9fbbc7354a6aaa304415e155b252308dc42bce111c87aff22baee7e9b8d28cecf86dc5eb65da1de1573f34b1eb938f150c73af72c67e07a3234173be8f0b3a3f11104e14b691cd0cb2c0ecc64cfb4d0cf88532a8b11563887489c85ca9b250370ed0eb4135bc1
def Y133 : Nat := 0x17820026329835bf13ea05099b3d5f83f75f1a5f34ceeed2bd07360fa31b6c00f34ef654f149de2558e44da765dcd1ac0d851b270a8ae7a17830195aa7453c016129a5692d7516d987ce2ce14ceff51682277ef741b6d8b78190fda79b6339830dde5322676174805b35dfcbc4ed79c78df589e0e1f417346790fb8af785a275889647245f4dfb8510eb88a0cdfea86abc0e4373f2586f6992861ac001e735f3a41ae28976d9ba00c89c9be3ae0744c8a7c5763039d6b7923dee23e3d972191af58301c8c75ce42271c24d9c400ac7ab3b75a6668314f9b71663ffb12b28e5d31481901934c84b14e2cec74e67d162f84a470f8af216264bc4e35c84ccb5d30ba3d1e5d42f39b3f18ceae95611f62b5d2fa392efb9265504e0e5c40e3fe1aca88d8e753098b9dfdaf034af775a94ea2a437d41f3721795e6e12c2a6f43bfba99d64c851341e02011dad347fcb50f536181193678430e4872af222a864b3d2bfc1f74f7bcb291143349b12e2c39786263cd
def N132 : Nat := N133 * 0x2d4 + 0x2832b444ddf7a4f36a7987612435e4f52442658f7bf4617abeb10d2aee8a10208db595ac7ee72d302b9c0a67b93d39f8f067dd4cfcc3d767fdfa184e38e38344d32a135308b2630bb95b7c3611e941f04d8fa7bdd55e5942a7dbc1bc44d912d614b08140bc11d9cd23e29ca43bd330469573d412d01750c65a365c1174a2c488509464ea06e0569819a4ba69ebb668f231cb3f7ac9f298fe10b30849cb4d6b6f1059d5518f33839f0bc78d5373217f2c49e5f09d8711a75f76d
def A132 : Nat := 0x16b7b13eb0cdc885fc6b2846595d7b8f1203084336397e0d656b9c1e5bfe5aa702ad587af0c17ca7717462bca056ad843df24dc9b954b26e04995bfc60e5be67a233e84ff5c4a120410540791acbce461023cea3d732dffdb662c51acdb5be569ce2fa4943cb8eda7ddd39c56253e92dc7934c8453659598f1f7b2fe3b33bbde275a82db69bbe5e292418358aba290473aad9ddc9ec61138b540ef5a4968d58f40242ac1499feec0edd3daf42143eec016e6bdf20d4ec049546255e6ee966d5bc15c91f570daa151ed16cab799cd4aeb2114acd508211ba7ad1c756d058c046033b46547d9e44720bd7645e65d98e0940d687e4f6ab76c14828a39bbcc7b86ca9e88590b32916908d14c252b302f9694c77e27fa36356233d98cde3dc04757e9fcecf01f0807763c040e7b03fe50921d255bcf6c8e455c4a524da6d319934e3d8f75f3b253f3ed574e9684adab62cbc11a0de2fa449454f557a56907523cb03b0267acd86f4435a6159f4f9f7f3e81b8e8df6
def Y132 : Nat := 0xcc1992b273b46757c268c75eae2f62727b5d836d0239b144218e7c3e3dc0d3beabb4c7bae4154c495e08a3c4c1cfb2e83329273a2a6d4d510d1a4a037cc107082d732a998bebdb714917f80dd45afb7b1124d16c7eb1e87c31e257fe9f47a543fde5841d6f8697c17de825d44e3773b664b46712bc22ca5082efece71709dc9f6d124e951eca3cb4c5892d1a04e590a804b2fb04fa931bf41f7f8793bf7869465d117388415090037c8451b79a0db3489a14a7b1da228d0bb0fe279776a0b4b1ca55fd8c9d94e0496ebbb9d025d6a2cf9f77122f32984746446effb705b68b8352bfa5b373b8aed59808bcfd687ac326b652f99853d501901311cd4a22e652108a11dea05eb65f87015973780cfd3a2a8e57b2050d4dc8bd3ecdd3bf00522d001c9f6f74ec9b3e77422bbf377f5426ee0316a3435ab6f976382124f889f393bec022412a8534234b67ec9abf12d3872c138fa65d9aad8af9613c8e3efcf947278f68d27fd201f2b65c835a5457b20c6a9da0
def S131 : Nat := 0x4341acbe7340
def N131 : Nat := N132 * S131 + 0x5ee0624b4956c3502687ef038d76eafc807dcd83de2d47209db34aa41f4fa0d4dd6426451b55dd93ec27a147275977b6157faeebe58896cab3c442c16cb273e95ee3d5fdd8a06a046a5dc5baeb5131873a0a250e3e1c6bb8e3403fe9036265087129c629bee2c6431de5fa5d1a2758f957bc6d54ea092f688124a31196b1d118091df08294659468aed6d5d1395d84b9dc3c924668ad813370c5ee8c278252b512cf6557c052e197245e7610d37ca83826ba54d72bda60a4a22a89f3
def B131 : Nat := 0x25b0b1c0d6686f821ee5aa20d1021c724cb848a3e264f027900a103656e91cdc71eedef1aed7effe3ae7797f2280d72b9547b825754bae10e2086c136e1d4e3be50bbc15ef75c87e402e3cecf64f08c30e76e202e89d0c95cda94ab2c00968cd6ba1c4a986e8ac50d20d552ded005c03057e0bc2ba9d162b30ebb663c99ba62e7b3bebbf88a6e0eeee48473d19105922be43c5e27fda185c39a0bf4faef8c3821bd72bb37b444f278f5f14075f594d64a1c2a42b125eacbbac28e65a6bcf031a498be7c6359b10155469e02d894259abdbc65a0b8e195753fb81450062b45828ed6d4f146657fbdf1e8b11b1da8a785e033412fc265e7a036c7d0b32b0831a9bbdbb1360c0fed8da5f84f4445e4ffe77f8f59b65d3b0be31029623f6f1a7f9d646cd143acf288cb1e2f7f76b17ecde2efd1964bb4f843072213f01df869ec09ffbbbfa3023bd1634655252684d4279a8ff94cd7bc50e989f3193896a1ae2da360585fba49aa312c6d522d941157c63b3dd898797e16276e1
def N130 : Nat := N131 * 0xed2414 - 0x150713ec18c3418cb47b5ea452a097e475f8b1ee40aef3576d203a64552ab7a753e002382cfefd7dc6846fb1550d1a4613749d2a4b92211d74641c733d05cdfb563db35facfd9bc7be2b1df054a36904ce03a844002ced88b0fadbba273b7c965e20d10a8f14566a433f4c8f3e1990bf137301660634db33837c04a7215da382d072a15b53069dba1f384b9d30622560121b371b1c32abbeb4478f4ac625d6df4434215e1f0b79822b3e0e66ca2aecda7a025f30620c4caa1966065c223
def A130 : Nat := 0x4cf5770f7daef5237e85500959bf70aca46baf431daafdcde0c680a6db7e1b0abae27bd53cea4abffd0ce11e90dab8581687128170b8b36029897cb67e0b60994e334c52baab8ff77acf656aee367d10d9b2b8f1d37732e02b5ad7c041c13036cdb31166203027ab1e1cf74ae0ec326fb9094d78f11c658093ce1e25170bd7a382d84db0b4d3a46dcd9da62f6aa65528fcd889fa2538006cf0dcbff09175bc01d2d475a981228a70c27c2479f42a17e296a6e2e3169819a595f4bfb112e86919bfca9b5964765b6409f5679893afbb146483bf1a8a0226d62819dcd58d5d245defce1169e0bdcd0190cda02df310874a0c815d69c8e70b88673ccfee40cd33e012da99beb6fa6d1cf5be3fad37d185170a0cb65dddf67cb422b3637e67eb4062922d6aaa834c26cbd245dd87a3e814ec6d8a4274b4b85246b873e23f2387de8c5d7e6bc05f9a531c16a06907f63890f2987f13f36e8b9248eb8b0a3fd27a36204687b2f626d6c345692b709eb8311b6f313199ed2d6bbc26b51869
def Y130 : Nat := 0x2eb19f9948b2d37e2927b3108710e018be8e277170594cdb7f898d0b7a7a55ccbd6b49d0ff4d67fa493ac841066f5db460357f9818170aa7a3a9fda36b80b1767e857941b02df68a29711d76ee9ccff844d8253ce549171ff6fa40560ad5aad128709d8e60a8cf1451515a016d98920e97daea4e4cfd878e68e89416dc360dbc171f6e919cd7047ea448e022706451210d93661d6ca9b1b8555d750f04cfb82223d468040030546247186310798c21a8f2404a37e9c6df7f860e9b2547851764ca0a5ab127cd06e0bd4bee17dc5dc9272565fbc555ce2170a83452913a981979f50d21d9546526cedd88aceae178ab4dd6b6e6d2908de35c235098889d21b4adc9f99796354d3707408c678cb286346ee924b82a14bd85b6a5237c426b6a558db144c2602594121ecbb612f59050b4d1dbeb21bb7808f3c6e41da1426d4c465a764bde8de6f6d78c1b18f0c88e075da3854d118ba6731a7a39df6551329ce27220b386eeabe4b39dbdc327c4264a8bf77fdce6b268c9b42fc1e3a2
def N129 : Nat := N130 * 0x529c7b88c2bd - 0xb00b94064cbd9203a9201bf234e8d3f9f6d58fa35e994231edab9cb64bfc8b4d539e1fe7cfcc967634cc09d309d9eac14a4132af247d763a14c7947214f67c2dda68ceb707d6be3e7506565cb0b2b45614c826b6e4abb49734abf388eb3437d1e4818673a0e95f7d3a398ece0beab94e546984a58ce8bb446f14c4250eb28d63ce7db9546f3890243b5ee6330e3d52307c79656aa6ea2a876df1f6679ff848c6e5f68e4a97eaabae6ae1112dd635545be94ccaa600a32710e8479ea738b362b5c
def A129 : Nat := 0x178d4180fbe68c8b1a880a3db4872dab4ec1cb0044f3ea66b56c3bed459ecc69321e459df73827987291cc6b252c5c140a7dbc17adc67767e9f96abeac3d24d0c3f15446b9aba1b7f596de97d82a1328da77bc40774212f930148b76ff43982ff17f3e28f965a20605993957ff5687278a574931a7a640d5d1f95e4eb843bc003d7c1c9d1ff5ee336bcb0db89a405f49eb2700d3cc86dae5ce8c56cac568be3fb5abc777d126c5c0671d6a42ece3b1b59462a5f75faed2d7cdf2b0d75c8ff6e1462331cf4309859320d0d38aba00a307618414d77887da6e0d8a489b837f2ca15f3510d47b6539e4f432f407c36ebfecfd2ef3fa4d1c27d72edc9b6bb1c7c5246c4acf54fc87f16f494936c7cdc96671ce9377a5ee919b0695afcfc69c5c37a5b56f3371074be543f5b62286068a583e41438fd0174dfa1b1874af9f09e3ff46ca9550415de222ebeebc5683410427a9e7916a4b8a8cebb7c7f3fe9aa4d4b5271833fd1e5922efab590d6efa4dd7c7f4d5f8c72b26d80c3e9b510a48f7d6973055
def Y129 : Nat := 0x1dff078a9619503f114e88fb30fba0feac8b3dac47e3c225c8a2e9930382d8eec81a0b466388247215a44d31230ff93ba66b629bf458f592d5a56652df0397085eb465ab123fbeeb4efbd95d525d47a5bbd28aafb79766a49fdf5bb4277c8ab0cd956f999f103fd6b78a9416e9bb896dcbb95cb0ace88fec281564b3d402df46c1c6a5e2f5e6944801f93e6cccb29ffa531b961d1f8e4df2ead4040da28ba2cfc007e114dac27f93a0bc99a6654f40ef7921300a4568d788a8511267af71ab9e052e4cbe0b5ba03b45077fcc197ddfb311b22c21e7f22cb898da92ebf9debbf9848944377846e08d9105904df62e864bc3515d427ffac7fc84854997ce3c416ab6cb81d6a121c188bc58da1752c3d50153ba0e7cef8bafa181135cc0b2a9dcf08d5b1fcce3762ad79eb0db087c21e29fabb1135a1651f96c1e73f4cf1dce379d5b14c0a4cd0398f2139c34d58a6ab6ca9d91d02c94f45c41de65bad55914d11ca6b0553c43010c2c4fc2a9991970997fc47d7589a6dc75e04a5f9101835344826c
def S128 : Nat := 0x29bc662e8014a15
def N128 : Nat := N129 * S128 - 0xbfe91e153c1d7947235c4abab8bdbd2c6aece2584235c61a0ed5a624ca09fd191e67ebd36b3eda5322d1b7c89f46e9a243afedbf4e94d7ab9d19f006d105520eab938b82a2d500d06810997399f9eeba66ada904fdd1d4a9107504a9e06f49dc00feb45eb81771dbb9577b8d31876d1d0dc80968ec6bf66d4f0d00865e08cfeece9badf1f4bff8350abea1f9e62797aa4d044662384acb1c3b1f90c664913ecab25caa86736843e506b6ff8ba3f84726b6eeddb38f9b53a79e8231da821956064482b8a2
def B128 : Nat := 0x1b2253c3f1d6096ba113af245fc958339136a4e384783cfa6d9a8fbb3fe5f442b12ab42e627ad6063c4ddcc79e76732e5029316e1d1940c4c07349d2024ab7cc11205a465f9f1d0ada8bbf229bcc01bec6967fbbba85b89c993191193cd94ea81efe2bf92c5a41c3d13918c6f6d3e553c7960aab663e2326f8b9ad6e92e6c92e0119d7534e3e3a8a1da0ee644d5055929ba37e33b52ae67ac0b83704f0da5c8774d676d529f57574348b10a192e68b9b961b567ae9e8e872c00f1eb9f24be4dd1f6bc9fbd4c2d615957b36705a34d9b055a48b92608c1893029b33ab3c016951b6649d9ad6797eca89573711cf11da91d77e02b73d1845faffdcd43cd257da7e8db37f7e42a292756bfa77aa1b7fb97b0e73cce11132d9bd678153fc871601da574185d125a15c7493b5afcb37c2b6c1b4404eda712c9b21c8d0a6f8fa9c4316a8ef044b56e6285cf81b0eab071e85fd1b32cc1c804fa1f98b660e1a202bbe3ed9506df5c24a863b888326335277bc54bb70adba4d4211085990be8e3be7a3bd9d2ce53f91a23ab
def S127 : Nat := 0xc7bc1f90c010ac4
def N127 : Nat := N128 * S127 + 0x410822c3879448c99d18ce8175f32fbff9d3c79d9f19ea9c965de5a5b624b356a53f973b699d66564877619806f90383d030bf1fcc8a0b94c3a97c3b5fbeb46d7f4b6ad7a937d5e9675779e601cd957cdc9ab61bb5e0520fe41f5f2f5a2a1548081a9d7661751034adf248e981649967650aab52a122ba0ed25d255915e0982ca802007df3b8a1198f590853aceaa3645fe5870f76a9293db1ff94f126f77b77aa82f0e3f7bb946730846bd2f314745a3e9a346aaa60a00377473c1d19af2c070212c88e2229e007
def B127 : Nat := 0x9f3aa0780b8bff41f8e269660370af3cf66a0bddde9a38e45f61dcb6512badaae42032c8558ed496947aa1b336f6591309e31b0222e3aae3222d8e7db16f6222de9f69329816c6511e9f32854ca1a110ef6d8012d3406f65a744fa46ddfbc7668cbdeb3fba83432b055bd85186e0a6a0012badceb9a23ddc88b50f6583430f373531ade910224954058fa36a8ee0e221274b24f12af7bd0b4770354c64029d72d113b6349c4615ce082a8d535e01525dd2a694567af5ab0c31d54134826cabc07e3c00e9ded540346c3e44a3f89fd20c0c6c6efb33014f02228d3ef81c326570a9b2072f7752ba3d882918f1a3173d05c1c70c8d32b93ecc033a1d351b3aba1bce95956f4718ca8f2b2580aacf5d8f63da98d58b092c60e5dd316f089cc6a5cbb11913ae9f544e38299fa91b615babc2e9a9f3925c951506a5c135a187c75381a5e249373541cdf9504e1999986741534a92a9611c7df26e46e5cc05e14908eabcb9fa90c7ac87fc804b7e2786edade69ecd24fb16ec320eed57ad0f95eab9022ec3b36e4ac10f4b19cee2bcca64f1
def S126 : Nat := 0x198d4a373
def N126 : Nat := N127 * S126 + 0x3ebe487d03c57c947b512464a0163a44068d4f59af134dccc0de3168e5c075717b624c86979831b565a64d1963af54f3a0b546ebb3529954cb972ac8761c9600d0aec7ac911fc99f148d5527a2f1cea520678643e6fa09c491304debd70f89aa8721d454ba928a0ff4671d1ca29ca975805277fe066a2bd76efc575cc1b79572ea240b51f0a1fecd4f0ef69bdac82583daa5f9f89e0429e59e90bfacc1634db801fb7314ef930496a0286faab39421aa32cbc648f943c1384f9c97fded198a88411b9a5f0d741060357e
def B126 : Nat := 0x1823ad5daead7486bd63b5940d44872b11bcb0be8d9e373a9ed0da830fd96c855a552926365af7918d00f0af72b6edaa5f8f711cbfe6e1ae5d9a7d06bc7ed65691332a64570b92790d94a520ed38b45bbe184875158d9cc5a30b2b6943e87d9319ed14622cf74ae872a5a3ab742416adbf304d5304213e07630b4b05e39fa509be533faaa97e5a71ed4825cf8b381b1ebdf2ca6d637e4678991b8a62380a6c8390995ea42efd159ff20164919c202a15af26e2696822fcd2b7fa1361db1138ef8d3696de7735202729379a39ac88194e4ee96adbca6fd31ebf7eeb40e248b05cdf4cb0d9fb08b7a18eae07d6efa3f9e962d8cc482ac3a3824e524ee947cd64c2c83c925131ae9195efb0c95721c5b06cf1f7c2c3869903720b31ddfb92c0ec9afd24a72c53e85b87fde96b9ddcc86030415f973e9b1023ec392aff97d4f514e552625b6f6fd7b1538a60b281700c7ec0586e3ca0870d0eaa8fd8babaf83f270ea5e71f0e18edab10258fff7fff1184dbd7d0f296ae4a63742591689cb96d8ed12b3532acdf3c4649274e0eb2072f545a2ef57b9
def S125 : Nat := 0x303bf3a1ec9228
def N125 : Nat := N126 * S125 - 0x24334542c18ec850ed0660c58ca71a286627f64943d1d614e150a84f7ba630fc53a9cf23afc222ce5fc697cade92c9a595bc43f770095165f666743227f08340b4ed3f7a3ed8e7d5494d58e46af24bd380d4236bc4532759b82838a54e7c59583729b2d8e4c4d9bfb918103367e40b42dfa289b38336af05126eb3ab54bc3a09f439ab58fc3e99a9bdaca55aaa98e2e5b773bb167ed6810930a5c8b80432abca00e4cd8a7a77fb39a4932eb9af3357471cea83e756acff8be1a099733d8d532bbdb910f66bd588fea97a1bb06a9
def B125 : Nat := 0x49f03af65db4ea96a383e27e92e9d0cf515c0fa200b755e71a1f4a168cab58a2b9409ec6d6ec2b370aadf185ff670053d488fa23e6a77b6b3a847963b68e1cecfbd751ed4b19e6ede1758f49cc75b7f0da159eb0a80b44ded829c4961feeb6e7ba5bb1772d1fcfa01ca12c2ea2d1537706adf607858e397343bc9327ab4b652c6a99b0bbbd02c2167a923d3ba447c2da6bdd9720aab39b1c6526174b6306ab3ba4408f0f45e5fc7292841d803a003fd084830241c8b73d98316c7d318640c9ba475b99c948239933c6814de5cf2c590893cb9a3f23a7426ff34edb814a186283c48fb5f053cccfea8bf2db3e0ab814cb4a485d5da8c687cdfbbeab2a9a232ecf43112e5b9c3bb5986be99823a23ef97cddefb186c562ffd597272230d4e8cbf24f071a7804108913ad1e002c5078a61959ea50739c9c40422e640a3bd4093efcf2c6a3e1f09521bf3db2bc0bc7ff8fed784a962c49bfd1ecea8f46c1fa44d7fa39b2db195d7a10e174556953fb81f094b7e0d0d3c3ba5f8fb8fa1c89c44794b0211e6e85ddbf09c1e8d8517b999465fe756e658e718f538ed595
def S124 : Nat := 0x762150ff78d
def N124 : Nat := N125 * S124 - 0x1b7b20f91ef63d3c9ba69e6ca97bb03f7350d64efc636b65157791c7b3c20d80eb4505fc2137e55aaeb7ec572ac0e959e004c237149cf04dcc6aeec8712ea17cc0a2d502c56a8fb2f52f13d637cc939ef16586987263f4a75e04c59266d14fa881fbf50fd8be410c7d185168f5117c544c2c5a80078393ed0cd2d4ece4599fcff6eca787ccd6d676cca037b81e4ebc128e806b471b3cbf93848244534a06cc8f307f9991e8b891e0ddd843a14bfcdf65aea1562ff1ea452cb8a55948e8f0169912ef6cacf1cfe0eea88d909d872721dc
def B124 : Nat := 0x1227f5cfb1e2b82df22c8fbeb221c19afade20852bba1d0dabc9354da1ff477424f5483623fae113280a4f1de0264b6e6f0c99b11698c44ddaab724727863f9181e0d313fe3bc7fbdf9828e806ce666e0e935657d55945637a11ceb64fb30915418b47f609755788b72655a001052212e076eada3a9b71fee8c5f476bdf3c85132c9c57875c95b03e81439d491a1ee5d89ae24adbf95e9fc65f8525ee46f51c6003625219c023c27dc55cd91c4bc0a904c1747fc78825e5a4ad404f64bad8de302a66368b0ea4f54b66bcdf728e7dc377a24a258cea18c06099b3cbbee39190f2d80510f3d78fa70ecc759ae9035a4c0244b78a7f1e98ddf4b61da21ea1896705064b5391ded34cb5eea6cbf4be47425c5451c8438bde48918db6a15a1f795262f1c02a3bb23f571bf3cfd066d98b8d26b4608440c17e008404230da63dbb0773ac42a6d070fc5df2296757e552677aa008dfd6830f3b822eda5c528958f9066ee70774b1696cdbea31fbdc552d9980dabf9a3bc32241132806056aa3cdea81ec88684c3aca9151c9de1b479e51bfe1b3e19bb7bbf17802a442f09abdad3dc3
def S123 : Nat := 0x1802ac7
def N123 : Nat := N124 * S123 + 0x39723d38f74ad974015b2747d62701fe9c14e0c046575a6cbc507de3dd16db4e23790afca8fb04fa292f84f5be0a6c7752b559fbb158a003a859e938d5d093a8a148c7ac1dff45c1ae8b56ca203a19bbf7d5ca9f395b3a202d6c6f9683402bf12904fe2574257cfc80a3d287c6b4cf80c5d8a02393797c0886ea09189bf1bb6e9d760878c1d77ea46dd1d798dee14ddd5dfcfdefc20a43fca13c573afd00cc6c6ea40a48b0e6ff15da0cf53ca7ac6ea71930d07e2072c94b14ff1e0071318775afd216130e13dc1fea4052dd4310345999e
def B123 : Nat := 0xce53bc5304b165a33cc21c1a18000bfc4014b43b1bc0c93a1088583537434622b889ee04397ae8c7c79d83fe127c2ca5e73b1b9dbab587fe8b685aa40206ed12e54cc5a3851c9051253b701d1d6925e45c3c93923f38e4f401278be416f69cfa1e1db009bd7a8f537e4a8ea3f8f1df4d1037e05024daab3e78bc6c00f35f69454b1d0b1a40ca79e6250f8e189c3549c8fc47cf334e317f32bd8871aedf2c998e52e65afbbb7a38411af65dd9a2078fc98a07075e4073baf4955de2f3ed27da6a0153cd116897dd98fffc6bd14ab3b7905ea12555599ae6f8a48b0c5919440d502fef2a73e919a817fb91a0125c668da2a0fdba31270ab81e488f8724f1b12bc736e704ee7e49bd961e8ea18dfec525a045721889eb829c5e45a8d0a8890df348de5ecb8c661140bf86f311a0f1fcc4dff44ee8dae07fe8669ae4c62dab632e321cd12c4f98ceaebdb235ff26486ed0e6b5cbfdb6ea4de3762fa7548e97f526b1d9fef5078678b968ee2f39c4ec0bfb8c4a2663121ac4dfec83d2f7d4ea7916eab2c32233224f268eae2d149d810953d84e20a143590be3bb84364bb0ed8ecf564e172
def S122 : Nat := 0x2b2e56
def N122 : Nat := N123 * S122 - 0x2f659186aaad8aa02cddb09013b807a1488ce7a277cc7f51d914a3eea9b7dcb8429787f7e95d288ce932a5e2cfafac3b3cb97c4f4b597ae937a5a5aeb2cd7da7ec6eb77626c40043b161cc0f89503cf1c9fbd80aae2c0523eeed82d9280c8baf154b8046a80a401eb68d20cd6069c70f2ad68450fefb4f0c7c02341883e67e44843b88637995021406af903e4dc8610ab170564186a57c7b2afffb8e0b559b833ced93979b26ece25b64397e560468db9f151dc8561c4dfb7c0b82e0445a951106db49d3a17b725785e71a78a2ab86e36dba33
def B122 : Nat := 0x2237ae736b8ef0a5ac7aba97116bd4bc0c6f5bef3759fc495f76b1bc815225d80f97cd34373b491887e44db5185ab57a52f544c817d6af7e3a6f41e4d552d1a7c3399477f7ac21edf1f1178e160ba57b8557ae497f891b42149e938ae9e0c1409c075114e0d931c7e02fd1116aa970d5c762a9bd36dcbad3f68037e39e0d775de7bd9ae64b41db8ba0807959d24d20b5d4512ccb5e52b6b271b1dbf85558bbc00e6a71dd1c0640e6ea93b194ef9fdba482b7dca7139bee95b52afc348371ae4471401d00f2ea72cd42a4361b2756cd8e9db81b4120088d504f2640a90cfdbc517a0d99b4211c656be160d3bca506acf365a4711d8acaf9046faaed8574ddc0999667e3f88afdfcf95e7c99d77727a1b0444a4b86be9d71c6ababc451be17bd0318830837cfab60ddc881a07a714d4e28980fbd4c651838c3f34d59217a89bedb68f144eefc2a9da0616089d88c9dc29dc7b37d95262fa9fec36c376b1b9b4d5e1a03b829746e7dcac400945240c19e90cfb5eb24ce7a3561cae47d375caed1dea67b7621099445dec6a938161f19719ef64933215c168cc3a76da66ee29e051d3517f3a7927
def N121 : Nat := N122 * 0x10ffcad8 + 0x381eb6aefecbb739950a3807563b0ea2d497eea0a234704886b4bb9db309541a9cd91bd7e269331af8c718293dc613a689a0d0c975b1cd8c06420473ab3a1c4482c7f20a2a13a9541b9af8369ef6b97934c7ed0ff15f5621146bbc0b3b3f49fee1e8e4ba3fdd0d26399a8f4f87f8850f06335c2dafbc6f3492bad53f42b2a7f6517e478b174af95645dbe78c1db5f24a6362eedfc65d564371d55b950b188bede5e65c391bf6c6be0fb86db2b6cafd87fdd4a3a15bb88cfe483722744b8b7500a516eedee494bd960d9e70d57fd5354219c43ffe1
def A121 : Nat := 0x168465b57570c02b184a098da0dea78fad3e6f02a0de09fe8ff8c3aa9a5f12a9061763a1257532f6f0ef0429e63c9c35772ae426887f58f55161e7c0ab0ead8940fec8b260805d2d23886cb19dd780e9d041301a3c3d4e2532594e9a3c2c1d87bc3f91ddd351f9b5d1480f4ab032e9164575754b1627cc784e7518c6542d11f7cc4b40123e1822c68cc24fe1f5c2f4e9e88d967255bba6d5bb816a5da95d3509694d5585189c0a8ee6826c122bcb5e9cd0d3f5efe416137caa227421811ec0827ce04269326ba28232aa21277ce2ac7ba67e7d25392cdce9f160d8b2c043544ce98f6a9ac804393b6e60b310895f9dcbeb36dcd7d4fa229fd5ae5ce4f2e34373e75310c2948a1f7986c627b26c4efdab817a29694a401820e5276d28a225ac01135b17a610175f6b3597fe379974c0b2ea67695bb4b34b5f2295238ae91baff3c3383838ace5d5d61127a9ad57e403e888c1117e76968688b0daef56f081cfc5802d78b1428727c6474e31c97686ef83124189363ef146227df2aa9b3fd6f7aef07693d38317c4dca84cfdab0782f68e0a2fc903e1c6debffe00ef1bc647ea2c326aaf6c6dd52a831f
def Y121 : Nat := 0x1c6485aebee8c1665402b7d73708c48fdeb64c494b1609434f12ad4808b58f62bef203efe5aae4bdadef4f3c5703dc892966b62cd54b4f84ff175092a5cf84d6f4d56c5f8211973e0c85b65a4b4a7168e7349e49922dd77111809f716f51f73f67e6603a8cbc15d933c1dfe9065f466d0d5f42fe60b93e46f8a97126be0508ef496c5d07bfd431b908f67f2a7701e89603ef757abd4ff1b339e0a78635f8030162eda1b32aa84f1ad6b535687f75cea55ae9e96ef475ac99b19faf783f12b9bfb0854fda23fe0745cf64eb439dafa51187eaccdf288af1127751eba4be22c6f80fc8d85fb8a3b84f3f8f4f079f636a9507aa0098e22fc4c36eb6b0879d68793fa480d62313fc92f48c86cbdfb17f727fecc62a02b9e0028cf53ee6530d4d8d3157f1ab48998b9149c2b9d5347a0984c234fddde588541148f3c02d8be8266451262ace4d8ae47f9382025f96114ff89b43a5eecb737001bbe7852919c0df62b1995df273ff2e47895f8604db648037dafc5ef62f0b9295405245fe8f6455a945c5213e40dbc08fccc4fd5e3a0e134dbc6e86b055c05b4d80438efbf92d6d2b0425ecd4cc7a4924f206
def S120 : Nat := 43
def N120 : Nat := N121 * S120 + 0x2acf8be5a1cee93249a1a44b0b6be09bdbf1839a73ad464dd50a55b0aac5426589ee572604d96afc2c7cebde22abb22df508371151091d70446264d0d41231038083745ab567015480f794529735f818b8caf54e80cb4205d76aa28b55cbbb337017160a0d85106ae15258e466d7582de3828d51453812dd3d2911a44253db31cf5afe2b519d05c6962f1c9d8a6028c6f9541ff35cfcbd2255f733ff1ca455da6ffa734d51b3c10e55c286d7de88388aff5b8b41197741131e9965bfe0aca7c0f739564e16b18e33250688239ceb75da6a40ddc09a
def B120 : Nat := 0x25b22e7a1caffb44248d40601702fdd4361cd65f3cbb711099b5de2cd329c9e2da435da125e1ff91ffd02fa33d6ed3badb409bbdb7935d31ee8c2d9b23a2f98fea9d353f1a0dfc1c5a95a46e2ba398fc6c5eaa0655851451ef0e4f63f32063f74e293b11c3fa169f712e2164dc5e110fb633547fb69798e83b74313e125798dc82e9c2f4ca24d165bef5721177f1fea93fce6e88c5f3240229856481f6fdb2224c1d2d82a43286184c089267799e70fe6bc65e16c69436613dd9a71ac9938231220e450cab97b30988e546b9b72e6eb8178afc66a005ffb625375e557c22f009306fc9cff659be77402c9a5909598389f718b672e739dff92862c28588e91134b9b72320c92df084b0172288f68d5a73eec6114c2fe32c097cf5df88ef38139e0e283e942928214dfe74d221b5c498be457db0c033340fe466ff4663c4537c983c7d68f549302b39fe057254dfc1612d5c1284f6c353915c57348bc6a6bb9541592f144629670f4fb9ef4c37572457a0120cde7bc3ec5323101bf011f115c4eb20319ddfe01eebc3c9553317101b7650da2454688df944d371f8dd89557c7c7d6c0135ecffd141d6e6c
def S119 : Nat := 0xe90b94c
def N119 : Nat := N120 * S119 - 0x102ce00d9d3c11e16603a758e13371fa944c842f667d6d244a6bc016d7199af4478f26e13dba734ca9badfb6a4d61ce7070a75f465c24177c08eda72d118b2ee77bb0d53b271538071035bf99d8a989ec8739034830302582c6906830e1fe64814bc65fb1723c9cfcef75b5bb9ad90b77714299cd03ad7a42fd157ef0de813e587ad72d2cc8087783c8f98374d516089f76182a7c0e9ddcc3fbb02b64816204f3c28821352d61433fa871fb333a3842d3ddbf96aa549bf84a4167b68e8c91cc051c018c8bd76249ee29124f57f1421221f1610c6eee7
def B119 : Nat := 0x1579a54981a4e1a30466bd081d03ba0f8a5ef753d391485fddae99383d9dd866c09aa4adb919369e834c3a84539f190dba6159dd44422b430c92b362444e0fea37615bedfb8dee7c5c2c59b6dac3d5e072996d63fb93cbba449697a24d48b4a36194e7894c6019e7fbc275bec6f4e9c5815116253bda495359b43a7f4857dbeea6331769178e6f52c945bae4a242c91c649fd1c558974628a576ee3a4e889c113bc961c2123cd363ef11d6b4b9db2a9956764645e4ead0f613f6e87a784710196a78dd0b6d39ed7e3fe56b8aefdd4cc1b5dc9763044855776d7fed2e05e053fb863b87617c082eb2d182bb91e0907e4d4ceee4b3ab096bc0df1e0484e50b102b77956db9daf9c5d8f732cccaeb4794272602898c8f3e1eb28a04bdfd8ca181eff576e6b16454e683f0c2d82ceeb4e8a223ace84a6e5bc1d6aa664af34455e301e2612d09a033d3673b1ebc9737e8231ee8b3fcfd574251ff6ac81174b35f1d272f3a6d0a364377f850b6d289d34fa8f6e7422e4c65dd35209d64a82cfba90ef2fb3dac4fab4bdc39a6a897bfb0aac5a243897ccc06836920e2a43b3ef874950c9da5e56a593e9d82cd095fce4a
def S118 : Nat := 0x14a4bd3c
def N118 : Nat := N119 * S118 - 0x4cfd0d2938d3d76beb696effd172a9f070f9497a16618bdc386cbb03daa0741af736eb3b0625883ad8e3f0af1de9a7f0fa8be6ba2294473b5956a7540ef568b1dd6f3544a5210b8a5f1dc5156c60c4375d2633eade9397d30d68711445c5fd9952869158c3aba9bd35a9b8b00cb06a4663bba1f5dc28c6b63d59b82ca160cb066a69e606386eadded5f0acf7ef922e66d6b2aa4867ef142aec8f8bb4610129dd098891f3f40dd44d5c553d8ea9f215ef1d88a6bc7bb3dfc66d2eee34cc20e1f608065e3d6f99f83404ceccd3645072abc34b1a55de2e1a34f
def B118 : Nat := 0xfe2b36f18a3597aee8c607b149d4b902df15247bed4f06c480b1a3d2d972a56c64652084a8ca7c1b0cfc5cefdaf80c367adc8b3241b49b68ae3b2f6eeb9fd256a666012cf786f7f0558f8df6b120cc71f98121b1ec916699e571bdfac992029ea1f8d7392e67c45ad9bd875e56600f1e08c3b93e97dcd27bca31d13b071d389571e67a387e56abdf821ace991f4602749cbdc1bae7c921372015008f7153fe217aabb1966afa7633813e0ea52e3674d40bb180384a4615f2f8b6a067b5491822e2c20c4fe05ab27e121344c9005a218ed169ee214ad5038220c24a7c2aabe8f456767769b433ebcff4f383b5f88a89da3fa09094297fa188f577299ef0140c28e9ddabe81dc680975fd0c584c2fe73353c7320b8a03bb2ab1324099e1bfcc841f060176687836d916037e085af7579b23bd8dbedd855437a34b15ad04074626810575d4c8e102f20ca4e51ab349c30dd0f3dab9baf32ca9810fa49131d0c2af42e30c009675bfd3546a460f3b171a36adddb8c5a0a0d16c3d0de587546b592b112f1ee5a15131910bbcf25c39348e01a8c5578998f9c68a457f8c3f1e0eae071362bc294ab24459a8234bab4e8a4c58a
def S117 : Nat := 0xd6bd7b39
def N117 : Nat := N118 * S117 - 0x2d8d3bf28ec6b837f8d8cf994ab3772c2983876d5d1baec5e8cfa3174fd733accddc3ded7a6dcba30cabb1e411c5bd8d714030e21e5b40f0a8c5fcbf664b1df0239dc99b8648bec2fcd8a4406eb9747157c7f85c8a6954eaeb26ad7f27dbdd89dd331f662072c304735dcf88fee6dbc19fe2dd080316bbbf4383b0b9ade0a06714d4a4f61fee93a932b51d151d0bc0be230e9980e0fde434e6022d8cb750bc12f6c0398eeaf336229c2d8d441cd5afac8632be66c0a4d46e4885a80b4c0fbafa80ca8717adfb2fadb180f00e67fca9c24510eacf02bcaf4787e8a
def B117 : Nat := 0x2cf145ec0ec7ba95abc6461c8bd2411109d7c585e85547b4abeb0de7219e9699ded5e3664a222a7fcea7dd78a0ac0fabc278df6ae44ec275a6e079460006704b4d1e65777936a1b7e4d81089654aec8ec5d4ca2e7df1cf8e3a03b5595ae83d69d9c211512afb77db832c2855e86232760d5a682f1a13f23a1679df19677430392d3289262e71893d61c60b25929fe3124451f74cafd91d4e2f08c8256f9d1f1dce4e1df6dc7d477395f8ae6e0b9a211991f7a0b2c1757ab647850cc5a96bf3763b9771a5758fdd9dfc71e06cbd7cad7b4594342e4f384020260574996755200b9e17860376cd8795329a7d4cff9d9ae2a59e53f9b76af5381a440b54de5f1170e928da9465c837746fcaf3ef5fb25a0686f32c16dbba19bcf4ce6d79fe72decd7ef4d736dee5cee1875412b1bb0db5db90f07fb116cbf870c4b4686052e1fd9d451d3f926cc63a0bc0c2babc3b4864816d6f4bff3157c94e4fbeeb5aefd0cec8556fa053366a7aaf8eee5ec1fe3a03eea68479b5cfad1e82197af19a87185954839e6010f91c0f39b989a7f57f6ee336570319255447f7cb38784bf68fe19d1a6fd0c20c8ad0c51abe12e63cfc274a84721198daa
def S116 : Nat := 0x6a4950d
def N116 : Nat := N117 * S116 - 0xa3359a0d70d1866cc9247faf9517853291ee1df8118de115a80eb73360f01c3128f60e24ba9361c2ea2c36b660a189e266c4bcc4c2e4fea5e4cbdc75643b7de516674a02426fca6519abeace736c885d926cabf82f1b62403faabe4f230514a3f43e7234a3c9b6750d6b225f7fdb8e85238b0213ea986d558189747221dc389735a66919c1bc977046f84d517a62127cb1dbb4ad433677c6dbea498986eab093c8d5799cf0d6455be7ba1dd5f687488966187250fb65f98f39ac3c4d787ad57366a523dd18898a92ef333f922328bdc532770a51acd078fa8b1d20ac
def B116 : Nat := 0xef9b4c887ecb91504c4049f644022a966699badf0a6e70b50ca40cff65e6e1ce73e5ab42a3caa77f9c23fc60e9c034c717164003e1d2607e98b77ca7351a3a1d45b3bf1b8183ad3c8a70429fa96abd2681676b17b4a994ff87159750559175639690f0f94910e17adf2a98cdcc20909072ed7b5c87498357ad43e2f156d997f9353c160a3e7334a6372f35799aeefa731c4f9c36d51604d11933e7afd487928f86ef4b092540cffa60127cb76ced1256822e41484c8d677401bf52608ad34538cf34501f793fc730deb399b4eada4a93e3d5fe1de0759080e389ce34f2c9fdf72b9b93b29aefd4b6a282d6af2a1d6a1f671487717a7b4dd50bbbacf7d962361b232b9f7058601ec6f6decb278d1c0af9458cbaa02f2ea6b609896bbe5e4ad5c4ec82a1c516c39d191b222e9f80d2b06d4872e76d638604f21903f673da6df9213be162a300650fd56004911bf0a30b8295d24fb7c5acb1550c5335b043a4929c31b71fb4077a51c61a6c882629b09cf7c8f3d7489361ebe9122398a67bc9227564767a332c6f88def110766c666e2a6bd763f1e8449b1c86d315263088cbf65788b21fec777b15e745d2b2785c4ff6dd0f19be6a5bec21
def S115 : Nat := 0xcbb527e
def N115 : Nat := N116 * S115 - 0x2cffab4d0dabf91df5a491b0a76417ccbeff803156050612391acb80923a30a203c3eb100b360175e7a794931df908313d45d153642b8e0586b9262726b2c78b061727e933d05b34a7c66f7678bc23a143298f1f687013696158b91ab5ea83115f66e15d741e87815ba9b200fd2ee91373b3dbb2b6229431c75909649cdccd305fe912082c66c055061a5151f67e44f48dc3a09d67f34df2d1415cd5172e0281cc6ed75793ed4f4996435d0b0a44c64a5815e0658c28a6929974ea04b7bfae18f0fee1f073fe7fcfc41af1c0187a3b94e56019e7f8dd78371336b6dbb79b
def B115 : Nat := 0x1e3acae12fd0de0f2baa1dac31f3f4f8eab69365880b46c61ac806761bea5e5dd5f2c0c84511e047583f1e2ab318fc73c202da48885954f9297edeb03861b7c58d52d905cf03b9b8c209e26354287636720deb7bcfc32c02036ac5f6f51dd1b55a5239f45fccf52c8cbc1e750db4ce46abe90ca739b2b165af2267217a15022d5b13bf6b68d175ca6a3fb3043edf7252ec18cae84b9a66fbe394a4c840e78023ce076d5fa97cd604c93d28026f3bb616b44f0ab4ae460fe24ea2a9d2a56b350902950656593fb818ff4642a8f574768390e8d07e9e53c3e0a0bf24c25fb50145855d3d28623c7a061b54aa9781f7879c826e3ac25071e5655fe454f250751088311b78e66e1ace9810e1821b35eea3c3815ed517318d38a547662dc307f34f72426e72747212864aa77dcb3b73501a56e3efb8c994a4afbc6efba98217b86b02e4812c0bdc7c5cb322ca655b7f96b2824f89fa3f1aa5b52aa8bc1b9d01e5e68a0dda05a419ec1ac6c9a3d781d4ef6a9b86b8e19ccc488a41c337f6bc4b487d396f31414767e34616a7e86d74763b87d3e39e214310ad9127cef30598bf584fc5af7e367c384ce9b5aa09ade1f68988ab9d480b0a3b2c67b3cf3b0a2
def S114 : Nat := 0xaa30b0e27771c
def N114 : Nat := N115 * S114 + 0x38078be56499810058911fbddcc0c3a087cd9f0433021a64b0c427e5b286b2312620dc2f6d2dd5fab77c9d3b4d31625aa3f48b8adc7151ae2c0a0b1a0392551f3de48cf5886803851ba7754f5b59dee7e5560212442ad2297696772ccb03732f021ae6aa74f900bceef845576d5154fb77236014592a55328602f290a7b98001fdafd12766811629c334989e17b9fbfaf7fd4ef7e00d0737ea0212b7f7349dd379bdda784418a81aa2fc21befba3c28c4a37f7bb426d796bbabfdfcc298e3f91c29868bed5621d4efe76560141a379b72f56f95ebdc83faca9f1fa024ae99f0b33
def B114 : Nat := 0x110c79e024465d400a23ebd138a47e52b498b76781be35262a3bce9c0fada75b0c29c40ac0c930db00aba99ccaa26e787b3a20d13bb5a7c92b91112ca0e16144663501d997d037157be0283c5d47a03d7a2a2d258e575a50ef2245e64f45fc948860577ca86f1f6f05a3111c983a5f422bbf47aac400563174a4135556a632c6b305f2f561049b7109f299ad837ec3b7bc10cdff9a7edd9181668922a72f3b20415097f44a7edf1eca3eb846c09ddbc058250da771d669f414aa9cecd825941a04e06da81a11602f9e4fc0c03675aada9f55f779ba5ce293cbcd6bd343c481b99ed788f25726c76eb49b8e4ba3bea1946f6ab26dd87c4113e8889cd2e6dbb46ed2c6433b2266116b912e322f2b071ef3458b7fedea219f3e1f0302fc7f96c732fca495d6d5f16f788aac3d8d1e212f3548c1a41edbedaaf0224030af37ee6a443653a0fcb41eb984555861d8d863957860be037037718a283dc546bb4659857c3c4fbed52110d7c944966c43ab53d8fff6aa36e6341c49c36a30da8c7808458a499d36d310fd74e7e4f338b2d12b5b722599e712f1a367daadccf7d620797cc94011d3d73d7638a51f4b654d3bde0ebf03e0dcea4277c6fdf9e43988b91191dc19ee
def S113 : Nat := 0xd6842befa3931d8f81
def N113 : Nat := N114 * S113 + 0x1ee1e39cf34ddb1ab9d49c586219835063f5f4c586ffa7b7a6079f907ca2319ebf62bb706ee3c2d9ec5efb8ae8b5f561494e2824f1dcae4e07aa7655ed365ebaef8444eb6b5d33df5dd13bee8802320867813f1d712ca2d3565a1e24d0e59fabbe28a0ca299a95b2439f2e8aff3c0364ae1178232ade59ce16c65008cdb1409032a8682f70f8a905b4e29fe6d88f302f49bd99551101d925314592908365fb93922c49c1d381cf72577ccaaad56a7aac91c4e51228e66bc382049b02e485c604eed6a5d192ba2fd694fef8fc4c4d65a23da4cd75ad3c6143fafecb5ce6d28d40c2828bf5cae
def B113 : Nat := 0xeb8403807aeed05a901f4fe241aad8e1ca63ffec411bb862d005bc7b2463d6b1e08e969eba6e578882d4090e400dfbc233e778c030f32040bd2e1da9152f8fac207cb3795db9e22b094c637877631503116fa23919472279213eb4cc0be0c356277c582c99309067c395ded0dcfa8465f93956c5175fbc68d15f94fe34bd5f75420816c3ac815d89287d22ea046fcec45db921a07b5fdcf584b4f9a41f1a9c05fb4bdc48b9bdba374c100acdd17a56264b9487fc73371899ec0fc10bf08481d4b349a36921e72f68ee50ccd85c4955dfbdf00b1599c4302927c68ce2758f1b5ab675cb42f31d340b50862d6c07038455b06df35da90be63132fcb58ab3445aa7b23e8c980e0c311c7774f4a9e1c8034a0f28720e195d7cb14c388e73d3f658aedeb8314181cf147ec1cebe394bc70b411f0599c1f50f8dd43b9a0afa9febfa5ab780fa4d17bbb23b28cbb7a1071e0f4ce96873d325ff83907e56048f5ad12c11dffdf5a539956f88351778137efd4bc4176b70ced5a2d31dfa8db9ad9ea1a46b0b9912c751eef0e83b223541dcb00bcb3d90f8fa73eebaf5f89600c0a2be3ec8136c5f50c5874f8534b3dbbaa0ecd0da887569d9e5bf0f8b140def2d76c3f82f20fe8e1bf0d0d0db62b51
def S112 : Nat := 0x19723de
def N112 : Nat := N113 * S112 - 0x468ff461711afe3e3d1241fbe4dd643094642dd630b7b8d12f4aae47be08ed8bc989dcaeef508965bc63e2514fc90da4cbfc37e149f7d48ab71d4a47a2a18369124bfedc737acc36ab9d0d5811b20a8b9ab2a1760e164e8342ef52e1b999491ff418779c7204c046c1a537e5fbb885d80ff7900936ae17cb3475e9ac02233f369e0774e48749c1d57141f1baf3bdc0a041caa36cd23f63ba46a9eb90c930a07292ddf602cc4c27cf0c7f02be8c8ba41e22e9a8a46316e08ff83cb250fcc909076b4137196106d849ba41fd7db284e6303602fbccac54bcc3a9e95f3aa7554c90037d46b2f11751
def B112 : Nat := 0x1af541536a21c541edd2f90ddb51203877311ebaee16a02cd835b994467e292018c5ff4bb376e3d00c823eed728981f02c16585f0ee5b9d4756c7e8af80a8b4e0f7fc57bf8deaab1a34d9b802463748f3ea0173b7329ae316b22b6328578fc5bee7a341f315ee2df5b7843b35f666e4d3b059f63881a60ff281107586f422f62e4d375132f3e3695ebbcac12a6d0d50714a04281de90a7587b503a5e82ce4093bafa6cdcc8d8fb389bdab9e16bd8f6b80e3f998adf1e15eb9aa8ac1d57f169b856cea2b89a171b52bd62f392fb03475e41c530dbb15c9031ad3fa3a676ea5779341fb16da9a2a411124581e0f8dea422e3832602cfe596fe929872f376118753b0a35c305433a8ab7b6d9a65d0dd388539a90cb834c16abc94f92ed8dfee085485b809cbaa33dc305d2cf0841157e3d0436eb556f7cc9a8a9b5dc545b29dd57b57baa2b7df0563f7f2cb466cd22cbe49574a3ed9735dea96b6ed979c306206dcea86829d56ab411b170356b3d6d9fca699a0a3f1acaf4cb1236bbd7c518b5a0cb3c9d9b32d669fb7ef29839a92ba7a03574a238209d0fcf5e3563ff8acc7eda39e0c401432aa6c9f83246a2c32ddcbc347f0a75863e1d9b304a65ca6488d9b7b92bd70b2bcf07c50cc52eb371a7f
def S111 : Nat := 0x6239a96
def N111 : Nat := N112 * S111 - 0x31a6b7a6d5be45dfc5966135e41bec62a2313c50794c6c058d7683f89d682c9351b67d0d1a4579b810e47b6458ed4197341eb0c5eacc7e33dca25af92babef2510a0ec755d96ba9f01e3f978f48c4bcfb274db2c8aae2c6b81e9b5f83a4751548d180297a777e67f0f12448efff72b772cf55cd276a9f3865077b99a3f01dc8ff88a3c5a7c93901463fd79936dd5a28a48d2726a83397719796848b42fd1d39b56a59ba4027391e1d52c56131525c7ee317622839904ec91a11cc389db3793c3c3094c0179a3a0ac40c0a9844872aef850e0b41e7324711a299758baac8ae9c2d527327b7fff36ec7
def B111 : Nat := 0x21141e8b6fdbaa3ef3a6c556b2aae456a7a8693bd379ed0f135a9b2659d2d91733dc954123672e9d12cdfbd02d98cc677b968ea352564c00f0631f9157f1fdb485ec3ad6db529dee554f78db575b8d8294f136301fdd12f257db2bd2a4df4f4f9bb4feca0592eb9655d7048af5be51f892469b985f78b97d6a53f887c1f8e4d94d86a7a5435f7e72ac938f96ca166304426d68193b5dbe927ac2f044c26573204e9cc006a4a61345ab8d676ce39aaba54bfddf674258c22e46bc1eaae8ec62484c2bffa31b45650da7874cd5c69fb45b07f94e8326974d2466516d9a43ad7c1205a05a84ca37feb520ccefca4ac2fdc9c97a7c7d4039595610da0e953fe7e6519670fc5ec62960953e3de19553156d0b3d5f85702836a848b552ab2f18a54a8a01faba588c0487ac30a265d55d42b2c06d304ae57baa63e72f05a6b6d456678905f9081cfebc837e9fe1c340ffb8c73fb683abb40f9264514a54380224ba7f69307a9fa1a10f808b9643c671c2da555be32545a8f2c8e8b2e56e789aa608c9b6ecc3b594af3d385a087be01f59702dafe0124b66b58c9521d723b85f8b85f0f91c4ea68367a69da52f3e9dcbd29d2dfe7ee51b76bc7159e320d68610c983bc782181e82d6074ab30359a47847d14cbf0eb
def N110 : Nat := N111 * 0x2feabf0 + 0x1006c300936b7c629e761775dce4ac20732aa125797ae7eddcc3141f90749c0c4474bc5323564eaff5371bfe3c403c2e37403b692bb004b56f4a176f8269e03d3eee5dd45e16ffe709f5b7b3f59df055789a2733c4c27554475b19b8cc4ffb3c64db2af32acd8a2ee1e7f32355f4c8cc1ce72f32575d8ecfd0cb96a759d2d4f001e3a272b730ac55ec2adf5680d792ffa018ae1d56c767cfb458cc95581e883e2ae599138abe5995d327636504e1cf5327adcff2ca1da13d9a765f326f41aa5a63949d25acefa79075e74dd5c52c373e5fc772526791efd4b91b9fa3d3c5faad0450571f03e26d577fb29
def A110 : Nat := 0x1e902138040d36d8b97cbe2fba3d6a2e2ed8065514c0fc7df51760d302560902f80f54007049dd930aac930d0e43c01a4736378f44b44df6c093a8988189059f511d01f87e0f7b8d52a19197d9324b0e5c497a18b6fbcdc450139d1017f6fb876dcd5e52f25a39241322c5d2987ff7e278e58a2d9c78f7b2e27bb69d486536fa7f226822a8bd1aeaea6dfb0ab227441b0b87cba0b37b796325974ec9f2b6b6680ea4bc08d881a0873f66f48da329ef77c15c5737be1365c0810fdfa2b5a9209cc6a481cfb33ae1bad04656eab8ff703db00e02ea101af0db6576d85919916ac89b83d514c77e319e12b7315406150809e007ac30d760f4af25e4aaebaaf1edf35a18ef201b5057720514686f9773e2bceca7b77ede63984106bddbb432c5bfcd6c290312dfe2e3b3c5ce9f4cce67cb3e78c0dd8f60a6914e35f79369bd4f0e088d7d7b1a52ec4374327fc24dc64e2c1737d4d0c9087414bc413a68280f4f7425bcfdb6cc5950e49196a7e9942fab822a4ee2dfc8b9201f47f1c1d4ec3590a7d7ee68ef2bfa24a0632cd75d037d1862afd872532148a0b52606c054e4ac09ba48ea3dee84719aea276b427431eb785003e8c0b421c3f1d309abd42e3f53c1e64c2c7150525684e317cc39d98a9bf8f0431c27c3d85
def Y110 : Nat := 0x10733d478f18bb9bdea76f12407f1f4196045621f129de5af2a3b0dcaaa21e8dd47229a908387fe8087bd5ddd5da43bd6f234d37375127ebe1d1c7e1693bef88e9ca1b7d8c34e7e1d8b8b059bf42b29225a60398f4432f5389203f75ae486946ed7e91b02dc811cc54484531a46f9cb28d792877835add019f081b5319da96042e16134470698b2af2bb26f50528c5cac930927385af1f9160fe320eb9acfd931ce94d211ddb381da8088b7ae62a77b73aaaa268a937c05be7a5b205716b42de558bb8c44f595b10a3dab76a101e5d4e83de3267b1d7c0c4411efd1d15b20bec8acd77b6b02a4f676e8ef3c36028fb0ead54c91cd58670162cec1267e8deddbde6c0aeb1d9f6b9a463508896f934a701ffa1d0bbd095e2c82b393ae712d77628fad6077d9c3c297884fd4fad224c6b82dc1d24766bc2e5062a388f60f7ae5b206319d09fb8cd115115047f252989438fc9d7dd9be44430c2cabfaed67c1f33b3a6ccc7f453abefeb31e4ebe96b93c8b1721af57df694e93cb745808809e54fd7a9bf761eb74cbaefaeae2e1d481bfcf3a48adf8b972716d77bdcaf3fa05a52ce22111f2c6e8859f4edd36f0d389dba052aba83d132ac6570860bb9d67b96717e6ef4da5ecfb46657a9ab218e40bcdd0c084777a7b
def S109 : Nat := 0x10120ec37320f94
def N109 : Nat := N110 * S109 + 0x2eec957e2dbc278cdd026289bac05d7a0e470d8375668393dbdc1aab213c3ba582ce6131cf852389d8178a97fddd9e2de9147f53a8c506a8f8d72c881954a3b833670a18fd2aedfd767d4dcb5e5c7fd058d4d006b6dd07a9d518975a5b255d7313faed3938d9940a4bed3335d5e24372591cad425e82cad36f407376bb68ac400bfe1ae128d43307467a546deeaf108b1984efd353949e5ca79b48212a94cf85891af7e18a1e41858caf1589193111eccfa3e379f1c986a9e61ffdf4b62bcd4163e4d4da837f0de41649dce6bd20c9630aedf2dc1e05fb753539102fd58581e00e589c634891cb923f7c550eab8f
def B109 : Nat := 0x1ebaa15941682c3f5a6ddcc5d4585fe66d0d82bc4004696dd2bd25b3b466c9c5486097b80e607b775868707de04cbdc7ebb652e64e3c36f36e5bc0854dd1ef0a96391f3924f33fc0366c7ba86bc43bd55d76674db5281bcbd4d5677d0aa7ff478061adce8de5e501851b5a934b1a0dd44cefa9bb861f29c5f4dde9d2d69b04a12d330fa03bad7d69c4933b6889666a605e2a9c970390a85a7cb80407f421ecfb5036a586a2b86afd95e22d521f3953cf2a73cc43af88c69af437a7658d9a72e71f1d48be4ece5a718dd99c296e19659f03ad103d805a70fc8ac2074afb4f33c47e03a389d1cf4422e44f0b1bd530369aeceb92b58088bbfc2c346db69656b81a4e648871d0c5ded46bd242103232c2d9e559b3fc18d6ae5731407e11d94eed49c024d683134d81e6dd88b583f9422835802d0873bae77c2a412891b0d490b13c14cee63ef322d8d4617ec26582c849efa1de0e0a0e6c67db9c5442a96e3f2236518eeb783b53a734179e05d9ec8f9a68b7d593d7d0b4be6982fa00b9d2e6334d9992fcf6fb9386fa5e0f9a85d86159c58a80dc06acca6a4dfbe0b8dcf81d289ce6d7d99473ae0b3b37316b6a643211d80651cfe73fa512ecf7d98f1518bf7603d737cc16615072d53874d3e4a6cc8f1e4a7431cf6b36a2e8406f17c
def S108 : Nat := 0x23d0
def N108 : Nat := N109 * S108 - 0x9b4a04d9861cfd0856227d138ce72b9020892ae30e133cb98b0b4eefa517e5c157f16a00454bedf932765375ea1201f79ae354fa59fce8c91351fb7a05600e8c3ae480ace7e17f1f836101e43a890e6ca331920c95b91ca392a6f03051d6c9b78bbabb4c04f518dd1df0a10956e96d5ce511299317070320003318f82d071e0cad74783ff5c1cf5e0076561d85309ef183998054a26a21c8de5e22f30f389f321d6ed195d7d6def1ef8be68c16dcc6e93a231811ebdd94a9ddd9013c102776a63cf6816adee29a308cb9e43291bb4985c2fec19ead87ed95679df0bf102467e7d5dad0e8f407da5393dec199a0981
def B108 : Nat := 0xc768b611121ca2595b830f50e18084face99d4f91fb7701a79d06be2e436bbc8f2672d070c070a29b7035459d4d1bb1db61990a3f26d4d3833e15003cc75a3701423df335bf79884c3a77fa338c427464a9dcadb36d459285e9ca8013acf9bbcb1dd69897c1a53a2b98a0066f86bb7e198aa97bfd98c74ff431dd61717fdd69cab2be797e8d636dd9816d99f9ca428deecf177aab18da23689996bdcd8d84da7b45c022e96710fcc26fd9f3e3f03c4e2032292b4c0164407f1b133eeeb77c78b83cf0a1856420655c394a5e6adfbf75a7bed56de58f174263abdc3793aac28edcf099cae12f89949deed0003a3a5249f235d57b5a6a0e5245a15e46b59dc00c8b826bf6abf29c45bbf7308e09078f55abead3080382a2487cf62f96cfe5bddd9e0be2b1e6dd30ad6f0645d961b7915c231b6d07e3860ac1fc16bf7e2d660192bee8a91fc312405eb69aa30953f91f41d55dffa7f1823ce7cf1eef8f9f9fbeacc08e89f9ebbc6d33a5fa7accbbbb4d520a0f43b6e818dad13f41496b6384d2b4f350b5edd6df80259a6711067037e7ebd30a082be6dbd4a29b127adecdb7d073468778a2afd1e7b41be830ce5a63d26c2b591f29e425ca98eadce2011ed6647d05eb638227d9bad1d699764d11cac18c7d697e9744f61e37a54fd10e97
def S107 : Nat := 0xd493de2a63
def N107 : Nat := N108 * S107 - 0x1037eaf8ef3aaa7c70fd090b65328c9813ebc83168f15fc175da5dce1e32fbb1dba12f96670853a947f0a056fd7d51b110d4b4e9f444f6626ff0a2093f65e7d26c464abea93cdfa325bf3d63f164fa0dc7bac7393a9613ff2de5291d3354983a9727395aaec2ab68e0bdd139d316b34778998651a450abd428b7c11d70a008b250966659d1d671249e7eaffdc93b6b059c17fb4f9f224a8a51ce4078308ce0cd656585799ddc8f196dd1162bdf17c4ba8fc8fe9ff35aaed0096a45bfc0db3559d0987d8628b91baf3b0fa34c0b7a1186c5d2ba9dc60ea1ba5d0941910e4fd9c7a3fdda7c4f8e5e539d0a1a5112b256cef6a
def B107 : Nat := 0x359f80de390162a35a0d574858ba9be6d62074897946bf4b4484685dfca7398bb418a8db8cc7d013a1f69424bb178be079e55ee272f834395781bcd5e7f9079af4b3b22be0159b1d092b8ce0561072788c9aa20205d9d37fbee0904dd19073a2357d05d32a54d62072863e1ab965f6577d6440423c70a069ebaaa06f68f3eac98ecec4a3f3f9007784091b19ec948b5707ba5915d8150ba80136fabe54e330d42cc37992e845d449bb92b44ce1ca4a7a1c8257cb8200b2721ff2e0e2e2a904abc0bcd9c13d8b45383eaa2e53905e96061f3f1dfe457009fc9f681d48060e28ed753def115e5aef6d00dc13e890dadbe7384562d4037315e8f1d24fb501eeca2823e4505e9f2a9ea7f6216195f9c173ce279d0f15bb0cab2447522a32a67d9e54e1a8213da0ed532abf0128e51fd5d92b23329bc624a372bb246ef04b6e914d6dd1ee475eb2f1ab2622dcedca2fcebb4643e84639a1833909601ca3c8163c063a4ebda63b8bb99ed755c43aa07822d28683fc44ecead74d702a28b285e7358bc9537e96cf72d59f534b2aa9112b81c6297d59302b955845d450626ce57cd65d289096b1bc35198e53de1ed633a6c36b5823a40bad25360a93ecb9b5684924bf4febd27ac381b33d3d7bf656ea861e07d1926eae4893d2fa754c64fc78f18bca9c03b2
def S106 : Nat := 16
def N106 : Nat := N107 * S106 - 0x84cdd1c9a923ef80892230efc839462b6eef6f1f6b148c1b16195d88f1bd22ae1ca7210b9331225dbe6a1a54fb45c3f1396287180d315150f6f9f64cdc98e9a41293cc6d94636a89b3b7e081c7960051c8bafd1440c230569a361e6e88a60dcf4a83d0a9e51d38ac9b11a277ac20a5115e9f6b3b0333e1b32156ff8f0a39489d73eb128695b92c7f7995cddab18a489205d73626fd1898422a432c22dafb90beffd9a638e436d1611b9a5b6e19c38c94a5d45acc46571d83c5afec91d18ce061f550418b7eba4fac99078211229d49c537108789198ed7754a96c0331978e3cb0f631c2f905cdae9c95bce099d2764de63
def B106 : Nat := 0x35c85fb6e97c6559eafb29df62417286205b6e597c71eab7eaee6bbcf9bb90546fc1054a0534cb4afb6d8c2277549e5b5d3331dc3bb0d303e5322d05813baeb19de0238ec4d456ae0c52d0be375940a067030675c5a456f94545a3e2042b97f4862aa4fc1fb921b3e00d922d0b2f030563d81f24d35f1340bbc27a63c3a6ea43001befa06fee282fecf36093d872846c1bfaf07a42af154cd4cdd0284088c35e8b2f34cef57a42f07224e73f4dd68d43d5f494fbaefe9654a09a1fd03702a535bf2e70fd89fe80a766d8abab2473731cb3e9b8e9e46a25e2778daa287fedac79947dfd8619913d88911f55e6e85a1be5c0862853b94a839de3dafccc72e07c919cde5097820895f18beb9ce216e18add59e0420ef239ae321b6ca9ae7bd118a5b8db9511bd8f47df7aafba8e8b5f8afb0b94f95fee22a71faf02a8c5114600865abed3580abedf289b18426111e8ac5beb2a13e78fa30ae73876a9ac9e1c8d1b7062165d65ad29e1518b5249218ad7cfb19a2dac4103232b0cacfdfd21549a04ddd31303d8b692aea40a9b661c372dd6e6f39f2fa947ad8b73245cb777e9b00d295cadd4517659f57e61e827df741048445e0884b45e2346db5063339d8a999dad38ba67498798f5e261138e7fa5916ccd8e4ed9e0f3a7138187c07e8be5b0861b292
def S105 : Nat := 0x4629ac2296f9115c
def N105 : Nat := N106 * S105 - 0x1cd7b807482fa4b729342e7cb9df1af4fd8c608237c3c049242f289321a38457cbb53e67a1822f8daf407579530deb4e7d9e2e1fbef4b1e85aaf997f9eb3719b35fbcdfb0580d5dde103d9da71426e737cf0e8161015d0ff2cd924afa4b0fa0c6568c46072ba50b3b0de438fcb327e7820a985771573156275788bbd73607286b07a8b8b5b78b35e0fea1fdc37b02c7cb881acc6093bc5855e517820f83f74f3a74cbb3adf8a328ed9677dd0c7a88f218c961a027bd79f25c8ae51b1603af831e295c9ce79c57b31240e282883b2042945d5d39204e31d4173bd554ae59b9adba5d1926958b95848a57d996c2cc030c68b1b56f21df
def B105 : Nat := 0xe6fe4528cbb317ec10dc8650389cbb120fa9901ee6b0c61c7f73f8598cb143c3ebd502be095d52ca7980c6df9116745e17e622356a1836cea921355ad1fcc79710897e598a6ced52c71a060416d11cda65d1f56d4294dbe1a01fc25353968d02e889d2848bd8f64b902bf423b7d565aa60773cb27d50b4adb8ee610705d1cdce3436c95c2e5dc2bd113fdaa6efbc1a0f344bf3130b3dc79d82f796a50c3d41d327014aff204ec909d32e9c2535037b144fcae0a896d732fae7e8cb6ff21538a38b4c1d362c4e2426a8cbd75f207b154e7ecbf354a683a91660394406720b8ff6056e7594a841d145b8f18f908d764ed548fa1f81b35b5f0ece355137c2fa68496d1c3ff3e259eec7184e26b1c91861062cbf0ac25bb7c20428f79c9b6f59dcfa890d67dea4171977696889708904f7240b84ebf092deb6511ae77bf3ba981bead38de012560ecba3b54cc69beaf3a7bd51cc8dc98920ce2e3f6457f99bfbb11aa1a596d619eab2fe4ae25fc7bf32eccfc0559bad431c402f827f3374370a4a97781013512430c08c295ac04faad24f3b5b22085ba37227bae7bb172d10e7c829a443a0464448c08304df46d656c36d68c68804c547cbf7cde5ca20f74cd5aa5cfe85cd1558cb7ef9f5bec36185ace237ad2ae15942b80527c646b55e3d76659226a151dd6f3484603d15
def S104 : Nat := 0x2b7122ce09c70a4
def N104 : Nat := N105 * S104 - 0x6e9efb9826c5540424d1ae3289afc511e3d23c679c0f1a71784fbf72795ba7c4eb80561bee12dbb8f132182a4bee6ecfc51e407cd5316fc402e23dbaed41352ca0daa8acaa22f220bc5de3d60dbd04dc79bfe04d1eeec5798a924f01fd5dc07d1605ccf997b80f73c45fe470bbdc1eb5ba09aaf2522c9319d67292b3577f1442e56a2fbffa75d02469f2011ae392e4dd7fe2160d0658221b32651472fdaa3c38489c77f8d5d6dff837b844f3d416474cb04a10716cd7080bb4dfcdd01b42d305f6eb4696ba6cd1b6d206ce19a4e39317cbe3ced80d1cca6da7977f15843d2343c70187c01b8751095af39f0f5b0046505d7247713237f591
def B104 : Nat := 0x22d2cabbce6dd9a148bf2d0dffafb62c2f28096108808aae9a2e5dacabcb8a4cb42b512ba1c86ec91ea449021f1cd53ee213410834928a14052b128007c6c31fd7a9e330263e42a221c11387a9b4beea00c1b77a1839d23cd7e47d5888d280fc17f8509a8ddd02166592cb2627198c9219664e001c86ca84ff8d07f85d4bef23b7672528b91098e8ccb53c990efe2714f8bcfe05618677c1dbfa8327cffee52ed9b98f5435e9bf5614b8acd79f5471efda12db4a8a6f469f97a418ebf90e0b863431e2ea6001ef63ffaa67e6040f10183a9ea4a6300b277f9c4bed1a2ea43fbd98bf1acf306d22a4a3bcdb1adddbbe805fdcd885666a3b271e87da274748669b538ddd8ad26bbdcd3eb063dd4562d2faefd9a957e7d726fb7f3533b8ccb12c8483b82afa95475a88f47c77640bac67a5b44d9e1fe1062feef8374928b8b6ca587960d83d7205b57635bb4ad92eaefc5c9b8499a41c18124f06920d6989ae754b4b94d8202345be54d2a3907a655d6f27095934637a8de9ecfea5d9ac9b835c108d2c30fdd473a8e84441cbe8a279c110e561fd09cbecf333c23f123497856e4a59f04378677c7f1d04781822a3abad36627132feda5d537414fd5202a10f46faf782ae81745274406eb5e1a6bb45712ef8fcd8fd794f473a505cfbd01871942a184d7657d7821d60b33a2b644561da34886
def S103 : Nat := 0xa1d8
def N103 : Nat := N104 * S103 + 0x28e5019150c2a4dc290c00f6bb77e093a6ca0928619122abd3d384d8d7b17a9a8f15be1fcf7e42b8814fb5770f177ea207012d04df8339259bd85f9021e62a9fe2d466fcc09765963706b1c57cc0ea1437f4f4cf03067b1acf1d7ce544fb35f4977318fa78d52e226f63d6e3a73f020bf321623b6d4ada371c0cf41583c8e681644825a096b9a7c3e0df59aa1b9e08b561c50371248d07d41bb672341aac7bb84d14825f007022f7cb3a0d4fe837790d1d41713e4164738bacc1e7f607b2a82a4a148ec058e8538163e98a4f0af97abb48e35f69c22c794c1ac3ef409207f2c8465a2be03810e766f3d8b08361a290a82f16abfece82c8040223
def B103 : Nat := 0xe5d4fe531823d0eb3ca77ed687c20ea1c7d72aa350cabbf53709bc4fe26e23e4cf79884cb8b4a79ff35ce288f38ab2f7482859907c3df966043b795bcf2b257f72d894f8334a5edff1fe06c5511f0e36233e9a88ae3b2923d5219d790e50a3d306c5ce3cdf0123fea3ce7255865761861e5d25bdcc7d94dfdbbc75de7fb23baaf1360427547b72a8633f4d7e8298d71037d1434d8724112f9b8ae3c76a9bf25f920ec2428f08d8eea020b237269ccce8b211e9b002d3cd0280e18ead994049665dd303bf5fae8733243defcc9e71259ce754a077939ea1f2f3781737ea2d5dbd70e381b6bf13fa8307febd7f468e93260b0b524442018e1a374289cc8adf46975e3e10c01bb96526836bc90e04cdf972dd253799f9b76fe601ec518d2f458c3811f62504e24cb81b49e47529f7b27a69d53325168f806221f5f6e414af80cf27e2473a601f9e13f20b8d24c91216f8b19b7be19af7357108017d9733424efa1a1344d3401a050bb0ab6fc3db1f0838c6c91e2f6e440da3c7060ad4b82565418d0529941bdb1a54f6dbf8e2a60f6e37ee387669ba4a8d98b86798069d65117b086a05cae17464477cb6db1ecc732d5394fab1ede6b94485dc857bf25861356f3dd4485801535beccd32489bcff120654a105382ef0e0128e57d55b388299cfbebceed7f9190fc225eec0b373b5a1ffe72f67299
def N102 : Nat := N103 * 0x1491 - 0x6cf01a9055549307f42cc1d4bbdb50463f7313f7eb8e98a9c6dca8c0a472452cb769ca1aa2e49e409a08af5076ab7a29ca9e98cb638da5e60d00dcbbce7579173b8d690c0ed74663132718375b11584d507c2a6ee94e42c9452c955768c9387a3ecee79678e95805f558fe2fa3ba415e97490e9c56ed061f615db2ebacd07367290fdb85c45ab9f26196efbb6f7d7118dba56d94f98cd7eac4e4b171e0190e0bc1ab5d624c922a4f38ff86d0fe13888f80b7ec04ed90de4dc589b60fbe2047d30b23d737da43339810f1e7f7e4e65a70a11495c3d4f0abc738dde128fa9d4a259ea9dc64be76760a52d40c7148874742d5fc33a4ce290d937ffba
def A102 : Nat := 0x19b6b19208b685d2556ecb55a5f394ed9cdee3d93df652a21e25d7db746a973791cffe83b010ac9f3643feef978c07fc864654551e577e6ede9d8bab0fb745b964d8f1a86c2a94f7f086d2668f743abcc416456d5f000c30470f2fcb8385ddf424fa57fd1e74fc5a5bf8c7f0a1893e24535140097a13d5243073494bb76a09ce8664036290335d45e44f49a9e7ae2b6010c129725e6db0a76b3f1edcfc54beddbbec1960b95072192698942706ec099f1adef1035faa8420b0f01fa46e9b56e8a9d9ca9a72393d5eed8594854d13d0ed8fd8b5dae527900ddca4f14bd34bce77dde38bef5b201d6249684f026ebf3c6450ed3d03a8331686424608917c2f414bcda4ce8360975b3f1e7b6bb208ad9fe29dc0ba79d708c7eb0f486dc5c8881383227e3e7441beaba7a7a107577f0cc580490b84e4c60be79f4764ddbd8b06aab8fb8984387f97b69d263652e7afeece8c7f83e12c6e48d92596e4c7b728af2bdd63335828f6dbd83c667a99fdfa67494cf8db75f57fbca0772d0f69cb06261316d3c75f5efe554720abc314ec42aa186c630a8baa255d337d29628b96be4d9c462912ed3979c3bb7a57d1a36d7e23e63b8ecf37281127a7a268dc745f4df5fdb12a4958d8c2a2fdadc43843600a7378f1bbff526bde077f53302d360e2a56d4bde972953928709217faf03ece32c5125c0ef0ce9fb6
def Y102 : Nat := 0x278ee73742aab3b5052e3ba6ac3aaa25b9571f1660fa3b9c2d5c0ca353378f4a04bb68ab69c0dcfce0893026fbfbae46d0e84b3660f3febddf6ee9b53ebb7a7ee9eea997e682376d51a048e04a070fd5b3571331d887a974024bcd7ec9d72a25b9ba711483022f3953fdb568e842fac2ce54433b3a62c08fc46df4ce95fb1527c13cc4658f8fd8ec1ba38d2364f296d6d16c234a0d33f8c159882ce43891d00f819234bbd76ab84ce2eb18a1c52aef4c9257764833765afc805b32594eaf054cb38efe3a93330f9918c64555e10d8d9ec52be89917ce86c54f4019dfafcdd591e60824d271fb2a6cff784ec7151aa7c11379cbffa5233e4fdc2481344e6645f7282b2d3deb9236166df8714c24327bee2799d5b3ee14a92ffa6e079c86e775323415a67fb2b8d1e842909d89633a57fd5ac29dd2bad170c3beabd2a7c40fa6673b3ab0bb06b8e0a54889ee32bbf04ff073f4df5b70560e01bb5dee78e84e804aa5e987930ea0ca0bfa14203aa9b959260f80c703d0e08946c1135ac2434fc9a8d62cdc2fe0b094f659ac8ab41ec4658df8f65b2632d64c3d4152027ab056f29adcfcef03b20b25a76a6a469692be034b3978fc799146944bb8b3c58117fea1b842d34edeb029739111140248456116d7e321300028fba91745d4e83f004cb1ba84672a88afab33eef566804d514b2f60414f37bb2c
def S101 : Nat := 0x41e0551309ca2
def N101 : Nat := N102 * S101 - 0x1375bb4d563c3c969c489b1cc1d6ea236c6b3c909297bebea08669fea0a367d61de99c47bcd1477f6bcd2d634937c3cae18ecfa21d8dc7b69e091eca171b659b3a863dd3624cd283099daae36d0c7bd1cdf086326f2366d576f81f4835cd62ea82a140200fa67768d906f43b7ba7b4c23620970e520f7e09ff71624bec416da0753d23ffc90b1eb5f065528a9c657144b7cd32d4980f8bee93d1e50e8b7945f2b2b7c574a9f5d83154d7093a69c260ba724bffcd278bc23ea5a390a289df60858c8e2f7c33da83347f2b47753a49a011598d8b4731bdaa26fd7b8a4ac9bfbde061897e39303c5af22b9cfcbe5927e0c1e269c11e3f14d3d0c13de764d595
def B101 : Nat := 0x14cb99d6dfa7bbf4eb83aa9b07a33bca3bb38cb569d6de5891f6f4155be639ae4bc5b2349bf29753372d4b66d84c03611795b4e6b3fcf77fef29f2d7b4aef6743d8a7a1cf30e0c7263d299bca2f2e360fec454ed679f9e84dbca6d64f87241b5fe78b19d6634b9c6241e5a6d33a49f25cf79c6b67e9d9ed54c56b3a2bc77d2a27a8a12091f706921d4e76ad029143f7c1b563ca0baa94996a9374b632fd1baaf7ecadebeb545e3760ed97aae45b48c9d25bf816429ef64ec59530782effaa60c612cb9361b91d985580fc3dd4df4d0f9f99eab60baea2dbdb4b43bff83912cbd493afd115589589a8d5f3aa1a5427dd6c925045ba8db6ae90cc6944d777e8ec472e1a5bc8724d775f7e73b432ae5f1960ec4d9113c4a24c13649f9402ad0137f10c27087a3831c1fa91695953f9b2adfb97d4eeca7cbac7f942d0b52c51992134f26b6accefd3bae4a2d9da3db86da5959c8f616631f64b8b2b34997e1b5eedaac9de75a963a3e0f50f75019e4e52c6bbc6a49625449eccdf0d1520755726d2f9ccbc5acb7025556a4297579a1c9ba180aa2f0ab150ebfad26932e0950995ca9dd5d9fb4775c679e697a06b718d671fe295bfc8da6bfcd0296d40257282649189659d4d7d7c3d6b203e210b675369dae62df05e9a05f3292ce17bd1d457459a7ac12551b5ae2610aee0954b38749d39efe2169e16badbb51b95c79
def N100 : Nat := N101 * 0x32bbe2e7 + 0x5aafe3d3643be42acfd90acc5b577047fbebf404404d7c261fae286d612aaafcd936815edb2c0ebd106d52e128ea145bd5501f0bae22607c6e0dce6c8223d96868342a8a1eee841a9ca234933d013dbfb4e7aeadf1f1b57ae5a6bf489f1746be7226954456435c8e62f97e5ab70255851326a2cd1aaccb11f9d8d7844fd113cd68c5687abf6f8bf34ae03d08e35ecb2c020454c6cd531c5eb5942c3f979ff4eea5998ddbea9c36d9a424f40649819a1d54dd2a0d99ddf3ea5215f9a4a4018bc2bb6950e10745787e6fdfd9cf05eac831d5cf4baff352b9beecd74f149207ee71a68c20ade6c08b4734624d826227cead42aefa48ae4434c31fc9741e2c87e3e
def A100 : Nat := 0x9394f77c4bab422d5f795b4e287526d4beffbe932a1b818428139add27e45a0a5633a0b770aad2d4e9968d2e5a87306e0a75008f6576104a7ccb8cb69033197e56e062671bd3f8bd0a9680af3d265f50e06d58fabe4917cdbe83300ce3fb7f5b93d647145c39482c4efda7813b6980ff5d965ef01b0a9adcde22637f914c2ccbee51c587f3e2f462dfa105759f690cae3ebb3f8eda7b72b2458bcce878fed6c32969a2d09d774079084366038f6f33e4c1ff5e16c31d75fb926143af84fd9808cf2ae2480a826f38d562fc5e9a88bec428638afbc461e1611e4bd83018f755bb84083616c8e01f857f052b34264d334fcba6fb6a7ee00582232d7de28c641a71557d1a546ae36ddbb06047b3918426cce3745c2c6e55cdaba1ec977e6a3af6d1bc99d938ab4f94d2a0ad8a8b0e5da15f6b4dfada9aaeffbebb49efad60873001b9c7bdb86af731565a3d9d93c3ad55d41a911a0becb9c3fcaa49c27c359d4aed03804d28f27e0320f4c273625f4968ee6e97caab2c36e7fbfa21671ff648944c9a1f899e8727e175c51280849f6f102c695f7d8b00114722244e0eb04ca3cceb138c1f000743b4f5fe3426cae49c48e59923c4542b9b51af3d3e4abb841b45bae5a621ee1d54e97f5d4b2ce1f4672d1746c66d76e0d1142bc5fc7905a2548376dfcb961184a4559aa6d32a0b336ef5ed2f1622394494355fc4a00a4369993
def Y100 : Nat := 0x1c4f1ce863e87c1d9357980b3b2ac84ea9e610ee826a380e06b20ceb085b2e8b6c41879f9aae3230d4e3e00a276419d5dd03cb8d1bf83ce67e57b75b56d0302868256ceaba1e7478d71f1aa9791ce605ac9b43d2b3b055e17337214acf47220936140730db383a2662fc84aad9afc81aa8b26a39cd0482977cdf9d5f755defd19f69fce66dedae43b9ace38c91109bf718dfae35135263e1d5903ff5eccd97ae39d8e0550bfa1cbc72e0abad50a9dd05d193494f4d4237270d5978f36bf3f2f3bbb020f241c86567607017bd2f7b9181c1702e8711fd36acec2fe53c9a3b04b8727bfd3b618872e78a070cef10ba4266ddf8bdb7b35bf3c9b298ba12190c51982665b4450f18dd8e49c118a4557960b7d41f2ceb2052e46de68c53d69655477e789046ac2bf19d5322eeb9c99a10faa0199f31c1a1389d71cb4d4f5fd6fb2b52e27da2130cceea5416497589caa4cf721329e77098da1a8d5e444f9e5f7893a82a60aba312466f763f6bff1d716f3c72b445bec5277679ee6c9e649885f9bdf7aa87822989b18f80ca2d2241511034c6a6ccfaa7e096215c26f08d7cd3ea01310d02861cc02f00b4ef123d98f0de21723cba949805964dcfd06847581a8534c1cf7ea57077123ff8dc9828ad0dcef45a304de9398b8b3c87f4adc4ce41d27725732e7166acf4c261f2e83b2cb14cf57ec2107ebb5230d00fc6007ea170a902
def S99 : Nat := 0x1d40af
def N99 : Nat := N100 * S99 - 0x2f4e3899cf620eeb0ebac10472520e9c93b7a5b7b8633be5eff37ec3efa8cc9592762a7865c02804031b75f2642e4cf1073acf58c747d80103a2f7f0a35794773cb48ad34f153fc0233ad49c31ae2ba4577562448f8361b50517936e3407a58ea1155310bb92fc9fae50af511c3235b44b06622b256cce49990d4ff739ecc45652b0eb772fe2f167defd85053be3bc2c2e39d4c613e7f9ba4500cd6e39cfb7130709fdd0c9de82ab676c1cad55f03f3562438366755e901af245972699ea7dae4b6df7f9cdea6926b2dae4c4ce3f8e69948f71a2ba4f69ba07a5dac8c5717da26af3b4f18330e9e11406f8e7df3b53bb91b8fbb1809a1846ba721efdabd8ff4508
def B99 : Nat := 0xb578522baf70c026334e572efdc389241d8ba3f28bad66a8611c3a80d7d5d58794fce2477307ca7067e2cfeb81b85db86b2479a66710e76c90148f8c0ca24d1c36ed2d43bd66c2230711dabe136aaf4d4bf0009c4269c5f91bdebcfb9e546cd578491ac220090b47ec70bdb2ba0860ee2a91f5ee4b9e68dab9e0afbb06548a12b1b2b33ca480606c1c51534618e9401377dd489ac5419fa997b6ecc7c67e2beba7ee0d7d60cee561f682008174fb38aec64235d051882a509aec340f8e42aa2e042680e9643b24a7fad2a4f6316f8165a064b6f5d150bdb28bc3e9c3e062b9c14b60f50a3c36be1754285f43548c48fc17c8eafdfa32652ffd67048d2ec01d0e4ca5240f54f6e6872ea59223a80f281ff5f5e6a0dea268a5aee247cab9232f130e87bfb1714c6b7261242eed4533b74e4d1d7484aa9e0e985b99b1d6742af605ce0eedac5f5c78aee2bce7b623fa5cbdbebadc5cbb48e18856732179bb181f3993bc3c13fc35ac32e41ab8caebe435f7cb1624c82653641b9d0ae085b817137b6563005ecf70d7ea4a2040381a12d6af7d4cc749a455dc1f658a700f6e7bfbbc98e760b949b326ebf1c638824517f8bd9b9ca11545b27cafec7f7d9c77895b077a6d0de39e008b46b343d5967833b776ab30d1714fadbd8234b15f565164db33099c61f6e193b5139d69d5038938d284428bed42a883b028db41fb5419d44a877
def S98 : Nat := 0x1179c1
def N98 : Nat := N99 * S98 - 0x874865e6e66daba4a80e82b3e916619cdbdf8363ec2839599f1d6853576089b709cc5b8fde47918eb3e6016c3ffef8e297aad4ccfbaa850722f982a514ab5b2eb77723739d53748063fd1b7995c1634a0161ea42ebe6d92db70454c972449eefeb0647d52876dcd0fd4f93559121bae9f9e95d640358bde3fb04fef3d354e8cd3b65243c47c830255f315af32fb27b04c0de8ee2412d15f1937449a7d825517ea40d034fac41fdb7e7a581f379009885c68b13dc8c2cccbc50f529ed8f8f5be12e7897d55d76385feeb336137a663849e45f086726a7bf9a2da0edca198a982c4689b2f7a23d3ffcf3a508c607a89e0d5b031bdac23c2404eee3d0883f333872fbe2
def B98 : Nat := 0x2af1ed2419d07f4ec62c39c07327164221a8f289a9bec8ea4c8565de2c1c442edba24ecb2b5183af9cab7a6da84c35f702bfb739e101669a0a137f2fd115d71191822a4dfa468d1f80d6b978fa5c3ad99cc55e394f6f58aad17214ad178fabfc60b4dbe4d317d4107914767552bde8ff6dce54b91b292b7896deabd7c29a4e02813e5cf67db355083be3ba4e22f19341bc8255ac94a681878fcc796d890db9d1b0b13d02fed39eb35e70d6bb51d674277ed040d6ae3413392ae108392883e48e8321f8c9d13799d964fc3efec35526a784746d1f7da6a0883881e1d4a26d8ae0cb8b23c0312c1ba42d8543fe66f8e113b92aca67cd3d0204cfc92b606483f5e28b076f0550558e077c23dafa8ed7a6c9afa5edb06c16dfa29ff65f1d7985756a970e98f03d84a3772182ba017696ad43fa381fd0dde4d635d776f9ca64f32432f41e6a8d0e181b3735bfad22674b465c388acf929392fd38e1f7ac63bdd8049eb513bac1a89857a2c25b667ff505a7e7cbc60343c7c4e878c143e7f415457dc95c08cd706f385344ceaac11f7ba8b49346e49b53c9acd9d9153f7a9cbce2914ad0d1e86bb6798b5cd31fd2f1783efed55b0dcfbc2b8afe537f5e75792e421ae2166b5e565a763295ab083cbd2751a33ea27611fe82c9843757f60c7840cf91faa01effb09b41dc9999aefb7170a0c4e9ca87db1bbcf380674a43f8a4c5a30b71c4032275
def N97 : Nat := N98 * 0xe3e37f56 + 0x2045a401d78e9dc99a1893fc8d0c205a19d3349cadb7cef6925ce50be239d39b2f76f85dc533b795486bb94715fed67f32c07a1748a46dacd63cf540163c21528e7732a64d5a0de1b88ca06545fb26d0cf80da04d4f47f318c344690f72b43ab4836f57128da24f7dc96e2d3779b0c86daad78c233e5f413c35d258643bd14036c32ec4111268d30da0ba24f1a896afded3df4eb74212f538cd58f43264efe35d35cee5b607bd60c71ac3e5bbfd46c195144604e7c676b4ff5852269fe8b73524d979ae2b9b62a66c91c1ef39e96fa8f0d00d1258dad8000ef094a84549c8ac999a74dfc89bce2e2a1486fd01d3c825762be2bc8108c578f23086d0c7eaad4d9039edecb
def A97 : Nat := 0x2589374d193eb73cf9f53148cf3a1f26ce7bcc344432a85ad584b36cd874cf9d754c5e55c3d9f5bb74614ed689f58783d65131e4976e784ce82c20fc5f9cbdc5f327bc54d2bd0eb9c93c54a0a0136bb91b16fab726df15716a8f90c59f67b655fe452280cb1346b782198ab25d62d192729e57a3090b5c7e83fdeb06add0e11b358e115131e5d197e66e91c74254694206094e3a07adfa76116390ca62e803aceb176f4bf98520fe2e10d3cadfda973f8980a2798731e1a7f9dfbd77d577a4cc5231607dafa1a9988c426eb1d1b1ea21851d6b1d17ad2a4b1e766ec84893279242af2138cf3ddd9165040bc857098fdbff7b8b894efda6b7fb6419dc2a57c1686cf580fba2a3056f4a586e34bb9c55d89b9b970fa60086d6e96d679d0c844a5b66f49ddeb3933c3e075b1d59e49b573037b98e4eb179f65a4ec9feac2e19b2f9dca916d12a15a145aad3296662b0b3bbeb63f5996f0ba9fa0dd93825b119f9cb40cb301c9dfda2a36e434919bc854faf1f218810621c7cb667e932ac5b718eee06d4fddb963ce8a36bfe0281a80bd4540b0ff5326dca1c440098b6d3b4c4b0bc2a5ed5b77350368601d50cb6044a6eb868d844ab5a5007e5ad442f399760941d1049338fc61bea0ae454505d44cc5e60a674c8f2a6d6dabe439beabcb2bb254622616371678fda8d46225dbdf502d0700efc7d2f8794ad487de1cefc29395bfea4af6b285d493af3
def Y97 : Nat := 0x2e94d9c5b25f63882e6f3ab0e72a43826916286efb827d800092fa4f4cc88fa3dcd03d6348862488f19400549b09bef966e6ac49c09c71e60941ce47540cf6ae96bbac8a95cd2f8446a3fd1ff9e0f8f5e980cadb966da5e067b690b851febf22915c94bf4a9b89f21752e866f6db9436a59715fac073b783a56da2db2f9650f2e89c96463ce0efc10ac9fb76a4f60de33c8797a7256fdad9072f35463f4634165239b9efeee634e162530cf29162524f22978c33ee783e9e7a975c8320b3970b39350652ea0fb937646902cd6549963464cc89ce99d33674b86459cf1a9c9a67e302b3178c26e3103bdcf2c605069f2de4847c41f1c7657ade3f353e144801585d545e674df2404dc37ad2c932f510599d5986c437a0913f086f930e5daa703be38905eadbf258fb990d5007abcf2f4533ebd1115ca94fc16f3ede9aead2b1e3925a84a45ac4a0701d9ed83880e7b690a576376cda27bb0f6eca29e9edc2ada31b75f471945089fcf16d9bb82f78756fced3447b2d46ddd4af53e57f2b59032b1e9b262bb19e82434cfd18913af4404c1e2d98c0b31d854de1c43afcf139bb1d9b7aeae4bf2a39dbcc4f0c1282b1b98edf038cddfd2c5ce2f478095b57631c3bd28506f0c5b3b99ea81e45a8e18724cc7f9d77b102e91d36a3a22e64c28365f5ac6e786353056d1edea7f9a3439f926809e88d8b289b945b29652407b8db37947e84362d3201c088
def N96 : Nat := N97 * 0x6a4763538139590f - 0x9cb1d6718ac224e2f2d22c27465ac0b8eff7ccf98812cc2875a8cc817511cf299d3a5cf22c3e7c38ffdd5a0b18646815cb3a966923ab764470e8b61bcc2c46289be823a5cc089d3a8386b76c4781f60427be490b005363c212e621ff9bcabdab382d3609589ae2e34d9b478f48a46164b176810572912f3f17ccbfdf06619283df94400e099b8cd610afdda1b6764a2840437f97ff75db43202f365a6267d15e3777b1a607359176cf0aa287557f047df839f9ea1983fea2ab849b4a11dd598b5aff9f4fa18e744b260c890def0e85820375222eb0e3b1fd2b82159392c8c6bd7b3ffbd6c186f9bb1cabac3f2ad146336b75800d77821ad7c2b2ebdcf2af335fc167ad86dd4ec06e
def A96 : Nat := 0xfcbe326de82920a81abec9b16652e6f2addbf8d5648e96278b2e1863839bbba9ab04d4a488a46674129c75eb46b0403ec520abfccc03b87ad91aa00d0569c6f6f2451b939fc393adcdaa4c976da7f9f0bdf318d74a6a6511b5a564be57e6656c8730a90632c5279f1131e9f7e00d7c4aadba3bce773c0294264eb9f3ae0d196f28aa0d1c1a7275797006c7f178c8333fb36415829250214186b9f0dfb237b968d43047351bdb48d8f0eaa7b2ff6475ada50bea1bd6d5c93c5e9b6cb297e6ae4248f98811e4151038f22b0e7dac60831190f14622be660903230f265d7a570160eee69c990c9d598f0495e192058d97c7f0321349c8a2876322d40c305eacad185db53d63c125dabf29b3f21316159516a0ee1d05609e23dc0498a105e6e5458f272582806483c1a3d5f628c193e437c4c7525a9a404e9327420bda2a43dab9eb964234f744390e221816461b7214aa49faf108182344baf9ab5bc3db57daa57caa61541cd9b8bfd42cc1d411b6b097aeeac1787bcea8cc8d721ffcfb1a6d6803dd9dc3c84d73071757c2fb59f8bcb2d8b701368bb9f7d84152610df035e0f86dc24b2c192646cfa3a3c58da8e38b3a6be1a9127fe44d9ec461389f288cfa715d7172892f219123427e8a47bdbf7bbfaf86c90d13dd87d9630acdb7b4f66ba49f596f6e8d87a37b2c501da1aa367c1ade90ff4909747083e077f46b0b5894feef264bd3b05d4f66e3eda6c543d0e6461
def Y96 : Nat := 0x12784343b6641839edf451e222149f8b258328a128829f8d62ea4a6f68b41ae297d074efacdc6e5760495e43235a0e789f496cdaa15b574e22db54886b2e5b140fef804417fc275d060523fa8bc272127d89a5dc663aa41b2a6178a388f8a3ea03faf3fd68a3a40066419221f2690aa0c6ce45c3ba91bfd6d88c6f7e88bd74d8c0d7bbc4d67f5a80b9bee6ce1fb8b9475f951fde3f55337120781e648dfd55632c102ba5c41727538b44fb166cc40842e8beb61e58bbe4f1dcad34203516332404d5c085d57465845193360838a5f6bb9522918896a419927f5d8fad39989b5508764c9c0eb5d8529be0649f80a7b1a71c1d7cad810b737755b05ffb5a688222b57cacc8274e4150c089fd1a201c9dd13e8ae8873298234a4abaae70e4234c1ff5428d49f5242aa78ba430075b91084fb59bd07d642c97c1675f12ddc42d89ee748c64678b8b6b2e4cdba71c8c179bfbf0b30e4438f4af7d9101cb15c9a45122a047a090a8ba9f0ab29914294e48e5c538b86892ee38a5bb06b493330bf0d14dd4280881ec91e780f7ff8009638805e95130fffe8c30f87a444c72881fd853cf4310da077fd91d6c3cc9ab3f3ba835922cb06de00f98870913eec567a4420b2a22954963f039c9a46a41181b52c07ca559f071e35da905092615f829ac40ce322f808b765e922cf30f1114236a5cbd52400850f05eb9f4712cd351f6e5dcdee2a4e7863b51f3b0c57a8b84557a68f7e6
def S95 : Nat := 0x5f924fc
def N95 : Nat := N96 * S95 - 0x14b174e46204724dd7c32351b643f0f5a42cf4ac2834a3338f3cecb76868a3735f2034c070edc8c0e0069db0e07e656f86e2049f60530206a93231a7f54e14b9a0a35a99fae1341153af37ecc9e573d06fc3c0214bf58b45d01622b6138caa8cadb9026eed29fa47c154efab159639946e18a98837d0c2870da53fa7593486d4fcfd55586a9cdb20aa447b918429d16eced79162ef6169d5ccac71439269c011356e458e81e28d3298bbfb460ff6ff6836b185156a82df8faa5fd3d42b6a966781e436973bfcf8eac777a97ae9b61b5c0d8520a64eb56fc4cb6abffc487f9d3f1743c3ebc6835cda81bfa8d393b0a4acd35099a4b1b9fb2535638c6a392822be8c55262a398d645e11f7
def B95 : Nat := 0x85e4b437a49e2daaedfce9438f99688d56abff21db12de36702d0847aa845ccad7a47e63ebb5ed14a498dba86dd08fcfa2d4cedd758e1d09a821768dcf3dbabe4e5f7cecffbd94aea223d111348f32c602e275cf7df471d3f804e5c8718742998752b6c45dbbc0761a12cf10cf204bc7cdb5ac4309672ae766107bc8fb37d24a3527029d86a88468cd0c8e8d7c97d417b3d0789f18abd9adb263891cf0f7599fe736012b3b4826cd71b73e954fd68c71208f71440c43e80df917d9cf1d2fa1ac77b4b4dceace2f9429e897d384bf6bc635df78de96cdefe48188b62af7df157aadea15d89786f5989f800de7255337b8c317eda0e46b4977c2a2571d75b5ad025807ef05b65b8ef954d7ad0d5066e2fdac8069bb130e385651a8500e2cc8c03d6f970e43dfd9f5cb17195584e37bebe0049abcbfedb24d1a63999a252f06d90ac42871e009c1a160a606a11b68d91ad7110e879f446576837fd073129f078c80821afb3c0f30e00b5e07f26b6c961d1545748362961a65f9238ab9e57594086c7300ddf1b28616f377d3ad8d2afda3c11e7ba9cfbb80f25c2cb87a8ff7cccf9b2acf69cd8d58940d376f4864425b119e74030f535779924fc391b3155f6e074f0d780dd221527d34cae600c908944a865fe3a80f9d9f0bac70daffef6a526ee83842174cd594a47fc757c937fe052d48044c32a1051e5ba3c053efc5865c96b8b3e72e9ad7a6ec0978baa0b5e9b711c44998e
def S94 : Nat := 0x16d
def N94 : Nat := N95 * S94 - 0x1714129fa79f3761a2e6302901836735b53e601ad032f45b8f20a77d12f5cd2202e723cf2482650739f22ae58eafac10ecb218c1b5154c3b81cf8a1e8e09b8136fc5a42b17d7a0233738ee1a71a6c4085c9ef3338f5fd4a5e1b1c3a8cb5b4313252e4851cbbf54373bbf807e981985dec01e22486a148b65ad418bce980b4463ce7b384ad7318184d9d2fbce9cdf04c23abd0276306329c689eab50542d8a627b2dd4a53956bee8652f1f3f40c171411150cfe4d09ef7f7e1890193afbbd110dac8b7b3f4fb6c1b6fbe07d1ade4141ae52f0e8fe547471f8b30fb27f16c1800853881bfb702ebe506069b0b4ea5036d2c7f8fd4f687e85ce74acb4f45fa106a41223c2b2e89248a565dfa
def B94 : Nat := 0x84621982dd4cdb9bb521dcfbd57e165e8cf39de2a794f3be40d4a0fd563e43b3dd05eff5ac7af9da3365edd73d6256a1a97c7687f09d0ce648e23ad87f9a01c7a741352af08f79dbf834f6dbbeabd4ec24705056223b7efd16c0a2faef7277c8c943ef3e1d7fc3ee5bf3d182980534269475f7bce2d386183b0448cbd3a5efb7793d493f00c551310792e39c56659a979a2fa22a3d99ff3bbb233c5be80da70bacf110fcc3bd4d7edff170f90601556530796a668b7f49980d7e694fdb0f3995e311ec6b46f351c41fb2201ab46207e343c95edb54ef5bae861535291678b5467b4cd078fb2e213ff9b9181463f2574f73bbe0ae02ed9cdf77be069fe20ff4ce27b0a99fc2ba63bc8eb65de0d4f0730e31d04e9a7670c25a485411ce1c0dd783c0d73ef918ad362ce54819132ec41cecfe52c8aea26860da13cc4ce4f0023b90feab1129bba6ebac535757be2e315aa1203d60b1d15fe3bdbb18ed2c54be7f3a3d2122de130d3687ca4787351bbdaa8f29624b05181985e6b91924e3b0fbedb5a2cc3ecfb8fcdd1d3be7828f46503104846e459ea05a3a2630107c408163a3ae32bdea0e66ead680fd3a9839e685f3c2369523dede3ac04c3157f329f5e6ed57fe57826d4f84d893304e2a464e7b1061627d776217d11042fcf646256f664b9bee156dab7581637f7e478b7dda8d17e5b8d80e6fe47afee30a2a5bb35102a16d19348f1a1951346113c03898a67ef55d54c00884
def S93 : Nat := 0x463a47aa6735
def N93 : Nat := N94 * S93 - 0xacfedfbb89c185baf0403d4e703be734f3c74458f84498204ca01e1e4dd3ada37cf50bfc31bd1ab1ae120087aade678ef7730575e5b1e7612c270d7920996228fc5d3a502e016884872c01e305ed342af4b4295817b12144986c48506ce11bc69a15fdebdd7a352eaa044e229c73d47ae23f8ed80839269a1a1870eab62b74cdf31e65ccb563398143bd39e54fc11167aa8b7f16d31abf5cb4a539872b75c8f19294c7833b2b6d4a1a1dd389dedfaa2b42e70521b05d3be978a89075d942de6d62592b03b6a03adcfe00344b8b5d9ee5fe333ed1614aad8d445ce18b4ad5d6d20671159c19d2e2183bbf65498e88cd378b34c747c0d4af481118519a375c159e490ad2088f7078e7f96a015ef6
def B93 : Nat := 0x18cbb2458f96219fd576301312c3e4c064d345ec9b4025bdb6171f7f479e8d1de8706ad97f71150c6950d9cfd2dcedafe050b00cdcb6c378867b445aabb16d9bbeba169a2412adad2176ab1233cf5b90c694496a793da8bfcdd7a756663ce8a50f07e265b72120a3149d055be2746f032fe974117ef4bb8e4b85d2824c99eb9ac5dc10f91251dfb50e2b8b3726ec40a6331712a325302eb984e872f5b35127754bb620e4ba8dceb25e1366e0c870b189bbec29b268dc209c57de2ef6566e4a1726a61fcf196bd349ab387fa01d0375fc2cb715ae417280dbc059f69bc60be18b6030985c80762296c12d0d36d1dd153d6e2bd959f3fade346847b889d2c08e4f85db42a4b2f6cb18659ebbb64566dd9e020ca8bc07f2e66fcf99091fa300d57e9482e2c7e1f9f1a8166cb5d6ca194bc0ae4a2aa46b1ee3df99b2d1ffbc2a18c701c9e37f8b47525b87088a40c6004e5182b13d26dd91f57f2b2a44e23fa9194aab21f5cc8611b186ae3a85b6725432c09a3003a9e0c376ba9e626d0757a361013e53205bc37d9f6e638daa5c256232668356f20cccb559044e31c4689e54cb29c5c86547e97a6a80b4b1dca24f1301a6d5787d993344b8ab7618a4a54c6312a2e4ef8a6e111f6b478ca52611e5d1d000c36f3c1891eb50115e96dcba6dfb093adc4632177f15dcdfa22c33a47383887e2d8ed13035abb3749237d2cf79fc43463d72ccd32d2476d7838a805f1e0540740be040e8af05df6c9ccb
def S92 : Nat := 0x1aa05090
def N92 : Nat := N93 * S92 + 0x4bd526265c3e997809424d10bd5875dbdac33ceb1c361b208ae29ee4913b7c7865adbaa626120af61f3c8536daedb986a63a56a0c22c96cb350ec1fbb25cf0094f317cc1dc1c3fb593366c4e4233dfaaffb5f328af88a76c3ae89a03194197e65625c2fc083b3e323541eb8bccb6de0b90fddab11a11da8ad73d5806a67cbb53a77efd1755baad96bd9b5fe81faabde1b07b1349d8e2d3d1554ac21e2002b6245693e141e283a689ccb27284fe15602bb7d081529e096e5ac69bc18ddcca869eca85e9a58da37cd77ee7f1bb2389a1818392327ee37304eaae3695b0d3230545a2088b98b9693e772e8f43a686018b7470fdfaf5d6e179431e35c361a2a3d2e7f22a17b4a513389a209f049ad21e6f
def B92 : Nat := 0x50b6d3d9ce18992c5502b3833c85375e0047d3d89d0304c01244324c1777b5772b80caaae438579bf2323685f65d849dca2b6fdd4daf84fa1be7086b2b456898b858f8ee76f8f7b78d1076cc2e71fe6f406c4008b8d7ab740740090ae4f72715d8fb39da1db69963d735a66b61a5c3f89758d9a897b480155d6fead0d0c1a2a046996473d6c8a3d1eddd494d671ac44a36540f85127c4e530e1cd21858a73f73f793de6417d4f7f5364d04056fc7a6805d7378c150661280959332bdd3c05fa1ce39a04a512aa889d0a60e6b4221435f4fa94d12bcbc9d724bc21eb55f7da51e82c9ad3f90569845b627faa660a8554c2cb2b5b7becbc15aeb44d0cecab7d5d9de004aa17b0fcab50d10bc87e567f4c2aedeba399c1afab518d9176e8f97f0bf61d75c2836f0538ab444c349fe2869936952fe810db3ffe7eebb825e3265579e359a5f0f6adf0086e40d17f8902fbf04e915727db080a60cde1ed6bdba606617d59dcfb222a71c154558d1517ea958b18b9619eb47aa3b0c5d9b974e32e62611df688da0b2efb701da646cb21f10228aae710a2faf2802d9c927b46699a0f93d1ff711b193f3ab5ea4191b463230228922375f2bdba864d887a7d95a1be53c71bfb6472cbf7ab8425e53f847f3ce5ead761303822f93da48d451a5730e8a95919034aa36ccd4e4eac20f6a803d369b889edf34d8f1e0991ff54e6c5d41b808752aead5b961e1621ee586f70430a7e771c29d9440f5a16100dfadfc77752
def S91 : Nat := 0x84640dab4
def N91 : Nat := N92 * S91 + 0xaeb4f553476ce05aa16da7e24d6912fe2923badd368de3664dbb8a55b5c4c80c05c2cefae6028ea724e0938e178a8737cb9fc5399366ea7b8c5799cf5e1b5a3cedc8625714814f8ddac075a57ea0b715bc88781169233dfcac336ffe4d4e29a00fe0246e21ef144560c74f629b9c3e8def74784a5d905b8ac07732e23892ea6702e683aeae6c422c7c88ac803496b7691c300143c67924d89bdfe3fd52b3518b7a09c7aa0e74155b012ad9cf5fbff92ae1e07718b25aa77151eef776d254e2988cbeead1153ab0b82980fb33e2261c4abdc2cc52344c2ce08b19405ddd0e2edde406dfd9152773075492be773f5e0f0c7afd48837bbb31ebbb6e57e05df671bdcf6caf91550a5a6e315a297e039be680b1
def B91 : Nat := 0x3106a3fa3f647a525f4c00559cf9333c929e2d88c32e59f35e82f092dc09078ea047f354e99e9707008f3b4fc484ee7ec66b82b2480616f8bbea313d838680aa25f171acf8551e5dd6d11e2fde86eb4b3d093d50a45aa77a064dc007ffa0593bb05e19fe7eaa969346a167dd51e5cdef2609e25259d04f3b2963889ad09b1eee8b2692b362531e2bf7e0627ebcb9638ac6eff71e1e8be7f9e7852525ac4b4ab6685e964ff94d721f07e709309f3af50121aecbe16e04bdb798f31b6c73d4e110517e39ebeb62e4d1b42d37cf3e8f406b81d6589ec5088995fd202f71514c4f1dfcc244a05b240c5d62f165e8835d06fb086d452b70ebe5d0efaa9be6a6dfc596ac4a0b5eecab9141032d2dc545484c4652274e6543d74238d8ae90779e2350915a802c888c2e3c63023107d60ea9db9ec6c2af79273d188e2262951e4cf2213d82f2c0c0574cfc4413bd486d56fe3f40e6cffff984324a2523bbf5dd179656483b7ce08b5125169d0b51dae71b4acdc7157d08e81e7e89f37ad435fdf7c58ab2d870abd3938f51284028ec901a7d4b27ad5051bac600d10f8ab5c6dbea6555f5adc0bfc5826ced03518017f8a47ba4858199e4b3ee14de019dc588f204d4782cf3b12593c2cf8faa9222817ea0e586f36959488bfc99a71ac590c50cef5085cf3378daf86370b7e7dae46319d541763c98df0b9d856e089cf9a5ef3e2a6fee2b99d3a18f75cb181c57ae72f6043a9e88867d3ecb023f4f78ac08bde85afb505aec49
def S90 : Nat := 0x1696fb1fd3c99f975
def N90 : Nat := N91 * S90 + 0x2aa0b8ebc18adabcded1d76f9819a2ea6666c8a6282a20d4eea471aaf48314851e6a77dfa240b432ba79341216f40ac36b2cd480d74bf2cadf806056a71a687a71c905d2e2f81ce95f8ea6263d4feced97400c27520dfa267ae716055b2c587d123a8116523ba94f5d5e3dafdfefecb9c096d24ccb97d2aea0603a18e2eedfb76b94c5f66f62042d548aff758e168e6b2113e6202c09acaec24e581f332ca20a402a34ebe5c82a0ddfc239a3506c3fdfc2703d6d6d103cd915cd8d9de18481a60bd571cc428b581fa878796928c6a2c2f835187b88bf93eff7fc88278edcea041f56fd1be2451ff7cc5472c74d56ee903d43c470c0131fc12f7a1322cf8ebccc7022f5558b80a1d3fb00785dfa5ef80b209677454
def B90 : Nat := 0x3298dc9e1eca88e821a998ee331fb870aef150809f4afea0cb2766c210c2ba5e693bbb7233baa40e1f4a248dffff579c4debe7460edbb938032c82e98eeb505628205195e30baba0b97b2914f46139ddabdc4ea624a08d24d4bcdd156ce4d70a886c2e14f75dda5e49c378f3d2b60c183b48448c955e7fee3dcc9d9d3546d40ea3d5b98700a393692e72be18ae6d97677f3e72ed304d8d9f65ea5596a50aacf0d84e18ddace8af2e5517e1c54ab03bef118aa88fc5422775cf47e56f57ef730a08bf30445208845fc15a333244d8b1037cc679a63a7ab5463750a41fa84d4c691dda39d5858a42e4c95712a1a0fdccf7fa90a39b53aa97ea888af6b113322ab545d06e462615ec0d6982bf06ece72e82363b0db604f0f8ae4b6b5a1db7b5bdae3fd9b69ac8dae080e8ff18e85279ed797e091a41cbf2af88793b50b816731c88b20b8740cf0eb118a9365ba5801c717b7273318e0721e40d6e2bd18fd57f0ada113e7819e1ca782b8bc3db6b9c5b2e01de05c465c0b265e1fd8ea676679071f6b92348974199ef280bf9008d838aba6b2f4b495e54b2a1b973c8afa22b69634e3194afad9d361d7d0a0ad724af1cc135a58bf438c1e771b71f69f4ffd905b0ab83a38f50a3f872badac92c2f57c384bdc62d20182aadb4148f6eced985413e01f783b2930aa66a71799e2cc6f4e936e648cfb0fb39a79acf92649b712bdf5350ac996a28a310fdad8c1d3a20db79d39b5c6cc9ea662b79f844cb718a996a16972a87a440a3296056e7e9
def N89 : Nat := N90 * 0x1845 + 0x44641d4aee631f46d7d7fbb8d8778d8cf9a7f16cbf74a7a363b2719e32b01d3f359562e69288cb8b138af280f93794f01fbe2e91a574dd8da0bff5311c57b9f4787c542e4a866ac9fbd18e0307cf7d344b090cb9c74a6112a5153d5b116d5d7dc7d59c20b9e8d907cb0ac6e6c654463bb0e502f4dbdcdfa05a71a51d3a2e679254d585381a7429f59a909e3682f08324fe57413ad522b4d3a1abad42349ebb7948fbbb6c01f104013e4cc3cc954f45b4684dfbfe1df29af567341fc07df3da1b6ebbd2d68c8151ae75adb17236303ac0dc567ae81888f0e8ee13ed545a9b7951c05a51313937ff5760a3551817133ca552145076430c830cb4c727f70b486afb85a99f05dba8e7b6642f976909be3cb93615feb897a8
def Y89 : Nat := 0x72113946572b364cfec9c71d32d960f271a3ce3d8e3964004b7060550a1a1b3c8d4dc82ef78689383ff8ada7588651b7b442f24e03cd769c54b30f600fab02cbd22d6b16ab2d82f809af9dc639f07850859802efe30f8e8b1ce8cf5be7a6e9d5a3e3978e6c0f7d6d5fc1dabe745581062a078aa84149f5a097e982d9f647227fe86c3cae51a19232fe28dede880e8a550a6c913a1cea991a58e7bc4601f023afac69a4496c2b03d59bd8e7db609cb3cc670c0adc2bb1dd26314ee32fe52fce85091a32dc931aeb926b53387adc56159c5a2b5bca58daf0b3a7422915d8341f24d5583cf61915b285310aab12faab17ee86fbb4862170e951a6d9041f3f1c498e37181cb380e8e369a7064af2c8b89ae068861d06601a33f7eaef1911f5e49276fe4f052b5467f3a1bd238dc8e2538769a578647ed1239afb9562b323396209884ac35848c57afa1b43079b52f4f816bb0043a5203157e76942ebf50e1197662c4b9c03234219738b2b01ae5255d751e0cae294bff979f3fa3db9adf7c587fe705a2d30b3696bc165b3d036d54b51a92472f30533461fa8e22a4cf51c6d80b09efad6b8fec5a06b9e8b0ccab252ba79d919d23e81778caaa6d3eb52bf490d42dddf5146204083965780902db2863f800ba3765092fbe3700420ff6f7ecb9da362e298554c3b7f14a4f92608cdd6690f1214929caeabe7dc2d1dd439c113061bfbecbe6f3b63e9b673aba1c1dc0a3a85000ca56487b43d3eb4eacf1d53d769f6aa4fdb2451f61126f39df406
def S88 : Nat := 0x11515
def N88 : Nat := N89 * S88 - 0x53962dfcc73f40f930004e1605b39b36b4299f382f4d45fff6571abe77dc89e82056c0427f22727e30af7b42c98a26127609d7b5e12e1e4655a1f4c9997149bdba2d3357b0063355e981572326a09757a408348da6f98294163a07b096378e8b6ad0e6df6e0e053bc79aef4c859339d9f7ab9dad1e009f02b52b0c34dd7ff5ea74cfd2b6a9cd41b37e9b8bcd841d37a23136d3c41d2211e7c26ca9552dcec3c2f18d8be6d79a36b7e66f01958deb20765d5eda8aadedefeed98bf236384f931c40acdbf37bd265556d885201fcbd2b8d2530160e32a42021a3a5e7a26357851aeba147858334a27938572a899f7f9a6e91778b288a5de24923ce3427804d795717e7a338fe63fd82eee9064379d9522716d788f1eb8fee
def B88 : Nat := 0x4594a4a3c32503cbb0749805d19f78d52ccc27a37574e8e4bc8a9cfa8a37df98120c9c9f6086232bab39d40e37a0e39c66f34edca70080c8d2b54035c1f3789b68de6cb5adc7be9ebfbd6dd8694692a120f12542a652b6df0d622c151939f83f097262d1c0cb1cf666d38ec1ca23190116e18691af03705606ce09c7e20e9db5b725ddcf45c478a8d737ab8de002dd6a62b11cc05dcdc18e3839ea292ad7e540ded91d4c24903721cf02274b7c9db0b02a202958b95808d361d2a693c5db43a641aec2caa94a6b797c806a8827422d290f542615ac9d68653232e9d8b6037b973120a41f457584a1c8e496133d2df5ee276434656d46f069979631d0528664b084925ebd74912a822577e07e06ffb5df53cd89ddaab063aed3760f5c6dfeb22d96a06f06e0707a83b503cc5f25ef39cd80dbfbd40fdbe22d8b85b1665f8e65bfc15414b7c87de874ed9b87e6306738eaff4f5ea78b3e26f31ffa59007a9ee4363a321e4b7daf067a3816afef02bc540aed479053b4b8874d5eac321a85f466f8419085c896aa102da876ed3e4d431a45f9ff2bedb43a1c5e75a2a7b7cc18e41a3c44aa7eaaff8c03f38781fa0002fe385295cc24c2bfbb3521c1c3e0e557fd153dabead982af82e6575cb658161e34badac5604618212eb5e313f0a56f2360ffadd2f0ca698538afe858843524818352b964b151c99a0edfa558be7c3db693bf5660174c8e8863479e434eb1d941b71b6d54040a7834e66cf629c9b129e9d32ef5fc0948a65ede4982670018920
def N87 : Nat := N88 * 0x32cf963 - 0x778d0b9860d8c6091fce12fc54bac3bdd57e62cf2bf2b05a7155c20a7f54ca5129cdc696a785ec4077dc0f46baf31b76168a8391816a32eed4281219a93c072cd54fb38ccee14d90a5c77b5467bfc88ae0b6ddcf520cf9378e1df2346ddd6a39504eea3b2a3b28039cbe197a6532e48c1f400ed9656d087227c9025bf82c162c201a480c393c036830c388a6a1d9693175b28c77f81d5dd5d24cf1dd313e318c181cf5e40ac33ac19eda5c32f8137d98ed8d9cb373bd4fbfa82387bd9a5946c14890756dceb8ca17d65866a2067dd41ea1306f557055fa2245084e22fca8d46e894c61291e66b685ff63dca5290cfc787a3b3a38b681e0a30b8ca504ffd592622a6ff8799d160f1b569d20c1fa853288417e623586fc762bc
def A87 : Nat := 0x4efb08d8a3c5b3c683b10d1f9ecda1a1faa2bbec5121650c51cf6cb7b43c0020adc5a23a34db33e958f28f5e2320f135015edcd4218e5e2f456e9b489e6f0632192df0808f4cdcaf628b855f1d654c51f5d97159f760e428c4fe46a757f46c5424f1c063587b6e6ac018baa6f0fe426cba0a99338603a3cabc8cd1f55ad9a34bdf810229dbbda3926b05ebbb04812dffab902d30c447e0ed3017b74d81ef7458a44953e60e91a563befa84742bc0a9dd5278b28d2ff5dec108616c54a29756529abb453b02592f4f0ef53cc47f91cd6eb7ce08843a1e4e10900498537328e1e61946270e35a3bae4081be4fab90444470987274d0364b3eaeca0571b58f59b6be498439a87f5dfe293ea6bbc4c9e46b5c199c7cdcb37f087db26d63273fbea950576abd266418151f3ea48bfa96a0fec280c65b1c0ee6303371c3c8486aea7c4c3fed26d14820e65c8072abda45ae602a3a58d834d4549262552ae402fb5586478edbfcf79e7d1bc334fc27db98fc7784dbe010bfab89c1d8b9ce5495154fb5af427a3de90832fa679604655f200fe17319182db7ea6ff1624f6129984fdf1f30f75fff65201a3cf0bfe3c785026d0bb093957eafade0d0d1c90dff2107a47a391cdca856211fc83a2f2800b50ebff9d0d714e5af677a11679faa14461c422a1d5f866b2693a0640f5be9727f5b4a6435b3d60bd65b771390f8086419fd96338c7ec10a08ae12abc0764ffe1d258e3e0b911f5993cc113e767db34fd595289daaea8e51d0b3721b4e61fac0e36e9f4db0
def Y87 : Nat := 0x156aef5dd94557a8030c44a4b03a574fb20f4f96c35d731a6b969a74f6c14580538fa9154cdd1b9ae821b79902916423437831b37491b647fc078667c535e61747a06eba4cbf860d1b39c728532ec20a570e52fa9e831fbbc73c81180194d65242c41f7688b6d56f34b7dbede403d9191926ef9f82d124eba696189c41a4628cf9a16a3dc21e4dca256cd04fd7f134a109ee081f141c179a1644c442688bcc4bc7644f431bea199bebb5858160567e82481a25f613f35c3c5b6f3cc748c10519fd33c268765ac5219c0d13f9bf9a44657e0e19e22f872b4bfb85a519b265fb7c1152bb6a60c1439f7882f459a5976e277dd472f0b358328af78acff61d3c336640e23f07d5d7e7abb5eea7d1cc615def8338549932420e4f4858e8dab36f0a4853b499eee63e15db6b4c5adc83d40133b82260cf1bc1774274c19fc75d89c8c6e5f0e138000cb685b2335920206fefc448b369fddc11f3ca941a7430c3d1795d70ea01c1c931afb412e5e2b86c275a5f1da484f28ee9946c67dd1445c5b94af9b28b8501eabcbbfd387f40c235d1f1c2f0f5ee4c793fd357d418efc1e172b35a8efa8b02503f23a7ffe82d1be1d16deec88670027ac9c2b7aa09d9c8c1d1e722b96e6eba03c52d1c602718e9adcb365821cc0c9bf11163e69545e579500094f11abf1bffd10db0a124ffecc81a7c053cf873f3bfd2f5f5894bfffdf3626bf233b60f8a5d6d925d775b08be0174bf5a228d62ce7049074d58dc6d0e7ddfabd217bc43962f4193544c587dd51bc7f05672fd
def S86 : Nat := 0x31c4fccffe0611e0e4
def N86 : Nat := N87 * S86 - 0x2fffdf54fb45d69f2552a0d59994f65d2a340423ed222c16a168b1d6b155da778f1d2611be62eb3a83197b5db6ee543fd66d10cb261bf8ba5e092349aa8208547f04509c8076e63bfa9297869a726966a50715bed14205554c722f8268e5ffa16586fcf07f5a5eb20f73f2b96ca52f733c13af111af6551b7896d9693be66cefbcb94948aacbd98a6f21cbeed5798df2afa48f487bc1a9f8f9f0171945b2c96d305df6f8838cddee9000d02137aa383083da030b0e4c5bb284a13fb063f9765d0bdc2c21ef939efb644f05fb3b2569c30d1719e83e45099adeaded71a9f06a4961f0ddaffa6cd89a467535de3f77914cfcd9ae26b7ba6fd9f2c56cf8bcac423a914a66f9dc9b181d574d74df12d63500a84cc08bbe3cdedaa53e9c3c47
def B86 : Nat := 0xb9d4b28f56e26e1395fba432adf58ebf15e9e31b53f30ed97c42d33e76db9a8bca7c8e4c7a529f7f54fc56f921b96589301343133fb9f33b310391f55346f8f0891e4dfc8de5b62b031a89a90c5d17beb70ea5571d9367d501df65e0ef074f0f0e69085b06bb587d6c5bae49d3ee777c38ab281127d4f9552eec85546aea16a6aed57ecbedbaea88ff95ff75ad82f0382dd475fefe6ef640547a6f57e0fede465167c20ff597245cde309735199bfa36ba6c9805edfb123137c26b4a57bb1b2398ebd6f13485b9909a5f634a74ffcac8c20ef09592530e387d90fcdb9ef369b8f50eb9f0c951d31131f11000e8ea9d314b8657442bdf3add197e4c64bfc83eccc1ffc87084f6d76963e9ae0bb0840c262f15c674ba87926d735667a99cfee922c82424f939c248e6519209882f92fc4b0a4a602861cc2ad265205e3ae0202ed061ef4bd0b08e2859bb04423e1c9dccab7397005fb625f43431254ec3917364484022623a3db184240f4020fde03742bd07d53727599823540f92d008b08d0c16d7e214ff510148e73b778d08f33eac35dd88dc77e63655735aae73e0711c1d24528ae074d1aa9c27f59c66cf30d376cab3ac9dd90f6f3d857df8e79c1619d5c4f07dc5f6710603b9bb27d9db7a638541ace4d19dbb083caec8ee8919d2088c875283c5b400311119c3f1c75f05b985cd4cbfb41aa5be5f4f018d9359b37845edea5efe05468fff2b24d679ccdca7203ee91ec3c8c8e7d942d242f45a3fdaa2b8bcadb5ba5e65c8148743d55dd349d22afa25b4093f83288eaf
def S85 : Nat := 0x6f600b654af8f0
def N85 : Nat := N86 * S85 + 0x14153b931996ff3aa4f9677e4ce2cb29e842147ce5f318c8fc2bb45897d6376918c5419f6b39fb1eaf6b836167b7d007dc81a05f0579899210f5c6c06b85ab9df5cbf9741565de66b69e786764692a45b54c1f15977cee84ab5ffba2ce1fa0b1e3c27dbd76d37a483750359bcde9061de227c8b4e2694f74cdebd30b6db96414ed10919f07c042999b69bef3dae58a6d3826f2d7c25c1083c313a05881f80a36be6807a7c60ab06e3968c9f4770ac9d321eb2ac1b8242597e81968d0c6a359ee1ce18d923dbad6e4fee68bdc5ff92d2e974ec62788b7fc813e638936031a56fe54c7b283260b4d56b3f26e39da2ef9875b563403e8d1d8f8ff7af9dfc5a0e6cc0082e341f370e87d4321239a68d3bf3c627558969d9bc0291c00fd2c4bfacabb
def B85 : Nat := 0x598dddc6f5ad9daae62cfa63026aad4c04c3b89629bf01811ef58f5ff3c35d8df3c57dd518f89a1fd09a44b610a3cd35d6e9b4e1655899357260d814d1bd5d311d795261a2fc56396196215abc6a5e8e57d3744ec9ebf5eea1d1f7a939d89e6f7d8a45bdf2a688c272c7006672eab048364ab00b9a936e28791fcca1b4c3568ee9b0b999df02840063549cd3c319d3ad875ae3a27de444eedaabfc5b48a055ccbadcfa8b6ba6c328d93b2ae7158ffd65ac92520ecc3f7b8c07e2fd7e7916f6ab0cec47995d6f3cca8a545cf2acc272153e512acce6a6ed3755cc8a805c16243520e0131dc299a82868a94f22ddddacda8864fcba309967784351f21d1b271402bb541eb536254637d739582f58694c5e0ceb5a55eaee122df8ff0c1931d015036b616e6c42be300179ad6e1e989f5a940e4b6a9e32fa86e71ab5f4c3c910f8d6eb87871417a7c9bab1ff65e8c01fc017c034bb419998ba25cdec464535d127f7053a394abca2ba7c0eee9859843e8bc94de46aded20c0b857632c828a0e2a45211d7d608dae0180885293b94d54f61f317c0c6f57e6b411a20ef8eb8538dc737e29222e241c4fa628f8fd725865bafa60a8bae0e84634980e8204b832b08433d0fd452a867f1db7495f3a6d11a41219f84dc56bf4324225fd157350b646d10c3a64056ee9763ac4ec33321e8d43f12ad1c37730fb399071f555fb92e817ed92bc305fd2c01606f93beccd6cd4eb2044f3a476d6c36e62a83a74487431de1a802d3ee3fc213319c994186b3b106c80f0000fd579f283fcd6e5eca433e5904ad6
def N84 : Nat := N85 * 0x35c288 + 0xec7308e47030e67495372c7b5e98ce7720b3ab61a2080f85b73dac9900532e206557f181117a3329271f3c36e257cf14772eb06705ced1d66398c7094c8fe5f669e047a5ab58e8c0a7648a4078596bfd296c871fe4f55f528e4fa35763f21aea1b1781db924184111b86be1cb83876682b2cef8d3b65050e018aa60fc40729c4bf4cbef3f3d1097468d75368deb2a6e59b7fdc7f5544af5e4134f13f957b027587c48ee1aae52677d51f216d9e8a4cb5ffd5ac9a33b6c4f2620363d1c54887283b653c222c8599127759a9a18f499aa5db2ba17ceae1cdca58819ac915299bd2d677fa135f262ee92262fb7ad016b524c8a123332e55788afb7e5231e99c63c073d736c0639f142b05e59ba9227cdf22c18a89b89deb8fcdae8837e374dd5de4f19
def A84 : Nat := 0x110c632b7da46efef8902d73730a6d1ffeb39976cabcf4e852d7034a78292854c7c4887cc8c50f87d09ec087e6fd9f7043c7dd1de71a4be7df03e523f6baaab3b5c9d96002829d0fe2b16398fbbdac9fe876bee922722e90be6477b975b8b2949d794d5c2eaa52f3d1564c98cd919ba730c0b7479149d1c9a4a09d2f2bd6188734860da021c9a88f22c957de27e4d205ff08a80423e608a67809488bb160b39b82825f6fd94f08fbbea4076b23ebf6ec1ccdf5da54c49ae0c48b1a78f0c63cd54596da108236334a2e3af30a2b2a935c1aa314ef26e9cdbd9d3978d0b95e82e085a9aff4bba55c84ea1e8f1fdec526af96446f837e931c7397006c9969657b64ebadf3b266541daf6ba55bb0eab8325cc844533328b1f4beaffe609fcc1c1c7558a9b5954cff16cd9441d8a1ea1a716e4333ca50558051533af9ec6f78df4e397b091dbc8054067c957ea7180db51412ef0e84d51c91aa5665cea7e552d7a45d8f914916624762d5ef51f694ffac3a415d6e66820339258c35850a110b42640d5ffb32fd808f3c0b75c5b02c78d24a5ebe3e06977a921720e1f6f3c1ea47e8412633fb6ae6cfd8b60665d50adf2d7abeffe0f21c7e68397e815f25e05ab0d7fa4b08f875ba06ed653641c42db4552095b6d50d6a1e4d76a7795cada49af072ef9e2e771e50de8119b93a3b44b71a5bdc49407fdd04deb47bccac78ea6a77b164ef17827cc2faae85ce97b21bb08e2d2c5f6ed467a99f0c5216692baac0ed2b50c3fad1454ba910b391ad91e4d4bc4160784964936f644f976d00b62025039637d0dea3
def Y84 : Nat := 0x6782ff88ff6b7f9c6300506f832e30243fb051ad9f63e440be2d0844f64b95b957ee61fc01a0e0f6b44c8cf7acbc273ebb3b468ca4574aa368258a7a162650c53cae242eeee2cb692f41353d82b128a7b7ff731210746953ccfbf2ad3ba4cd53dd218b0628c8e69930de0f3015a205b314823f951591883363e974ec919cd17aa7770b75e80412a9fc318b62fc33a478e085a3b6a2d3c187641dcf87200f022338a9696376bb9bcb69439245af357a8e20976f9b6795bc7d80010cffb1d4ca79b05203009443d1fb96d6c887113f1bd2449291965c7ec9acd3f490c8d13abd20b527d6d085681e79fc62563068a2c137dd8b4cdd968f9319f7135aeaab67b6f379b4ce9d6c0542632fb6bcb9d152dbefa9c73c8d7c9e5a1f61a5a2445e0714dac3b80c433bd0d159a38b7fc02e897a687e0748753b914dee9d6113ec08e835247e06ea55f772b3f01702d2c9b88488bcd208faf2ef6c205ed5c4a6300b048501182a8f3ecc4825c2b35128905c9a54ea36423fdd1f3b4774634488836fffabc029a775f2bb4b25b04d9a12a7a86a4ecc168694f5ac51b56116e3e7acabbad7034e6a55707e11ac8bad5baa16fa3671bde4aaa7c1db08ff0c0c90685a7b0bbaf4f235e61e45eddfecb5a87b6f8bf3b83963e34a0c1bea1fe859f64568aa686ec87745577e8a4d26d4d5119bec91e49e4e847cf0f9cf4a8224470fac294b592e48824382ddf5d19ee346d7cacdcef9b28be1952e4598686adc6eedf54e86fe276587b9ab790015c42cae74ffcbd653a3d955049927c3049d49662faaec187dc121ff9bf6
def S83 : Nat := 0x14275ccb
def N83 : Nat := N84 * S83 - 0x5843e03589a6f864d5bc678b0c31149574d3cb21dce18a40310b878565f74b7fe28c3efedae32939ccd7414a08911c5eb6bde27705e1740850ac5dfb6f3f0eadeb797f6864a6a46fa9300d35bae679de46fa50e0a9ddc992ea7480ef1e7b37fd595b8c1b846a6903da8c2ebfb23d3dd7ce3a0c824ed8275d49009955d9aa5a115c73206b1b0f3e35f6f77443208acb027300b3d56df64ab9ee112720a477610191d49065170e94d1c418bb3ab31331a88a79f52d522abbe2cc0d6e083719655e36155a2c2a74324847c59384ea1bc3e76af333e9f66e7a38d7538be87732394595b14aeb5670dd2576cf01d3c65ca3cdb0cf6d7168e731e5925c9de6026e3ff0051346c4c8db2f170d1822ae93919781bd9f6f5e4c3572e646b153a173552098374c1a4
def B83 : Nat := 0x1cdf78ef4ef9a323b2806ca0c58decb9dddfd86112501b235adaa378198f46a384ba7c44dda8940878b84f69061ff866e0e18529e03b9ed8f6cadf418e39334f73019fccdd8e58abc6100afabfac15408038cb0f4024b25ebcbd5bf4c584bb2a72afdbf4cf2e6b5fe81401822a14fb30b0c9f7ff559982a05d59fcda493e3fae47a3232ea1d5392b0b90045740d06c2871f50f8dd38e0fde7310e0ae66ce680eaf65aa5130be5266ab2a808cabb2791bdd2fd48439967c1db87bdac84f6c91055071ea5d7e0c31d0249513a8d7fe73768e844bebcfb2f4745e3548c2fd593c85fcbe2a495f1a2348074c215529a019f5a58c3e7bbb2bf70276f44c8c705511e083388e03e492ff573e8799460d80aced87824619c75d778c551dc73322f01473fedbe692caebb40f60ca9ea2ba0f8769f172507e8c99a1c4660e777e41e234e9f0857d5a5493cd89cc1fed8d4cf56c92b4b2a1db4838f71de06db476147fc2b86d0c9d0705e6396716474f1521b4fc3af4c52a0c0be58cd8df55fc58187a68b71f8d280e2ee8fca941ac692fc2974b7be644eeb58f437d569bff21e17daafd14ea83d236a8ca5f1022c9deabfde3b9ae796fa553f82aa4aa30154ab109e7eaa732e94cdb9e3aada0de434688c093ff565980fc42d0b0185db17a1fa37317cb67f83b5188ea0abb22ba7658e5f09cb08a666fa6703154ad7eedde8916cb5a0259571e8e155b2d75282f5ac25d81297dc3d6e42a51b62189b0cb2c00f5a107f3f53400b5b847aa50c5777b9b0d48e74cf7e2651254d84f3c2d56eaf056ff4be88e7b013cede1474
def N82 : Nat := N83 * 0x278e2db47ee34873 - 0x144391c81bdf9f852c2bfdbb10ef0ad3de1bce33c952fc18b214c38a429a90102d7ada5be49f506cac6ca95e6feb947f6bab0f15222d58a76c4b1466a56d9709b44dd96ddefa31b758d097a8e85e0ee8c6976740c81038021c9ba3bf9da9abf79a220d57b8f92964a762504f43d083e4cb92c1008b3f5f4698cae4409150d3108da14ab6083e7af5d9e242926f45f20d302c29370fe44eaa2cf6d070b59f36ec36447ab2aee932e3f3e81f8918ce8a2d61e9b69820082723c500afa8ee47b6d1c63e77c2c330c01fd68b185c0fe86bd99d4911832e0e96591802a9104012b6ce3af18e9452878b657598ecde84e73cfc46fd5e468fd155f6d354d88b747c70309b5c4c56d7f85cfe3f4cf0081f87e8e444a5029d84db4df31076506560110aa51e4848d236fb0d6
def Y82 : Nat := 0xa7361c7ae753be7ff4c3c07c7e381406621faa1c8e92ddfa1cf7e7539f5acec9da7bdabaefb4d6904ffa0c729854d84a6ee530568dd5e9a19a89278f677496778f44a4c9f272e0863f93aacca77122e5cdcab7bc2c92728d1e24dc52cd86d49c102209dd34f359906f3e8d8df89f3b53a38ed5c6d4d87c210c66999c095e38fb41cf64c39c2102a2cec0715baef83a6e4d61a90d937d787f67590b266e8181d6882ff960292fca47f956e83ab4b804b4d05a7d5926de458e94607e688a8f7863194f6e491b15eed43e84b478aa470cde29997e4bc426186234c7ca5c8fed219c1aab7ef688368f561e8eeb1e94dc6d7f76fb91313c8657efe931bef6dc11ed261848850f06c246a7f5bc294eec7d03f81437f4d1daaa98cb76654d83c73bb978ebda4acb0613326beafc9d2e6797913066c2d2821da0e0cd7a8950cefea4550521217fdd4dc03afc4cbae4f53f8fc026409ea9ee4e0da95f3177b4fcb0333caac3198422af3c54c71168bb8fba35eb1b5a7ef4721f82661d0131d6923e64a38bd78cb2752113203200bf8c5869ac1b7d1418bc3c69f33cc659c399038bc44c4a9077d43f8a8396f544f1521216c5e3c91e17bb6d0b87df3ea95ba22cbba64b0c7aa96b40a57a10caa74285c8ffdfe4df7057fe2180f81fc99efd2c097fb9ea2984172956924e0ca7bd72a1ead5e359be0cdde01886a33816032a752647db442c9a2d45e71c803aa98dfd38be92dc2404f9d290aeaf663e328b05b2e7a56ebf9dd4ea124beca022520b3dc4d1a1bed3ee79af70159c4dab2aeff9c99627a41c6c1a127384d34e0e5a89046b984478
def S81 : Nat := 0xf6d0
def N81 : Nat := N82 * S81 + 0x1bd11bfa898f883e027e3ab80d7b45ca4a93ef01b96407dc45916688899ca88257dc6430941382b86a101f85b704f29afc6edb77a9b4056956552d7568039d24c36dfb696633834ae85018abef4f58fee3b3ee00d52b8b9ecb7927cc5ad33f13bba04819afd4edfad5f31e693fd4e0370da784407aa2659c39ce54ad423acb22092270371ef32de291cd70b7772c947330936114c55eba45fb137bc93239ad7eed6e6e18c59cc7673b9addb626eabf109e50db83cfa3046aef05330cccef9ad1dec6412ebeed54444755fb1d8c436208ef425c11f65d723b12b6dc726a8fd64cad68beecab4248db33f194a0eccb4dbdb77d4aa2bd193f45041fe195afedeb5ebbbf2c43277c10bc45bbe20a6796747181d95dec0f5d021445c7c9148db8e121428054aab310fa367
def B81 : Nat := 0x7a011740959f0492b446fd9ae9a7469bf76e4e6a8260bee72260d0e9d9a26774984e2d288573608a87b742cb3080b90e93cb9b4605d91a7422cbd2f3a364ded63dda9adf67af010cf7fc31b975a790d5cc8f971cbc187ba2eb531f4d5022e51c75e3fbe492976636a06ec15715c7056219c07d7280c1f58e443aab6d81bb9f8e9010fa68229559469d018412c1f0f2c690e2067c8181ce96fdc3ac72656fc2406e98976a2148dfd0e44544ffb913b779e25452cb325d908fb6f160a6f68960a1fa1aee022c4b838646f6943245deca1f0e5e3236ad671215b9872bbbcc290a36b3b82f1894dd34b96ee4ff17e7a8ae3fd4d1c5acf11dab7909d4caac5d1478f6030ba7f090263ca69267fe11d5d5ddfa1e8319173fb4f09b37ebaef7582116e753c27f2b1683df12e4dd23a2d0243b35704136eff7ba9e5b763be168a581b9f7718cb9ce43d27dfa34403b83a43b083d68870b98ca6106184db28ccf0fec6e6d26b471eb6b8e17a4d7589848aad4a05d4a8b74b0d69aad940e273a3f2f80f9925f99161a86e1a23867f5ff8950a50d3ec8d770942dc6e1e0292db1606d81df57fa03e3cd316d0c5b5e466b0a4fcc831fe25e25cbc038ef385739166c4e7c07b1a243a1744a222335cc8a9003e9186651337b45527b530314677fd8a2bc062d116a0a6084463f490a0a4a170907d0c9b4f420764b2251f472f2556f36f292637a8ce290da71a53ee3412c6fe6567fa9d3edced6a2863cbe1e2f797fccd1e8b56e7d6a25389f52c1f5ee51f02aae74fe9a2ba0b1de024ced952a63330f425f0b8dcb73971fcc8edc586c3ab9676891240d
def S80 : Nat := 0x313f319744996a2
def N80 : Nat := N81 * S80 - 0x32c9d813190441dd06fb7d34b1b4c8ac758712689684540d53c81d925e3df9775dcd0075e6a26d9ea5416bba3c17fa8d95508ec5b595623af7b5b17654239a988b430ad33e6be964ba5f96532348f031759552ad0c1b1dd965e155bd9872a58f394cb6ae4154b76f04e6c2a6d6c6b6a0557c72308119d634dd812a589c945194fa1419ffa18cce6b17963a50c8d7f6572847526bc6d3a8f9c179f36cbc3afec3feac454950c08bcbf4bd795f3b9b1987c63619ff238832b84e8f292308d859e4045df06f536c05b27f849bb12346ca0a391408dc04d878177241474cd638453cef51ddf1ab5e4df4421c332af73abfed1370aebd6705e3c1227b68e89ba2989db615611eac6a9019d5ecbe17f1d893ce45007eaf82f8ce6e181290d211a2df731c21c908c22463e7630ffa37
def B80 : Nat := 0x211cc038787a545dc4d56bf363148093a9d6b0d0cc71b323462d80fa75dc074aedbf844fbc7b645c051ac405fc27ab2d26363b674368fefadf3ba71a58d98f540f0ac4aae2d1e6a49a6d092d7b37f8a8c60c52675bb6a18fbcd725c02089e26a22ac9e4449c9bf8f0ce7c24b4961d4dfdadadeba8565c51aab7b0e8fed6b479240fffd548fd1992d144088e3e04eb94b869bbf4ad1e7c3a5dc2d230c01c30751247841a1229bc2f05211275336156a32ad5ebcaefb3ee59e7ba3fd69c213e7fc4c00d523c4bd0b6a2d3aefb9b8b7271d7a34e35e0c5086c332d73a3b020812e4974504b0fd1ff484e16d62973ceb7fd140f172811d5053d9b4208e4d30f35930dcff6ebf82ee118afc940e6dbbf08e0d19ba37a109c3db0d3407c4da60631e91248d75a043050d8f732f505288e844c36c0cfaf9c8d468993c0edb8c72eb530312e1821ff9109c1bd92803ab059ae221d1ec16374c8b8b9b6cb1534161f52252776e7c2ee724305c109ff76feedb40eea29ef71cb1364ad7344733904180d851c2c79c85484ac53f848355b0c092254144b9fe6366b3c6341d84f35912ca27631773f9c24f9b9978ea213bcdc18d72fcb0c4d27b13c5cb8d6f8fb502d6aba2055ca5a6c631bdb79a1970bb79407a97adcea2d96d5a216b14d16bc46f878d09d7088cb37f4292fc283c80f21c11b50108897129733f58b74bf259a7aae56f5baab7ae1c0304ae7108ee2ea5fc1d9b9beff6e1318391536adb6814ddb297929764c4a92cf6ea5a3d56790935eb3d115689882e12dcfd9377e30281829de72bf2637decf9d9b5ec52ce71fcd230299d9fdc1188ddd775ce2fc
def S79 : Nat := 0x19ebfe90e5d66c1db
def N79 : Nat := N80 * S79 - 0xc7b2fe4699f5330e23cc3de4b91dc53cb5495c6e1c493a1ae598edad6eef91a0f998941447aaedd16469293c4a6b8ed92974e28c73656940c929208026dfa96875f620eec9c43d46fcc8be41c30614ae4511be4904e2e58d8e5860df33d6c948726641becf046db979d1d1b8938df33046de8ad015a1c407f6d3184fb6b28da8d6b1c634c30268c17cebcb6434951919dff742f8907cbcc15bfd85297d37588aac532aad18be30c35859a01643c5ac1b4ee1bc534e2ae37ced5a53a98ef7bb62812afbfe7e654dafdbaa39e4a90ba7fe3569453de0ffb2a53e0a33253157da0bbb12beaa84c00c7579a3ac74c3d34d4d0dc319d663378474ae18bb9712366bd13dc0d9d77535de98d804e58a021b241ced86d1fcca3169ad13185df06985a5617c87473d1568e838c0ecd69582abe38
def B79 : Nat := 0x27cb25949ebe07c766a82b151f6898d6d892a9b0b28b5bb5e95968d7e3e987a106d0b582e9e64bb030eab15ede6b35ff24988a3a197f08e7294190232649f72eca5410e5a75827575f71c4f3e073fe5983bdd70b025b0f1aeaed61afeda4ee6586677c999e5b8fbe599ddead2844bef10aacdd5fc04109a280536b104abdb8f36105e3efa40917d60d58ad6d80f92c65c47442b3f3465cba9ffcdba4729e8a1b03da8b349448453557a8ac5059fee9b4aeb9a971f3c29cafaa4e4a6da9856a6e8adf2e24b5b45b83b7000500775c487dee452948cf5bc162250963a6a0d9d5c4b12fe34f347f1f5f1532dcb66a4e1df74e806eff3798551334ceaa5bf8524f18ae0b1cefc2f0f91ee740144b2dc5d75bc20eb271722b319ddeaf9279c634a0c2964d3213dde315905c1c97f1dd11c437f72f6de0b1ed827313018e4bb4579b222a005871b59a3bd8eb4aa0660aaaab904bc9e8aa26085f1ac820b02b7ae2e92dba0975e3b7a30a197b5a6ee1e3cd0bd1fb8cb424a814227551354c06b89d9edb0f4e5e417d1ec2fa7fdc57e278c911fda85b5308f20719552865de256cf1c1669fc4efaafc43c438f373b8b0a4a83e907f3563e9600cd97263cca4e4455f5f9b45dc02045b737c3df1c3fcd0a764474439855aa8cb8b6ab7da1ee86cb34e66d3b1b232e4dca9201ad517769b6a988187df6adc9ce5cb16a0f92ae08359aebbdfa8fc4a20367a6700894e1468e8ca89c30c77e5d8f05c1a4512f38e20d3dde45945b55558c5899d752a3170d1b15b49146ed805d5c65ac78e4c879eb927701ddf15ff98da501024ec98cf666522f19ea728a98eb96e710ab55659762ae1eab23
def N78 : Nat := N79 * 0x50c24c0f + 0xe58ba9b5559a3c4ce5e49a7caed0905dce22126b56361f444cca487480aad6efe28de46db37b71a19ea80f227b04741b73f7f379fd7303703f53f2723c5ef4252def69d743ad9bcc79a069ce8f72230467f3c467417216b211bb55c9f846db99c962601e0de4501f32edf9f14ae12cf3341c67bb8cabd87ebadc57ca7264ae8395c8cf4f289988943e070627576e5a915fe1cb900817227db1d8ad2da6ec23045bc8a04b2fff0d1b11b0123bf0f7c8c670e8223f7511254c1d61cbecc07fbda017206c265bcb7471f3aa62c80bb7d6d2139b1d8da7474fb6ca56f3a9e5d1a6775ed970cf6a2a8cd12309ee8520031d3b66d0e7ba03fef6d3cc46829d8da5d1f6b16ad5560d4894dbda75e8bde7f8821cc0f9f409d298c7e9e14c30004a2b983479e7a219ad38936e4493569a0e659f713c6
def A78 : Nat := 0x165f33c58423ad9269d8ca924128b1ed372eb82cbf2acc040b5505ef96421792332be3d2ed245df2daf87813bb5a2c580bafdd0041b7222702f75f956feacdf9419e0feba43f6a36be9207232c9b917acfe1074335ca4e01cff81d325c5824506894f7708e591ac371f63c6e37aeac22c4152aa2ac813bd15675b4ec974cb0357522d1e946b5dcc820ac6547180c106cb2e7569d25b856591b54fcee9baae09d1d4d27d85e692653dc9a5e1c0482c0dd6f6e9f2cc82d5e4383394a60c9da104cf206ad3964bd6072d2778f57f1fe0a4ae489dcff7fee0d70aa576b15990b5c722bdc7355e02d971307083bdceb3d792f79ba9c173461d1a139c4b0079ec6e9c99a77fd81a63f449f7635ce429e34fcf96e611ce8533bf06158099a1087131bebfab85b253546d4e9b1201048a8d9313559c2884a0c96cd6b4de774df89c2304f8f0991e2e3f057af77eecf03113d2bc3665c4748aa1645cac7b0c08bd6551f3a52579628adb401da5767807c70db4c013473540c827f0623aa19b3ce131ae465b02b5f6d0eb1daf0df88eaaa1524772d2bfbec43074cc5b46f34dc89dc9e4431ca18bd869bc3825c80d65dc188f845f88c16c6e1568aaf104f3be913888ff283c2109f97a9d993d40705455e7254d905cf7cbba6822e687a8e9e03f909f81e8f2be40ea512249ff881008750d59794700b22114148b15d4e905ccfd9de3c4adbb8935a35b3bcae4648921845b38b048e1f555a88d1d6d9221ef2ccff8fa2ab7f6f224ec82ead677b3d60a6a6f44e1a655c05c686d70a9b9fe79dc5045478cc8eb31277fef28cd779a7da7347e26fb990a825042f96150daca71f46cfb37470842bf731c
def Y78 : Nat := 0x164c2d3c0fe15de34fa596a2b140dbaa48ff4888cb32a0a7e5f04b90590ea2a622ad5ad6d1bfbf9670cf775ff3b6db21bc4c02cfdfdfca72fe6bf0ff523dcdad3782f1e410728dd8ea669a2af40be4df5f79926c4f8987cc7788d072b2e0e8e2ebc3cf7018315b77108206dc7b0f22a64ba4b59a1b28eee0c96f41311ee80b6d331332c52402ebb15b622f9299d522f9e0b64afa807656100190d443a019e3a2c43a5971560f4c5144c5b5c56504fb1213f0e2f541ce38acdfff5cb1fa572563ebe651a9d590b2ed591bb5880b256164d7bc42df6776744e43b47a0b49f60adac0c0e127294a5b8a04f60c12313fc406426787c0cc2a100f7f5aa03cf7dbbd3680322655311ba73da2a40b5073f330dcdeb8e8611c4574f97d94fa3436c64855e3cbf65d10b53ba6e705d4632587ea81edfbf4dd231cf67b2d9ed3b45d3c4ddf4b77a8e664ade2e0b094423a6a71c85552394cf920aaaba1337bd2e4c57262b97f8f43e973df917f403b17a68c215365b0b68656747eec72c628a7a5fa513d44a54885dbfb7cb2edd6b20918ad609a21bd2932e82e3a0591189ec4c55850aa9484c0533c876de4417cf98fbd71e1c6095382a6daed38acfdc81f1989d132b8971c54630ed32506808dc448a3add29c62419760d90c8fc3c697cf7453c7e6e73732bedece5aa76a4163e27f70c4d68effd653823b055b27914a85a48db617249ae7c7e1b0d8242bf0204c8d6c24f8f5afbeabdf9362b3cc4980fd3c2f7fc4af09c3945b49a0ef2d875f3953eaf9d10b41e2b903297d027c3f0aa2987f394b4b10c9d46a652544721eaeb20bca05c3fd15f263013972cb504567af6ef2fd7155dd9207767
def S77 : Nat := 0xa762c5
def N77 : Nat := N78 * S77 - 0x16e56672cf11e19c60b73cb49d997c3d6ccb2cbda8cc739c3aaa272fbba8238ab17419c296c65506ec5e47a8735a8242f20dda402066188c44b46d97b7c7dab85553c7df58469ac3dc2e41e96a64e7003a26ca152b0effc11c9af0ea1fb8e546474a3e5ce6e9636a97763f35a254816a6039d3ecdf2407b089402e31b178ab55401598a591d05c8b08fb09342dd4a5cf33ece23ffee970c886effed66168ef1969365aff0074cca480b2723bfe34a4070df926b57d6fa8ec211e159458387f418909c21e91f633472cf9d7d8e4dcdd4e9401960a496e2ae201d63419be7b14d06f30774854912b6c63a5a719fcee980f39c9fe55c5cbe42a7d5b6c7222c2f17368c2258e3cea1a1dc4ad84a303545412858b610382cb9db1dffdcfe5cdaa2bac46a0ee8810b5b5ee7cfaef2274eb5654246f410
def B77 : Nat := 0x136a5d40e52ebcb4c9d271b2be369c05d99e90781146c05e8487112d0df6f0620e59d4d8c2101f64cb5e7758de46237362e5f05d01ac5fcbb22aa8fb06bdfee341091adadde282f0753a6dd9e627c1c3b8031e8e2d3611787f4b84558cdfebd8bfe775b5f05559a9ec3dd890ec846406de359da784e871a4706c1d521eb3fcb6c85f86acded63f80b0e80d12573ea4bedc09e776031491af605cc92a7d93289f8e3500082c6ded592da9c8c15e7193a2e34bc537f261f956dcc18db0201b6e4c904924ba7ce3c0a5092a8e59f5f82024825eb22b25306613486c987a248d34d4d8c14d8130b8b3fb63042db264231a60d58fed87b7ecd8b964c0bfa14ae922aa7fb860a83056b1af807ede343c1886a3d71102f7cb27e8b99bc89ba8cd22c8ac6f6234bcacde6bbac7b99185f0529e050fce344fb389adae00d437210f55ad81351d8925af0cf24a50e8312792a6ed0916c6f99f83fa158c5f2d2e60114445a3594c26d6c109ec8aa8ce1acb93358cf222fe15010e9b81638266d591a5152f1bf89febda4deb2ebf7eadbcba3ee52aec45cdbf69bad5edf24a4dfe4569e167a26dcc8908b965e62c422f1aed27f8640d44ebb1dc394c5d3da354dd831b52dc0d25462cfe7f965d6fde4ba36f972c27cd6daf579fbe7feb094770a9c49c17faf8a43017ef43aef9012c3971f4c1c99b8a1cf280895de69091065a97ae91641f83e292a6f7767e5f13af8653f00272425ee7369de5f223bc4ef956c72200f2cf8d3fd3087effe6c3802582ccc79696481236712400ef9f2976ed77f172d1bf85eb3bd5d100e6fa7d0c81598eb3703abd21bc04b5eef5c4ad87b028e7f846b7e19b1f38a78f9bf67
def S76 : Nat := 0x16295aa9af6b54
def N76 : Nat := N77 * S76 + 0xa1ac0ab9b23ef35deca5f984040c371fdcd319f78ff5b183bfee1378be5fc0172511b646b7bff509fbdf4328a304692dabdc54b4ac790a9a167ebf8f0d57eedf33ae0e4d6ab004c0e6ebf74d5f0b4c9cc74d3c0377feadf55b20f40112f281c9703c300bdc82b4161fe086e4b34faaad2b9906ee09fdea81772f179bb14b251a807496c46b730aaef3f500e3733bc995ef37f3445255749c66f1745a20d7bf154c5a0bda293b8f0a65bbae78e254a0f0a5d4beabc059718111345153e015404091693da67637abb3afce33e462913cca294da1ab01502d0f241ef95659febfdc6a391cc79b8f0bab09e431fb074f2bc93ea29e911cb5ed280a3a8565ba4cfc332ab3a19fff590a2ab343b35b5cf08104ca3d37ec818b07aeb8ef49c712dc31947997ceae1d30a9b5d8f1ad164d434b714c4cb3183bb21
def B76 : Nat := 0x946a749896140101c2146a85155b4be966a19ef083a6367daca74e9ff7a481ff66c4e9ba68d2527a81091536a7eb9cef2d29c72799737967c0d40be54a434cd237aa10757fa08235dd4a176b69f0f5df896561c7aa76e40112a7fe0cf6af4213fbbda88460fbeec5f8fdd12b7728913737a146e108d9e69a79c71abf803af297d671aa55c5b1fb2c57b03445e301d4a919603f505e70182c5f6602c20bb7d755a62e6a8fec9e82f645e7db554e640b6bd9c3dbb42bfe76dbb09527d5cc04723cb425ed2d30c5d916c43a4be3afc35d04fcefd7c4ff9a9954c3a64158f76f7ed0f7e63f2168e12a299493986faf2011971e7c0c54b38bc1bb8b9bee2f9a66fa3fcb96e9be9badb4c39ad2f7dfb366901a2d822d68383e1b4dc1744732b3166111321f0a21e562219b9f26b416edc28dbad8754e4eb4a1e76e6ac5f04ebcd92b368937b61fd591cfc10c09d315f07db4eb6535665dd7de3fca9666e1c201f1373fc4e9e3c0c56597afd17879117cf68272e17a2203bbb82c5425ea7f25020b7beae73442827683ec75da618704ab9347d6822851436703ee6fdbbbc6715572516ad04b7ea86d18bbe85135ab76dfd3d35f9cd26076434736ba5b25af04546ad5279a38e3baf523b4fda5d2066fd0e76b6bea45459d341e82121be7806a4909b35672ce0cf1248c02105dba6fa8a60106866d722c1de942064e751199689b90f9d0a79189cf9fe70d35466e2e64f470977a3f8b061e865a165f5ae626c65e9928bfdf09e41b38b8da08a30806a5d88cd184e0c0c133d72c3cf20c69ab991cc2e9d8d1747bba1720c56b40aef588447f8825e515b2513c2589845b799484a58c54e76bc96e56af5d1625fdba74205
def S75 : Nat := 0x16f5ed69b6
def N75 : Nat := N76 * S75 - 0x328b1671f634dc0a38ec23e00c315580fb53de75d513a3e3591553c15a54633ba2cd0725d1b66e491c94afb734718e40d9b63a740cebe42a0a01d2aa36e247dabf9cafd93b4e623a92d8948b8ef80ec5a36cfee6a183e15ff02fe14c49fd1bf2385fbb543d0aae95589a02ff700d4bd4943f67bfc149d828d6986c3cc79b1c8a645f6827dcc09eeacaab34713e3398ef6d4f7a0488e6bdbf06d8ccb883b94d43a2c3790f5eb43ee531368bb8707784772cf1048e363831e69a3023acd80091e076893f19e4ecd193037435f02041e86c55205b8f058154473aec184e5a4065c34adf566f51e77b175f10e621299aa9831aaa7452012d06828770e39c6e74c1cd35f978c4712c2c7a1a161ee55f2dca2b0b76950cd6355097db798409247d33424906ede3c9ac303559aa58d69166d73ed014d93d20aa158e11
def B75 : Nat := 0x1ed2e158aa5b01fdecccc19612d24c0864eec606a23ff01bba9c714a32fd812b273703ab19255b3d025ea7640caaec6faf4142fb9b35c1988e1f72c6897fbeea3fd69df099d8fd5c988cda472b7f872b5b0ac9244a3495d440e44a0e817b8bc2b60728120e17fe9e623c4777f8f56006a4e4599faa9153adc726633b110c9b210eb9e63eeeadfd58909473fb2368d08374800ab1f800b2272229a506669db22834f6b5b7479b6d9d82f091b4d9055d87211d388bcfe173b8fb9f4c138b4010eead355e25cc54bcd594e684eb8adaaedc7e825710f48570ac9f2c111240a93ff20a13421cefd9cd9629c8d7827fa960798ead6a5dccecb207358a9ece6b281a3e1a843bac44209d78a3f1ead14d89eab1efe01faef84416061f91770351748368318fd9814511064df6f2d613b216471047c8c7db5d210071a56c30cd54b92e6bce872e0970cd81ae1b41092819e8c03b54348a24d93ad9445e475076d50b154ab3a74162dd15403d901e4c3f969a03306d2887c208a82a4f58b441079d5082ce291d929b210321a4216dc2fb0599f84f53b417ab5f5e4024f4c753c6acfe14cbf9da8cc45b95f1660fb390f8cdfdd1b3ec26aaf14717cc0d02802b12e33f5ed011fe65cdbce631e7c95017812c09efd0e073949efe10dbd9b80ad63826c24f74ccc3b2f94acabc6e1dc5d076ae00d3692430cd17bb5c66767782e5a2cdefeb5bf665b5aa6e57cda4312d444a98dc94cafaf11c3d356dc4c67ad91d8b93be2a2f5fe82cb6819d608bcd0e5741c28dfc3c9b0fe310bc88e9cb7203b8ea61d3048a51c3038e43d325fb2fc5c99ea2b2eb9bf73b47f1d93cab43657d9d117bb5f6bcaa9cde2dae6f8bb4101d2ccec72369c8557
def N74 : Nat := N75 * 0x2d6fa6a8fe25304 + 0x453d8f068ac81b7cd14f93372e7822bd596c8328d39feaeed9a5cb1eac300dde15f1195fc093cb22a47f3430f4dd41470011380ccc28a04f43929c7e76ef9cd86db3643a5d0f2851b38dadbe733f0e18123d7a1f0fc36b356e8a7447852cb04d22125099dfb99a4333fc98e9af9037eca61a566f8fff5aa6f336dec5459392f122cfa78eb93b705cbb658f88540e238b36a98af55bc7cd6f0682a7c9972fe12f4ae3a99504dcc321362de100a6bad281591493da25ecab5187866383e579d32dcd4f7d502936c63b017805e20e0a266f8ef07c9b59e3d8332e11cb3dff7350645d756cdba713a0e27c4d30c20e3966bfefbc9850c7d9d65b691b81ce1a54ab55baa662b3d8fd021f1db511260dd2eb5f290bc0be4ca8ee465a68dfafb14de38e7d070d19c9fb1a9f04686e1c4dbf2b4d8e374b03eff54c4301541f95d
def A74 : Nat := 0x11076febbe7f0ee6982d714c116555c8336f334ce98af5ab350a6ab824d4d9e3a5caefbaf76fdb218212a848d60eb27d08fba6ac5085ff26b7f6e74eeb3982e89c57096daf0fa6fc491d538340d5837820db6b5ebb0d8c5ccb7a2d9de71bb1c68c283d86d95a50752b04c4b9224ecf03bbbcb3f77d7c7ff2617923add007aaf0e935af70d92a59c9884feb16199fa797155b28ae72dc6f5cf890bf9fe8a196205603a86cda63ebbbbdbeef426dc692c36cdc96386167dd19651b503094580db39398154a3128091e8d577185c1ca1c35943a99d6f5cbc4ed499287687945946cae1bf07fe69b06c26b0783172c4a1de854886890581c07c2b0d0e333a03d50e623d21b5cf9da957512ebf9101c0b570560f9676d1d883d8f19c613392107fe2904938ef3a44a32c0ddc66e73e68912e696c6859d479ca8c946a70e2ce6c2cf3a9bd2be3fc9d9d6e26822385b010673a387eedefb7b675330fbfa43847fa664c33ed040aa0244a9cc5f4b6a19ac22e50abc042e2886c70e903ec6b2d8bfb70205c598cc4a9665b658c015d9dbf270ad3b4ef061eab10766667dd23fa9a38ea77bdcb8a98d14d0c97bee4833b66e01595bc9497bd6c93eb6e79193eb09d864e18fefabcb9f86eac38dab0a220699809b0d51d7c2f89f2bf0d2f37d219e882d79e9b561a5671cd114c9f689690ecfbeec2be6e281070ad76beb5506b6eb008de8eda21e83eb867165b4aedaa975b6fd41d0f1bc7a70fd79a014c3e7d305bee3cbd3b6c72feff81e2ac1b01d2b6979f4229369bd15275f29aea1cdb7bc3ea1a9b37a37a2e0ab2f0f4ec47dc3aefd72ff94d93f703f7e804d4ddc9254ef0aae410882a7dd5ae8bae29e18c0bab96db81942adff58859994b6d4098
def Y74 : Nat := 0x319205fec176f70ee2420c900cae3b63477c93a9b1a81774c90d9bc04c9f1bbeb0b3a96909153e754a454dc3f7d8361426126f8a1c6c6e01d62d748326f748a5f796d8e303f1fbdb7a673ebae1192bee9885d957eb4a432d82cc5a9685aa4027391b43ea0bb05b56f44236d6f4bb973ac128f50d86275ea9ced75db03a1fb5487aed4b38787e0b23bc8c31ae7e06a8b921ce5e1f69342b7e835bd0f711530b4b60ec35ff33200888d748359e5485b5804e2938aa9928bdb1e3987e7b877e7150fa6409e99481566759070b97670430064c2f2416404848366c5266e78b69c57de82f000b808a038049a8f4a5988c8f8db220baf091000990a872605205c420006d75619012e509b5687d557dbf83b0b1033151a9001cffa4841563c7df189d226b866b7dcaf098de301ab5a0ca84fc0835da0a1990d1e24c0f0ef26953e57116afa4fd2591001bdfc7cad99aad62c2ea2683a0c5db6a30fc7b104f8cd22b07e7c8e16bc56fd175413842f196d6173fee881b3e9f4a5433dd5550c806f94c3acc2d90e6fc48437c45c219de30645f758bf80c37aed7dff3b50fb81ea2cc8a53667678f6bc3a60e11eded374f97a68d2b4091c8c0facb7ccc52737738875502846384f2bcc2ecf054d16d94d7831fa67c06bb033d497b9d45e2627967f709c0202b58dfad57d65733dd167eccf480d882bb54ec1fe6a71d3644011e4f90c1c324af34b0bf0eea3d752e99a9586cfc7773eb3277b0de75e89ec81f1d9adbacf434322b2a783dbe6689cc28c24c618af780a725a10c25fd96d597a1147b8dc27c8106eafab6dd13f25a2c4349cea78a80f769ea74acfabf085e5418ba912b766fd5e120005db58ecd105d6151fab5a3e382eb9426238b999f8f83
def S73 : Nat := 0x367308dc5be4c
def N73 : Nat := N74 * S73 - 0x5c6b67cc7c7cf7e7eb7e347d3129942c895e50ef386176b38422a5b97b69bc666cb9f3d42c39e4cbcf77f6ba95c09f606b29ccb0489f21740c56aabd13932db75b7d7156e06eced68f330a9ed5b8a2960d317da4255d709158437d7d3109cad59865909d19c3a93fdd0c7f35368aa8219fd69c6fc3121be18bc4fe83b652d09c6b847c4db3759988c1a23b25ff5f2ec892e3fa7669606a3f83b07dad6099bf09df6b28b7f2f1c83ffb159fd9800e578abaa609528aaf27686f73e411bebdd396f5bc76778033814e6d088e737f23e2dfcbe77acd83b6d3d7d918e1a4afe089e36dcea266135edc5ad7f16d199bc38a7f4ce570a53ef0bce20523f095f682b8e3fcadf7f7568fa9a3300c5453886fe7e1165538060d9485b101b2eea558137eb7349d13a1883f3a2dd9e6092391e972f834f328f1544b8149231ebe89d2b6371
def B73 : Nat := 0xa3409605a8588c5f8d26e8edef7aa3a1339e02d990f9412986ea2965554f0410d6159e86a6b0c0111b21b15cf87f06d1175e14b9d69b187dbb17b14336a8b335f23297a7087aa46c4412dc355d8cb8f58bc331f919dd72e10bfdf95349d8e2c6deedc0276b31e8a23960417024c18ada42248056d49916785936a6b18aef3a96feee893a416088900dfcf9e22d67c8ceda5dba8e5dd111e98cd82e365fdb18b25b0e41db1d269ff925ba1cc21f8fa0c10a4b4cc70a19a1000540e7647aa9556b742825a05779c73329009c99771df1136bdb0c1b59266d96d948ac7b8c632c2c42f080e4f6c84a426484c4bb4886a85295dadee208226110594c8da669ff2900d8d30d38b53b43b5b1c24917c04f9037f36d779e678d637cc2145970039e5f8b5205bb13dfe5365eb99b9afbe12c5c42bcba9bf20beed48904c19732e7ed37291dce165a4620c7dd438fa5a1a8346e42ca3932b977fe534fcb5c8feedf63657c0170b0432ece80107c779e370122a898f81b26594d012667e47b1dbe365b1fc9d6477a3373e1e210a2779936993244794580726755f25d9bfddf67fa2034b34c2bd802b3696ac5430f3e882485eaaa9e5ac5e7fad1463cbdefe92a367463a3eb52855ce6a956cc476b36e42a1d4f8fa98a19c770f59a935547d7e1d0d8df031196a4d67d3980ab1dfb1630beed5af73de29ece44ea6430b7f1635c1a8861dad5aeb727b003f5f148904e9b7791cb44d36deea94d7a84c47e5f17b9936f6e10a1a2819998c8353c28bcd76caed22d67cb9daed43f53b26d890f5e36d763b862c0bb87354d6e836d241222c90aa4da83e0c21377412abf4f9930548f5315ba913e5ab56694389070acfdca56aa01bd09f9544ba3b7f382e6806bb46fd775031
def N72 : Nat := N73 * 0x24b0e1d26f88 + 0x3b065bd725ccb739f3908d6b463fca6a21a79c5b88b94a0e282d606dd8a5dacc03d9b048aceaa596cbd0c915b0ca812a19146ffcc9ac2c7dc95ee86b221f0eb1b18b2bf7e465ff6b2ea364d575ff0816a562c40d81a3153e05d3408c95916c99d0069a4e7dadbb4e236b2e38aa344de57447004ffd01bd01fc7e572154a35e4936c8beeba9e7c02d671669e42e3695164094a91e278de41075779fc6aa044f0708ec092607fb2629be4398c661f924a8f1ebc2d2e3e5edec8baa44938ffa10bd8487585fe9a9c9e378f8bacaddedc6486d451ce727bd8a55cf86f4e6d656707cf87e6933f0d1824036198caae1d43c7fb7e51dfaf9d29f0edacd595cca0762f5ceec280099383142616be6f83b7c3d2237198c4e9867c65f1afb550d74e6fcb799df8689a599e51520276f0408882e3dcc4dc6c51b63dbce572c9c53039479a72a0c9
def A72 : Nat := 0xaf5176b5e34a9f4fff35759dd96c21e17dc28549f24070defc046e5a45f5a233d33d30c18e5898fe7fc076056bf26ecf9a1c286ff31679ec890de165e809daf97345e0ee2ae9f62baf6f9541c901ef2bf316319bcff86bd384aeecdf828bc99909b8e62fec0ad1ac4b5c9718ecf290114f08b5e7a5a06dea89202044fc824a91ef13821b36d17af5363b48ee19848d331aaf15757d60ee8afd2bd2889e9e5de1f60e3480827f403e775bd1ead035414c6d2aae448ee462ebe23f2fba4a7cdc36bab3fc5aca3990466b63142621c853f942fcb84b2e10ee637f544e2de6c0c04a6df8d495643fda282f6b785aa8d67f20b3af855c529df0bf0d57832fbb7df6e84edc53ee8f9f6acd37884ece7f0a63ba9e0308eef688c89834358c8168512b2fc2a057d47f85d8790c84b78e03178820dc823be08289a6c9c0853f9552b5024518faf698763abac284007d5b4e53eb90f761becaa44610b9d863eb20834e9413b30268801519bf59573d1fdcbd6f8f353380acebdf73ce2e818edad365be0a721745adaafff6c920fad724207407d71ba0c7b822aa9aced45f94f2d48e892c877dfa633012844a6c6df642462023cccffae873ae21674c2e8a2fd856b54ce537d86092fd86ce1d9f99cf0b7ca9638fcc562385d34c8bea1c653fd49732895bac03db42e10ef4bc3d6522a6c14d3c6b090d64ea0e2e5f44931fe569efcb97a907e0ac316ae92c323e30a8a49fdcabecd1c99ca27304dacf1db6406b9943c80a9957cbe92be8a89eb9c5a3c195efb20c56a4262ad80a5fc34d2eb3c30bfcee0f19333ac837e0f495a18c7dc0362eea0bb44e81b909f13c17884ead3e50678a50abe2991c991625830bf38487818759edd1e7252977d768591cce00ad214e683d4bb5c2771b
def Y72 : Nat := 0x1fbbd8180a0b69bde7dc7cff29d2ccc743779c7932633058757f43697958ecae0de6eda24cfd62081b307b97663a38c9248411214a2d1bae539805129264d2aa5aa2b91ba61ca1e598538b0eca47c6c4c294f583ee147dae75e39a578d7f5b7f6d20aab864f78b3fbd8d288687cb410a557e3fff41b9a8557bd15ab5246cd8fd2f477f57b3ebaa653fd9f04c8b31ae37f7531ac9a9d7c0bb187e184650ca6a24081cf3cb20111bdec57ed42f8f19b4bcaba4b796696e6a63b6323088ab5af03d961172562bac115d31b6139e425081b070c726af96a244cdad0a05b92e9acc25883670a035b248ea89a07d465a235236a08588ba0799720aa3825671384142bcce7b68b4adff843abc14112903b409c15fdec8f07913b8c80eb38fc194083984aa97753ddae0dc7067817c2e536b2c6dfb6a5d653ed1fc51af65fc0c36014b08db5c2d659a22c49ba66c24c68f329d44dc9d67473757d2e2086c95400ef4bfb8d5a797b30375d581e44e57fbea8764e368f20ef15b0e2f1299eca2f7a10cb7a9a35f15c5882927e0ac1747659200c7ef71fc7246b1fe49c758db4895bd0b2bbcd9e64f64cdfcbcd4c510b028f3ae8a86bc74e27381be4db617cfdb1843923b69df7164056d49894d45b809eb96f4946daaeae8cf3a04a584fd838ff23dbaebd618bdefac81a616254718af718277f71ec97f807210ca3712d1af8943424ade009f9177db5515ef28d877d63d8608c28ccd0b3bf58605c14e2cdb667cd315b1ad9b977a297008436b182864fb3a5a567405d289bac0520c18ca39736ea3abe3040fe69ac6e5004e21e8d7d15c963c52bae5aebe823695582c3e5cae383b377b3451a59c609087552b49861c31864438af8421b505d056b0ed3326d87b9f1bf33f5df4db7c6
def S71 : Nat := 0xf9949e958002a
def N71 : Nat := N72 * S71 - 0xe51d4771e4343f735bf60278fd1b8abfac6a519cfe0ecdd99f902643889fd18ee6505a99bbab2523cfc373670d0013d832d7f3d1d83f7c1de224b8703788f52a8d9217ac47abfe4681f07fb77d3d31968e82f4bfa4b25e9932ad09fa9adf84889037cf150b0b26c2e47796009ea7a4e752973263920367b8ef1057538968609ece4b4390c7139bfa5b4ba9a33ef6e5c652180d365a23da212262b7cec670c2797a15f6197ff4923587124840ab5c570d7905f0185fd9c731206cd595fbb5ae88ad1e36821d8f50e2b4c603cc9ad33f200984973304d3ca5e1a8ee3a62428da98979aced3ae771fd579c47905b5e92c04713caeb3e7e97b5a5d52082d5e6177da22f2a6e76be407b212be0895328acc62f85a745d0e30fe44e6d3cb7cf321b47ac990691a1599f483f266f9eba8555bc6a30d30e2f747983ce169a9539460cda973dd73eafab
def B71 : Nat := 0x15df14d4acf9eb2a1659ece6cb7cc0b8ed66ce2b00d670b335918d92e0e2ddcc257b3497c62c0ba7143e841fe35ee26aabb8380bc082691c2b658f7776d06713e521e85e5bff9bc705c022dadff947f5e3e05f641fa4d0bbd035cf23fd9057329ff90a8cdddb1173b7437e75b918974a6b81e8a988498d866695caa4195fcabce0591fcfc533314b57977dd1c49491878b449703847e6bcc7998eccbaeeb2dfce3bbe8f7dcef315db8d7da4ec488f6305a4ebb3d54a0b48cdfc0d9003c11f7d74ca4cd2ea622440eb133c447e14bc8545a75c7c84188115460250566e7fa04864375131ebf2ef861be86dd58c856f1ca369f6df3d3b6a3f439092986cdccfe79ba885f1beeb18aa82a7e72c7473c877c1cf80f7b4e6c61db9699fc7abe309b00b8bc8d7a6d6f0f01a5c50d3786d8c962d9b7bceb2ee6d862d1a8f39b2567f63dce4b7c26025b00b0d69253387d978cc6b977e3137c4e9a3885172a38401548372e0bf9e4ab774516bba82943a2ddd132c894e8e4318db6e3641dec568a27b7e79540567c5764faa72902706dd8738ea99321286f6a5f510242b1007f60fbc47fe46b94c236b5c386788eef5faf04f99257b1dc10ddaa6dc1cf088adb48ee1106711222739afac2fbb8753cb4a2241fcad5afef7a762262ac2c9876d1bc77e8ccfecf3f1b9040660c965b1d7d406ad20b2f3cb6195b271d93669064b97b0b2249121dbfa6154d4ed918fd67b2f798ded093209dc7085942582661e5622003f73badb809485e679c8e58e29131655f3f780ec5daea65a166bc34b6639f41b955514f0cccb4a293f21ba43492b6d774bdf1f30ed0f4860f672362f1e8ce216143404c2eb5e1b1d276c077e6b6e5b9e99668637cf818be1f3b5fc35368b0725a590f4c8442b73a02930b02415a
def S70 : Nat := 0x629f758ab8e
def N70 : Nat := N71 * S70 - 0x1f0324d19bda69942a499264834092d71291c43fe407b5a9237b3c8d4335251cce1e0f68449cb67acbc012be80bb8b338ff9ebc0a6bb9510787944a31f055dd8fb3cda1e5a1aa0db8829c98b958888ab6f9f4d3ab79e4f9e3f38e25ff7e4ee2f09ddf45b00c9b55ded5cb6e9e8ec1001f47b46ea1d41dcd604db0c6ee38930b719c42e23955c217b3ba0ab52eaa5bd65661c38d35dbb9e02d59c88e78a1ba5482a5241bda2dafaee4cd5f6fb7afc9629450eef9b147d166eda6ef4359851c3739319ccc0b3d1f4e25e15476ec6411463714335626fc541b6c4eddc0caa7ce79cfebde70ae59927d50fa4aa476d63b049bc31a06ff8e294130c9f7c31adfad490708922a343d22dbb9bdbcf3dde044b4c727285b26b75a005caaeba3f35f79aa6140cc4a931b0f62793723c18a0789ce9d8fd552d3d1537cb6586d0f58920a666a0d5ff28d32cb686d
def B70 : Nat := 0x7cf57422b8b9f3972021adc9ead95a6b78007c21e6191966c824563fbe7d7cac5a3b4aba30d01bb470bd9959d68ae3603245bc1b95208395a387fd3685acf777436f93d6f79a5f3645f192fd7f0f81ea9e3591704e0c802a7425398a0d6445f8776eb6ef07cd257181d4ad936b9568f2f6d9f5dc1405e9ba177ffa58ee41e598d40367899c3acc9117afe7c46200bc16a779a99ec296e79168e2685618f95553b94af748ce098241a2077ac7066b7666632c492a9e399f5ec9b8f51cb5ea265dec6c9bbe3dc2f08796820149da79dce7450c0f82fd59165f2beb7e4b3736aec7cd76f70dc6313fee08cacff9a89c8de52ac77eaccbc3d2f24392b7704ed8bb60f1d931c24eba1dcbdf9416e8a47ece87c55376cab166b54d97d36c4639ae98f851395407f4d5bd1f35b4150a5427e0802bf9bbfb25e0e2b6c7e6ad45696ba5452e7e0da63f0399eecc51b93ff0e6ddb8eb24d7d7b500610e0339339278a64399ee6f1f5a6fcb4c98bfffe35e1b551f70c7a417401afdb68a84ce80c63b0c4f2c6ba5457e55a5090ea366a04d533ceda86405dac8dc5cf6cb7335225ba68ace4a701d3c3760a61a4cc0601c52f6ec698a15ea63c1444a6d19d5145906a337a5bea01c9e14a0f72148c9c388c6207b150394733127f02600fed8e69c2704f4f3d6b56da12315a9e7c30e737ccd78f0d57869ef2e439a86284885a533925ced081e445cfcf8379e50fb98d4ce80bfd8c8af0757b0db8ddac652a07c32c1bf1aa914589b16d810210c1215850cf3aa861c1a041fcac466faffd0ebaca95257804d9ec6679d7d008ed6db9e25fdd8222c31c3d1e4d69b2c631daab46499ba614f6c24dfb431e348d3b3c2b5ca579595f4d0434e2ffacd6bc916d80ecad2819e4c5c5f0adbfea4802677d3970114e8fdbc0e78
def S69 : Nat := 0x9c0308b458f10b
def N69 : Nat := N70 * S69 - 0x13959310b7cdce380b2f0cdfc797ad70523ef7e73e53ef60fc02195544d038c2d4c0d96ad8248c64ef1eee570eef778982189e3de667d5f0a8ea10f39b8936cc163c9569d7213ccf055d6aef4a03f9b10fe85648af250579da88f878895d76f8b968b049b0f6535dc8b68306bf77f41a7965781e27806dd23986c8b5d928cee8e3ecee9a5dbde429bedb1b5e458449d1110fcec4c712e253160cb11d3484bfec77a29a26da9fd73f125dfa67903beeec5646db3d8534f586c82b092d617129fdbb54a35864f2ec76c6742cce5f676b2a473dd5fa94129328762001ed9ca9326a9918a4e72db137f72ecd9e5052958ed0a3cfc935c7fa4ed36a0356fbc39e4a5e6ac4b9c17a7ecaef6f50ddaa3071c81017f497e271c96434d61e795f6a088b375ea1ff7195a91bcc61dba6f6b5e79993a7455fe71cfb984114a1e1f292544facacf7002c87a199d25d66422
def B69 : Nat := 0x6c3bc585eda8e5f3b62484c2f2c457136a3d984ba4b5862da9ec8d2489fbd1cc9cba33b8e786abcb831267ef31a7c1abcf5a37e650c409e4f0456d5d5317a9fcdb1c7fa420a0ce21e382737c8dfffc25ffd692819440ec2b69213c9d7062021a81a3cfb13a84ed8421b80b3beaba4df5cdc4e31481020a697184e3ab2f4f10391ea29c48086ce7510847db143e4bfbc6f37be11f1b8bd658e9e7262a1c346046556c0398a47c85ae911e48525e097aebc2b6aa95e023eb272474344465f23fe03a5123def2468d01c156b55ba79070c0f40ca0ac4b3ecdeb09807fe159c6c3b3ae35fa7ee9a8b2e132b02ca3eefb2bc907b713414bee95d01b4f0cc4180eb434e4839aebf7e83e14cc35192ee2bea418a2b67893cc56655ef8b59f50954c0b185ace9834c268bc07bf7d945581d742c4e139e5c105e65910a30253296645b6c30550b562caaf80981e550e66ac4a68c347f8ed20c4111dc335671848c6a080e37bacdc5ce0e288183d21808240a622b9f7fe79832fe5721a82627d5e220078d03dac529e36a425a93c0ddef6c621bcfa62b5bae346aa530fba6c26b6ffa91eb004b7efd5542e7fdc90190221a9da8691ca4e8d458907a154daf95301a74b3cc53b59a5b4f12bac4e85754037cef6b8719eb2d4fcf6020d9154c23e29ef431e8eb740601c363487d6d67d6864cb42045a78f8844d28fa879589dd83aefb825e156406cc2a1ed3410d17f15a28cf185057b349c5c3f3f06b06a00d68086e8efe92f5e215392c293b11a071f3c344448b6ca0b1ef1b9dcdc79ca494819ff230b09ed62637e0f0cc1ee2156b4882da71f6a457ac706fad4fe97f6f12fe48d38283f8296f7881558e3f192b6ad27ec420cca3c18750b8f2a3c36b539f0f0e6a1db13bb38a83ec273f2a38045e4b32487d9e544ef5fde2b9cf57
def N68 : Nat := N69 * 0x11899bf421f234 - 0x61c6526ffee63586dbd6bc6ffd1cd0c0c27770fead5ada7b140c88013c5660db38e72b28e5b6f7fa4d90e82d6e5d5c88f73383e32905f9dcce25d2c3ba9e510d261d502aef452833e1d7c264d2c08ff1e4bcd08f700e1a918046f6f7d97dd8990d80f15f698845c73d3ec009008d39becbb841c63331133ce7504f864efddfb1bd8b69c8e1d743b3c7abbe18f3f3933b108c0cf01a4b26db70732357a614f98744b9379fee94d0d283d5795ecb0398bead99d6ca1c849bd196db1a493b4aadd6c79bcd48d699774e11950c8a33b421a47e5d3496490511a532643b6ec350982e1cea19ba67ea081bfab775438ac6dd94a56c4d99c01b2c4be40532febcab21a405e81dc57ab646a63fe2b3c49bda5dbedb2c84d9d067a1bbc9ba1e67d7cb9e0d453294a50e47b63df0e4a734eea838a5488204eabd5fad53944388d378dfc7142e2b9770ecd166b73cd1721a551923
def A68 : Nat := 0xb8fc38c4d02d8556209cbc88be03f347b63cbe425a54454804b599fb2e12f8de1c1c385b883b0f9cafd5f6383e35e7804dc689c19b047ac59f21ec2848d75e3f5120a2da6ebca73eeef5e3f1c2226fb0eb3e94819b7268215b212dea74df0fd2e3b97c8dd13bc1f73ccc301b99c801016d01a7b0fc1ac2308e0a3346ed9ced7ce7baf0111c6bf4e7fec8f5551d4e29bbb1e589bd37b277f579a41f92f974b1fd1fdb7d1dea9556d01e4cbed80e14f84d0369812982ba8cc2a51bca15c66e5dfe2daac060e5bb2d812980c5f301c2d3209988a07023a210d094a3e81527d8e53c7f602972c90b2ce967d79fb2382cd8fabd037cd498c3dfc89ffde3778b33dcf9d97be7cc041be0a4d1ad5d065bebdd69ef9e8b017045fd810bc2002816aba696856bff1605d6a69c759087299bb8ae704cc30615216b6f463c27d1d9ab7e884d2ef7d460c97e9ff48335cf7d5f71dfc2a81bf17a3f9f2a07458ba58b0a0433ae2172c0ca57d1ce07a2a192b8e43bf81484e92d1efd13297e3486a69c59bbb2bf5c0e5ae90ca30bc9b8cc59fa942e776212ae7254861b848143d615fa7e832ea188a38d15502ee4b965cce9c697af55c04e7b11eb7c7d45ca12d97e961776bf825478465226ad63ee9661717692ccec5abbd640224d6efc9c451802314f58990757895de5a45240721d415ca8d99cc3757cc7297e867d9e29800f0f1862d6640e2257dddca90a6571c9374c7f5f542b943a5c6ddaab27dc049b558257978c80eebaefd13c231b7e17a17f2f9912f702d711c12288bbca46b8b9e947fd3aaaf9b38cef45177333af3d2ad6055b5fe5f66d617bd0371fcb19cc6cc2a86f3c12ee297362dfff28d89fcc0a3790f622c003959dd1dc17b59a195182a16388d5dff11f281b6c657ada6728de7d342a808ea775fa311ff35aee53fa6f2bcf84112
def Y68 : Nat := 0xd21bbfd92c7668f9e4a75b1fb958720b5b26ddf7c5a22fb57aafc556e809e05ad9c83be92bc5c6ee4bb9442ecc6bbf3bff07e3d1e4ab3532cff7eec4bfa83b60137094c22e4dfdd545d177ea7eab97756dafa0a0fec18d686b54ae36c5f72e363b1150bae2d81204ec0d8c8e24ba15455b4a323505cf8e1b29a3d6aedc2721160f1dbb5dd9e5217243dc28852da396bb75ead0d90983741965feea1d69d4dc43f3313d0fb0547e8d8ba9748f13b7c8e14627503b2c09288cd0da49c24276b24b159549835922c117087088d4ec695fb526648a84f33c74714a2b20df8d0214685108bd223e2a567c577721ea56f1deabe8b00e7c61a374500c5369a91b1cefd390a3d9729199f2d1d4624bd4fe053f80c16cb57be068f5f64e68ed0f63c71dc7535235898586ce4d3f5a0c5a52560bd27f7c9bb84ff3cc35474602ab4202ad6b8fca941267aaa349af8634275822477bf7a2590222255cc61c88c1348fc60e4ef55ebde6f9575e027939c68d4d311f9360c2acfa4ea404f85a703ea34487f0f96000d86a36bee24ca1c9ff7c0c35b10e4f82f415e5f10e71f16931840a355668e34c254098e195873945405d256735e18cfac6ffe3cfaf75f6b4c465cccb1e1f0da60ef874d976f7e2d9b681c37dfbbb365423e8fcb11cada661728f0ac74fbde9ad68b44a51805c728c68c43eabb81e55726c753810daee87ef8c90b105d1d00777b218dcb495098685d88f51a299e24b8865a637188f4e6e69b8c5dc68018fc40fd6d121f7c5f6a567194bd3ee71b6cc6a3c016862c0cd39d33caa99046cc0c0a9ac0c8f46979581ca2ae45794fd5128e837af155ee68b63824340850e779ed479eca0762ecf8402c56eec02407847fbc2b6f738f4587c853cc4dcbe7b7192852995e414eab80a1b11801a3cf80ecb6cca329e3755c3dc2cc457a7493
def N67 : Nat := N68 * 0x13b3f3398a976a0 - 0x83812e95d9412cba8948ab5b15f27fc6588702b3805c626c865ef7569e75d4512cd9dbebc1a9b8503857ea6bdc61bbafe429e82018de4846e2a51e31322fc50f76c209d2037514b493e421280298969275060699af68a24f8ec9d79af0790f6355d5c962b18f8affcb86fe4e229f24c97f2d4ce0251e1ce6e6d1a406e15427acd2733ecbf5404551fc1d3e66b0311d1bd48e37adc1a4281f3ce5d5c7b487a2fba5407eaf829183e51c92d963d123b0fea6bc2d461b49d3f423dd7d2140972a6012222939f467ca2d9ff83085d1ecefe184cdb370b8c4e45954de5b737a159b182a63744a3d1babe446f938c44105410989c83833dd1c13b8011772f567887b312764d9617f2b6e76bdc9edb14ac20342f2debba5d9074d147f5a84e6f33485f09621aa8b1349ad36549409217261f004351415335c4ba924dff4179e9fd76fbed77f4a143f8f4dcdbb3db8a22450d2f6cc33f
def A67 : Nat := 0xa4545422ca7d9b113d586215985afaa14188fec070ec8bf6ef1110b84feb44578b0236aebd37dac7bf5933c85d0643aa0fa2c69127cb562460eda1b7d7b9915becca21f78b4c486ca0fec6709499611b697d857844b60629e52190262c3d6da55e0880ac7ca07f09b2c449d9279e1ef571280fb82b46269a332e9bc268caecc6e2c4ff6bfb68939224fb698ac4f5cd98e0c85ec42efd3092d64aec8184648ab6f141b93b7a679b674f48788830998160b925c07c41eb72fcd8b92115c7ceb7905a7e778673b8437e9ae138ba48320fe0c6f6766e3e1cdeff958cc487f6fa913d79c4dbbd991bd3e1e7bb932747c7e9894c8fcbf251d3ef0596feb486d615c9e97eb083a39e5e0e8eaeddbb8345a782a3089d9bb49f89285aa5c6125617b20dbda6f3b30c210e1afb7722de72c1fbe816d78ab9b858b1e3a618ab8cdc956f89ecd54d25d55cd3f5c1d8e13750b48ce4d73541c35774a55a57d2c06cdff8d29d984b443cadfc94dec11aaf7d4bb0b2ddb1a31b3523a995efe15abe5195966f17b46f7820442eadca05745bf4a9a842be5caaaf1dac61d7c5f1850b02f49112ecbbdbb6b00230975e8e35534dc47b92268537c3239c4506370a0e7e2c76a4360568eece5994f2ee239816d6bccd8095a9dfea8b206c047b4aa3d11e9e59519432e7a8256ec0a09206a6d3d66328a5883ca4f8419f23ac12da0d29fd610a7d17568249e973b58e1dd9e3b383d3c4f529c0f0297b3b800ddaf81026199bb2e41367af889970bdb466d78948a3f400db627db727a1c0c7cfd90ec8acdd372e7807a1f84265117e9c283b85dbf9bf471308f12a397ac7adc4ed3d6fee93c0ffec59de5f25600562dc2d623f8ec3543142be734b01f1a8c8c3bfc5c802e1a8cad86de8fcd4740e02fe85954133a936c88f8e8fbaa1b29ab567d504652db5197ba8ee88ac8f53d6836
def Y67 : Nat := 0x82e57ff823752bed236bd73b01b2b0293557481139eb9f406e0cbf28870cce9b3e5cc15b3a7f884ef8c5391a5082dff390006b90553abfdae831b32118c6a6703e32e39f0d9d7a22494ca4e422da4da85a2999aa4892fb3af896769a7298f409c397d376acc86e6e677c2af06bc87d547b759a479dabc5c588e4ad9083d210b32a0ef7b24a98e0cd1a4fa037b52de2c15dd24eb566f63af1a05b05d1993fd1a90924338494b3a55d92707a1c2266bb89ac27fe314c6d5de54185d1adddd44cea7d5833a8bbdd84662f601cb30bec17dd392da10432c61a9d26686d772ef198ebdaaac22be2fa45285628ae73881efca883f940a1ec75d44de80eff67cd602500975de37e6708d461345a24e7cece5844c64cbab7aea8e7996443a18b5e92eb0e8276628fa6ee765aa3d38ce5002b8ce6d2966821b79af9052585ad8a3a6b1a7ccad5e548af6546a9ffb50e179a1e8f699da2893151adaab63262f54178e0fa5394d0348703d362be594cba447d994baa038bd60b4de931384d01607188a279c5cead1a09f0e6a669a02a69c4cc7bc224e6403b95cbf74ee140fcd248aef78cce9137f3d8e03196856b3acb5b8025cc0a21a59fdcc1154dbc5118b50c4542dc155059c8aa9d8189f2c75952dba29ed28bffa872d8bec52e24e5d8019ce640c29534582ec8b0190401bc420e04612965884c2f9379fd03a3d8bf7127b8ea8cbee0ac563833f7d4195bbe0e8a926bcebf93d9fdd3512c3052b2307bf4c47517e29a078e98e50a7649c78e10d83ea3be72e1d0b1779176c531c2e7402630d8a8ebc07fd3477d59f193738f06e0998de3d6596143a4d9b65340ef6f315559c043b589db4c319f791b31d56be09b69b05267aaf310413999602ed144d329e6110a0071238e9dd78e3228311d86b450a10e44bfa502b930d11e401f3040dfc78e4da9d9b3f3b24b2
def S66 : Nat := 0x111d5146744f
def N66 : Nat := N67 * S66 - 0x1f7d947b9e665dde7a5dbea667c4e85abd11257a6ed9fa8f597a0b55248013b91b0bc3a89adad8a813f25c3e47b022914d0b46611d6b5353bcf5545946a1458081d99fde779180a2b768b314265e451e8b5bcc8e96f93441e1957308c68e6922ef3479e31eaff1da39079e89073aa61e11544e7ce493cae794a7146f8e8bc138b4b84cd8bfba1b3a900c24a2591d0c9be2deb758f0b79907d782a71a878aed1e4a3bc25cab4aa06b898aa605609607928b210ceb75070ba634cb90fddeaf24d3091b26121af150c9c7d5a7e11453a02ed1fb5fcf39f44b3fa72a0468970914ebcc1348ea1ea150ce80c0c9b3f640f00b102a1b227fdba668ab8d90f835cd201290d069e53f4c8d2fb83c2149757c331a1076548782a9557980afaa9f20dcb39c58c33792a872941b6dd9c1d1234ff525d245bd1fc64740ff0cb5dcac2698b337a134973b24e4de435b59a30296a6e0058f713c887a0
def B66 : Nat := 0x4d6164c409cb230b53dbc8c012066d521b15618fa68f080d1c68d2414145f5b49ce18bf0e9f265e808d9e00b929050ff19c17c8af2ce669e1f67126388d2e0f8e08358c3a8ca229f52d8ba0ce70328d5011952291ad632ce0cec1cda40aeab5a23e05541a9ebfc2c95fe0636df9c3d44e433601c20896921e52d07b02d28472d130033d54656f8ba25dfb2f65bbc55908e8da2b55f39eccc3d108b0591fcee9877c1ad5dc7a943fb64f253974b0502aa04b69335e737625a5eaf8ab670b5fc0aff47c7f18bb76e590e33df15075359f3fd111d95c3100c8c8edb774b53e09fe9115f582f6551e4df560fcc860a37aa10610a710e04ccf91f14a9fe120d9acdbce5b6609d772d467124367fd7b78904356d5f4dc8fa985d3c17e8e9ca2bc19dab6765ebba2cb43bdb5d98ff3ae19ac8e1e713cffdf14f2dc21fe701ccaa2e3e367ac1811b021262a4849ca4d5ec9e795dcfcf69b72186a4823f7611d6165b93b31f96d6360ccd9d3acab54ff0c66bf3012e90929c33cb528dfa8a278bd5141cb0a31cade31323d169c4de3bebb3959386ff2158ca8c45689b2a130d3a316876206a9ed58006e7f992b78f6e68f1118bf0eaed1e7b3ebfee5f0237f4c631cdaa54aaeca48ee5fa4fab50e103d232a2258cdc58d5c50248dd635e73733fa77537e057f1c1fd0c68392f2f91e7b5c258cce0b4278a0fcc7b2f9f8bdf47537704121f4f702443dfee2b0aaadebe3bac99988a70a70882c221f7b316695a15999c10ed59f22b54c0136cb6fde7ff3b0c566d1b65820f489facecb521e4038527aa1591c86c72225de6fa9f90bda4bb8d022056b07e1a36d6de0e06f88b402b9f72d020e422fcbc4b104bb8e4262544861720e4044494dbff36ca097b15e9a338e83c178995e7384aa162b8a7f3d7149db02552661edc7a685fa05bb7f5c73549ad4aece2e4d620f888b1e61f84
def S65 : Nat := 0x866d0de2200
def N65 : Nat := N66 * S65 + 0x2d8196f152319d381714086903ffb1a1488924eefe2e59e7d7bef5add7ec5c29ab1c64aa89f8d83e8a3fd7f71dcc692247aca6b79df0cfc21b88db3e089ea9a6cb023c276571da668684b22bc434f99455b0f3fac438cf10f9dbc6dccdf776003aa7c39b8e2daf610715c1e7d6861036f42baed3b4bb46000ae9885bbef7d6c2e9297386c79eacaa4fb2123514f8a595f4d6c132d5b8c1095ba49cb8e1cfda1cd72a106191cb2a578642377e2d1eae634ac4057106ce7192f11e4578541b1aa99558d262b239b5775b092acf74653ac942d1c9c40a254476c95262f39cc68edf161fabbe67685ce8e6f4270cda81962f8c019be7aafa1224f1d2fe408ea4151ffe80a5f4f38d4c817fa45367c6acfbb21f75ea56d1ccf64d141cec7a9f3cce65fe16a0ee23ffb7db3644c9d5274ba53e30ef6bfb8e3ffae3c036940d5aac75ab6f1bc1ab512149aa2bed259440603986a2ef3c92de6ae74b
def B65 : Nat := 0x2d5f5038c99097b346ab1e257b5a718387ffd31e4aace4b5a9e98a1e4b0023e7fe6bf515a853eb4acb2ea8c64f6625b5f01265e11ca1bd4e654f987304cf764e3db7eaaf20cb3f7637aa53bd675a33c5545452c5124f3e1dceabf162ecf1777d58f1a74d0a295ebe624c6710c8e0e19f93d06961de64d8a08899aa2f6cf4a626a3968771055918641b6d1de7f73f52b1a05d8e17032a5a75e47d53e7f8294a3a6dcb020e2de0aa41e360e143a3b43d90e6e331770b1c259a5a11b26d703991c148fd50965c9b4fbbd73abfd79274ecef09558d7da6111f878b7f03ef5864a1949c5d2bc4d19ed50259d73694e5d7ef7a41bcb170b9b7148efb5151a654682d608523ce3d4d69a776396b8e1ae45fdd74762e2556bad746f2e70a92728a93274669f7c36ea5891795cdaff53856d64d56ed102326392a2857efd484615d608567955190eca52167ad7b378c9ee4393fec0d5b2585792cb4f69152a03c4f3a191b42b1c9f51c6fc7937566826b68bbafe5daf103fc6362c2442f67e67a5c4fd96a6c12bc89efac129127c8bbce3a26de63b62fba42ce15350f4c35999c4e2914a7ea3ab9d44b6c792cf7810a0364f55a02c395214732be17369b57d762c3be968ee6e3fe4e485b9df4f047ab4e3c8121ea579e14d7188762505abc72ad1d7321f6628e156eb4c9f8ca4381780c71e7883cc65c45bd05c5475d9fe1429276b659323b0443ccf286848dde66c33555d318a3573ceeb2342fb1248e9af88edb10768e54c5284d78a0209f46ff597db0f72ad322fb13785554e8556421c7bd9631b46b8098be20b5cb653783b1d3a9e95f7f6cf2a3bb726805c617cf3703b3ea4cc27f17db75f21f50abf12ea7baee2140baf4e0f0448493720fbf762218636e2551a4e766ab76f6b59ba76867484299b884925fc281334e86b4118969d5ae52d146b81a0b7b04382815f7ef18a24e0762c35
def S64 : Nat := 0xf66052
def N64 : Nat := N65 * S64 + 0x2099711b33fcefe66e94628591aabac642aad9e5e4c1bc774a84207f2cb8283faa62089405ebe41a5fa53504cf2aa88dfd701eaf03d8a596aa209a0e80c8895370ffe1d41b9e54a90b44fe7dd3791f0406d99e461847fdb1146bf18e9ed320d1cdab436babc3d5deb981b2d7ef383f0d65df60e97fdc4dc18114a697e7777c28e60faf6db957446d10fa7df036d4c12238d8d457ad24f9c2e20a81d058c58dd3a5c3b3eb6778abbe99e7cbc32b3fa17fba208810aa91c27a489fada08bcd67f65929452c36212834a4d255c2cc7cbea2c40d05af19fa07d12fae3ae48ad1978134e4e607c885a7d6d5bfc4c2967eb4285ee6731240a72655f4266bc31f3c492f8ebfc40df19dc6754518aa6ead1ddcf7adac44640397665313a66573cdd01f72f2f03ea6605f15b96a98b217063eb66ee200549d3c474d49b5a94425adf4d747120693c9f33bfb78a17b9ce7bbb31f5fc43961af8a7d31af17
def B64 : Nat := 0x58c1d422605c1398f147bd1a955dd029b9b499a99d3bc3422c0dff365e84251eb2e9673051af13bfc271d1cd8e5a1e8c2997886ad0c7d669214c0788f0f29b1b0a9d50525b03b3cf8f098229f06dd634c58f7de6412b27bad63a5068d001450d8366894d03621d5534afc4418002cf59a96333bb52bb9b0e091283bc4cbd2160d095754d4d18c6faae7f7e84f0bbe084f0b45b2a9c90000d76c62af21a3d6bbb72b8428fe3f703dbf9da219c4ae4901ae4484031239838966728b6115c26ef151d936a464101374a7eec0b2b986b80e5b71e04cfde02f6cd71bc9868025a082bbb21fb2107a60c378614a289f054c9f0f6a55787294d82a9e302da07a586df28ee7e3f49eb71584680b0e9021a07237649d758f61f31694e31091bc189f28b86fa0382658c5e6aceb97e03cc74b90261bd134048295016d0b3b065f84f39ae36fcc9df69e1853ecaaefb70406292c1572b06d19344cad3906d8810ac9e47dc3f45948de10c2c78f3dd89c964281273510727bc1cd1bc55e1186088617e6b176dd5a684f5dff52d674e5e96f4af64ae576717d839392e64e11524ee1bdddfa3b9c1389d28c3d7bfcdeb6d7afc711225295b2b0297b33ab4cd1caf8a2107cd3cd83ab8b43b949223c06c0b51aee9885b3bb233cc67e668487bef4e952e694f3c515574c640884c43821dc740dc9be734896822c676ca5f3ed27d237c4e256a132367fc1182e21949c32d402d91706c842dae4deac9a8f806591e8ba651faed69b834a90dd058e31c6790755ffb4ad3ca659ce0d600fa3b4f735b595887f576e3acb5d616f047bd13c781b0e59d45fd3a3a01751cf64d3792abc4fef55e84dfe0f00d006f239e7b41ccbac23e950160255db6d4fc64e312ccd435512336f337fea897182351febd07425a536e6989b3235ab2c281cce33f5ff2750418482bd52c83e8d3680762c522d227a90e1bf0a08e08d23e4
def S63 : Nat := 0xa2a6aa5
def N63 : Nat := N64 * S63 + 0x135846bfbb41af17dac596ce15ecc19eb967581ceb2cac04e8aa76c621ffb23d23bb713d366320586c776c09b69d9ebcb0c08e8bab9a85cba45929adf2e617c6896adae032a749c37b5da284c0555aa5bcad53bc8b334d3011d641a45f30b5ce8207ca9e6385e5f369cd4d211818727dc4c59c1add29490eb37c2f95bfb54dca2c25794542d76e400bf4979a56387263a89087a2a0e936d343d7c4e044484adce699a4b5980aebfbb5b5eaf53772b96b352b312492213728a116aa1147018807c8a1857d27f377a5a88fb251cb7e29996f01704dc4f2ab3d25aa73d7440d74ee57465e376b33ef791859227326fdf7d1b6a199660881e45aa16c20ff1e53e3c41e5cbaadcf139e61eb14afb2d2844cde42b07e4a74eb37023e0ac40256221a2a46b60fe89ce4445a77430d60b24650bf84746768e892d2723905f46679c1697d4ecd0e89be75deef89ddf69f4320ee46f7cb5e47dc68889d86dc0c6
def B63 : Nat := 0x26f3f31653488641a29985352319bed668fc8351e10d7999ade67a360181cc2cf61ba2505459b4203f05ef4b70c84c1d427f7027487d45b534addf30dfd195ff5bf32cf133780b344b6ba0289146c3a6fe1be6b74bec26ee2880a9ca18254e804bd41a15de1d33ea4b0cc70a501eb067cbe13ec0f29fce49e3b1e0e9ab317e659efcc65a101c84bf1db22d610d18539223b3888a8303af7d14a830217699d7fe9fec40cdbea8a7c87ab73918f75cac0237b32e5e7f463f8e89f73f7dbec4f08c9a161a15a7df176c8758ff4eb52e4b336006cc9a944ccbe265c08e48ef5613c55aa5527cbcfdb245c665a7c596d24fc3ad722f242bd9f36e67eb0221e13ca278d15696c01f792dde5ccfbb5d90debe5f42916cdaaee27f239060f68b678b9cd35da27c4f1b417a389417333d4b38a774d3cd3d3118165c017e08a0a05f3e139d7c97ad7a60955c1e80cf15f31ebb853bf77797dc2346edf4502ca25dfa7fcc1d4989574f22c4c1d4480ee9e44bd8848d5216fe7a66c4fc0f5a029be7996dde4e02ee88b2ae548c9176915c727794ecd69cfe3586e13f3acd8f7bdb502266c4b4d0ef7b015891ae011a925766e9c63ccccd7dd1c82313b7e22416bfd6499fcfb9cd01d2bbb85b6f1c2dc0a30292673ce1dc232691c9242e576a96e33fb890ce705748cf059cbea711d6a0d562cf7d55dfea41213f2cdc6dc95a19ccec1d262e11d6e308cce7806e2f410300e86d9251bfb67ed6d188356c3440fede0e1b439fd159a813618f151b623e256bcefcc4f1c8dfaeba062cd0bc38674c415e9cc6f70f2f48cfd732cdf794853ac0269100073cd348cb243e49828ceb580f826be69fbb6ea1d16102353296bc1cf6196eef98533a6c6041e26b4cb091c045b6cf04728a1c3d049eec3b44ca63cd143e0bd5a96be47ae99e1b06923d6260ae371915283823136cfd954928be3a94489ab2ce8569b47816563963
def S62 : Nat := 0x18623ef2358ea6ad94
def N62 : Nat := N63 * S62 + 0x55b02a4528f503bbdd39c3dbff84af959598f3af96d48564ef29db3aa6d0e1b57eeddeb15246ff1b1c266d0bef39583b3075a1c2c181e6139a772d9a6e8faad82975b488aae47419e7557fa8ec5d6415a47d69d1438dee8f2df500449cfb92ea285ff8d26198ddab8e3124ed381738c8996ea061cfc13e92e85fb68666be773438c7f419e4c50954a9de1d23fe3746775d6fcc80fe94d68d7bf0e5bd2652bfb7e3b39868499a631bc18ec6e7da4f50923f73ed42fe0f324521438d51c58e5adc7243d6cd14125b03a61a4731273d9e89916ea7de6856b992210af45dd52083c31c875acfe3fc5d9440732ae8923f5d9dd194ec805e875395ea66708b7c0dd2b17530d90622c4814e670b67d56639f2822b726a40508e78d7d5e9a6e5acf0e7492c009307f077f1ea11874f4abf050af211cf2c836ad301ed2487d238e6aa6398f87e18e4b953b923bd30ff3108a28754298a26310c267f9ced7adf3ddc985a1
def B62 : Nat := 0x3c3aa9f03ed122128f2f84b655f23274b50a053c805acad0430dd1db3e56625eb4ea26462018fc26ddc28d73bab189dd0ed39b1795570e59e9c70c29352f59fefc363db897ea98e8c1daed8aa029382e3c7b0c7d110016ae8533a14bbfe4ac3f2d5ea10e099e1dbd3642b1109c359570862a648b86301fd4e3bf34df0fab37d653eac401c7ff56e77f355d556995910566f9e0cffb4b31bf6d85fc951c94f836e34d15a84356fadffd542b847001aa4a3a75d607b0f88716d929a9dd9d59750fadec6e53375ca1ff4f955c7935c939d5803d8528ca5fda3ba4710c5d23604ed832f9fab7679e66a88d652ba5e842f7e4de8549100d39b38b8295d6b605e9e325b99f50cee559474e43dc170c2bbc200cde7dea590ea58ee1b717ee5870ed7e8e97e1c66a2bda0875f177855c3251aa751eb2f9b29ef2588d6bce3452af89f0c867e4b883c70f52cadf3d8bc92286cf49bc3debc09aeeb397666e9584a54715b4eaba30e28aab1167a2ac381f771caff115ecabe92e37bd18d4e151d4619e18dada5f7298affeeb1193a598e331cae49fc46b5aa2bba42a689a56a65b5e0c3e435298a38e5a3a4d761bf293d46019288ed1e6e29519a5bc15611df219b3e3de0ce21974215b9d4a3a3b91864694440172586aa32f0580d5809a4c08c5eb936030dc2375fd84e3af2b725fb86bcdf7a9e1b17ef227653ff7c22c5690a2007e15cdfbb79ecc5839a8a44bc0e2b56347a505d6c16f6a2f3f6c763a13cda34c5f5f879a70a31456c14f85b7c1646aade6361d3451d71886e3fd63fff27680e72312b8bb1bfb7c58ecdddc63e9216c93079293f4296d4083842656d21e3b65c7bf722b625293163655f1ec4a6c51cb93e50dd0205add69878262c64f65b7794715b5573efbd0b3136f403800da1b825c7148907504ccdbd7294f0270984c4af1c8fdb48374b90ac25e5acfb5303644a6e97d14f9788e20ed8d64b893190dddfac8e
def S61 : Nat := 0x798c2520447
def N61 : Nat := N62 * S61 + 0x7d14865fd8d38418a8263e56e50912f46ad53e1ff6ef41269b35e010042cc98ab27a6f8564879bc0f318b1ae0296e076c241694c4577ba44b29b244356f380b5eba06589918bdece765585841941b34f5d80c465f3b3191e3d58ae03240270a3a9d23fcdf201a7c0735b38d001214b80b71f66065f05671b4a32647a5ed78c054c235b445c12bbc65984b1429c4f97355518af096a598cb45054f20fcb4124a4768b3e88adbc7aa137beacae6f1f0d5cbc9d485670595fe6c7e7b2e4e72b259db4d26e3042ecb242204e0ea59e169e4b19377a7eb6cfee432ffc57189542ba0fa168a537fa401027e845a62a29373e5ecf22460fbd028e89ece6accb2aabd3d9c2248c1906f0b354c0b6d45e2e91268c732a54c7dcda670b760c5a0be918684cdbc71bcfb527b9295c277a8cdddf1fa079036a24c27828249dff64a8cbe2340f9293cb67e53b8514fffbac53246723d92842cb38a3a9d8920d5c7d41160f742a7ad4
def B61 : Nat := 0xb55269540b3925850b8d6879446d936af3c2511a31a203ed3e19ae92dc4f82c54b1f454def0f40c47f7c50a0ee684407d84f8d7f2fc7fc3986c4162838963d502aecc619b4535424f96233a68980445449d50a9e7eeafa27edc60c59e24dcb5adae9790e381c297f0b39e8b3a9ed7175c17ab18099d7fa8929af188de33f47fde6a07aac2afdbd601031a861b405176dfc49d2704d677c74767f275e39cf16d517f562bef507af98dcebe3d72ae3fae81374f71723db0d6d0d38465a7e03c8b9afa377dbe666d6a0f6cf35ede84fc9d8ddc425b4e8b1ad74645227ec4ff296c8cac7faef2a4914074f55ea25fc8197865c1c014e4511822b4ca79644a49722218c1b056a8ed0d9e561e712eda96c315bc84a4c62ab018ed7c8bb77faa5c831dc0c7b90da07cdc48f4149044edf63b03dfda36d9009c62818855ef8e2287a1dc7c7a941c524f96af7f7014b2731d22ecc066d8921ed605dafec9b83d0c86bd4b246c45ea02921bfe4243e4fd9b5fb748292e352659a5ced4ea82232a7efea580026c7a17ade605b8a8769a8d19bd213794efd2a5683f868823e433242f039395873e8dfd33aa68f7d2e571df3225ffb9163ae8d484c7f49d53ebf13e61cd177d4c5b481cf505d71d28d20719533f63af84cd9018e1f21bf4290f7c49354a8777e0a626bdf9f397ed084228c18e08e70970b91f275e019c0b74aeb1dcf21ca2a2fd750e2faa60c61c58bb7b7ad867c40e96b51878eb7c7aad34dff6f3da501a541535d5e9ec96e5bb9c830eeb394239b56f98cb7f6ab57a0aa42ad8ebaac93fe4c185c91f7da4d44aed683b2c8f3b151b809bcb92e80599dea494aa53163751d0c1718f59da448e5cb54c869e39a473e678526f50a612a71c515a137f41f4fc7dcdf3beedbe8c6e345295dfbf72d92612f0307f30e5bc37ed0d0b6f263a17943ab6f6ba42eb84ff51962bd8c109087595fd1799196d8cf5b6b0fddf45c71962e4016cc077
def S60 : Nat := 0x7056d
def N60 : Nat := N61 * S60 + 0x29e8c08e8504a1826ef2b139e153d5424639e527a8dd8632316c6fc071127a2fdca9d7a1f41a238f4073d1da9782c90e8a7e37c60fd46a50442705b9b327d45d46a2a67873d2a8981c55883e81c1a664f342277aa9ad4f0c4d70f0785316ddcb2aafa4261412727dd6396e45e40f692c869d910c3a02418ba9da9937f901b8c9ee96676cdd64416aa351abc86721b4f06ab4de364d8feb3ca7f3359b60ea1a71e66677051e6c47639145e51916cace98e2105b0e2dbb7b86afcb5fd3e1123516f9b1f01ef2302cde605ca286cc0f06fac00dac7f26afaa4b82380a80f86b2d5c112e48eea6ebb8c66231be3fdebb0afeb9ffa167dd9e33e0659298799a6f1c6b8dc5ff148cca826c00362a9f34ad14784f0f0f80e8a0c7b0816c728243bd7a84dbc7d69c98220ba819f293ff2b0b6c794a6fecffa38946d24c371346a75b703a813bab030af801167d70fd34b41edea97a4927d44e0baa01fb37ae2d5f773297d4742d8
def B60 : Nat := 0x19196796ec8083fc9c9935ccdda0f53b643962ac4ddd65f6fcfa50ee5a00f002b8469c399d0084843aa36841e1cb39eeec633e12de056e8bae479e51cbe456da90c3197439e3b90ccbfa49cc16bb657279ba512ef9d80bef4571765209d97493fe53a5cffa392f3694d1fbd173e4dd948b1fb30af5c3b592f9d4c05c9f2fbb8fbf58e42a6af4b2e8856a0f011d0e14bae827f156d15b6923539a4bb90b1e0d58940f1aaec91c019287d1568fe2e3974fd13c6dfac4056ca85ed0c06d9302a0433bdd0b6133ff239c87b34a565c14a0ef3a30e728038a25682ba3ce7533544def372fc4b56179e8914abe901d3ccf8cf4c85e8f0eb43d830ccc59957db479e120f0fbc1fde61ec8b5de70724a2c54484f20f358e96a7ae125670bcf58dd2018bf91c387be22f280528c7e49716eb1bd306bdc152ae66c265972790785a57275db1529583d00c08acb41ec77e21d394efd00752e7d02067d29bfb59e8b9fa008fe457e4bf3e8a80777d330a0ce7acae9cd1276ec4808010af9b0176b2c812f0e375cdc3adcc8b5dfc4905aa0b0b662ee5b5c6d32922e229bad27f8aeb8b390952765a26230c0b140706beffc6704ebaa28aaa2e7f354082384e65b5405fe469358c45d2cd50cbe529753d5463d98ae2126db9fb16620696b9405ff1834d7b0f85ef5692012e6a43430e69e16d2b5dd51475be71ce76eb2bc7d65c7c1ff0b313ff71121b6f2f016ea6ef42bfbedefe4351249b69ccbfc71fa8190ba12152cadaae26ab429c21c32e5721238a508c84638d97051b099ab66e2df65c128c4b9d43186e376ba8e0e41de0e4f34a6cfdadbdd0afecda312abb41e60d4d1b797949c767da8127e355a89efab012053aeb17bf96660c16eda1248668f8f229f96a16c23f9e100590025d449ced949d473abfc20475b92b847603eadd2c339c83f65ffe8a6c94b148047e67f510a83ff42b10a971dbfc9ed40c798e2844e7286cf7bbd65c0e62a9abf143a4
def S59 : Nat := 0x1ad8
def N59 : Nat := N60 * S59 + 0x93b9e0067767142586963a5f95bd5dd215d4adb7adf9cc4e10ce8579208cd78ae9afbf440c6616980820a5cf3c9a5a505543d0c8955c889e6d195c91835108ecc430e6c418881efdc1c14330f8f7c0b07806a24c3a8fbb99d5381671c907237f982b5496a34b1df9cbe141ea5263acb162a56c777485a0275efa57a8b5a106aa2aacf02e566d1b1538033d09531372e51e6d73e249f24903380238b80deb6eb2bd5e7218d9ef2b674e589df40951032c0e84cbab4c1954cf31c403c730851a2dcb937d14a48c998e311e74276276dbb72000b2d3dab85c17d5c71a37101ebe563d120af552763e265aee128fc8d60334608e154dfa7d6ab1878d688f4f05a166ec06e49a5713d1f904a10f2a137c2656ac4e3a96987a616000a4d5fa082198e8e908bccfe86b8534be9619ea29eb7613206931925617d6fa0b94a23742f11d7f946984cde8b2e0e93d640f62066feb6be6d94cbae15a7ad8b3a3c2c42b30b514d248af6b
def B59 : Nat := 0x88daa18059c9188f3395d78363fe6510e29604c7b7d591d2f29b045cb20c036486e3f9e214de7bd15a599136071b046332dc2fd869aca32a34ee89ef54a50ad63f750423f859fbea92dcfabd3cb0fcc63695d8d0c82c56b37313851b4e7db2920aac975eaa9f872f858f7afaa5fea936880d758ecf7d03cbffe9f919d8c43ec27adca95b2509b19c31f0aabd29473bfaee0a21d82bcb34677882f0bcbaaa601cbf9e9eb9a3b5047d5b30dfc0bdf61b7aead123c6efa449c73f2594026deefcbd1a5038b229c5d6d63c9cc414ff2964bd9dad9cab0fdef33cc8bd2fd327cb1034846bb5f504c8e9c17f20ee26d8eb91e227edb8b7bce32d830071406575571c7f63f459d0449558040667586831afa89e36bd774e81c73d94b81f68dd5e32ec7c0a2d2a7658dd6da02bd1c2e5989685bc811fbca0126bd09a3d852f5f3913e6fc5a8637ae586108501bdc40d58d27d90162882e47c144b1729a22e69a41f3a3a22c8e95bdb08571b8f6a66350be838f07eebb0f2e8c603722158c7e91f5dae47ac368f6c4af01eb755f2f4dfc48427122d93a405c0e6bd27104e3838592737cc9749fd8aa2a42204073bed58f9b7eabf8252a115e61bf108dbc0281283e083b28b4079e8f0249419053dfa6f3f7ada39d12ff1fe0ee85c540728cff391193f880e98412cc2201743756fe33ee173ba5c1f4a41a5b8f0212a0774732134398d542b90d1878986e04a366dd2e0596197b79be4e2f78ef7a5260667a34fa31909d8d1edeade00a0634d8e1958ffae8c7eb29f162d4ef4080f5eaaa69245897db068374bb6daf7062e110c875eaaf11cff0177c079bf8925cd758f973e60e73023c1ee5aaf31f8a289ac05f85dc82a3229eba275b4c3a5e595bf43c9d83cc34f2554da5906a93fbd1fa791d76acb2f6dde6b106f7c37bcc501f131ab68dfac9b58975426912523313802ed6cd6fb07c099aeaec30fb55b6c7573b227c8eb62d6b97730806d4c2771d044
def S58 : Nat := 0x29518857
def N58 : Nat := N59 * S58 + 0x4f4520af6faea0494718715192886cfb73a5348aabf980e375d25ff3a883f7232e621387fac78bc94d6c6b5017035568bd23d30fe098976b98707bef5a99751f79501fbc3703ef1fd989b2155bacd1944f3523f315ef9ed9ba8963385748113512c36f21b719261ae1bcd51dab1dd8c78986ed5602047df2114163d742589b0c7dae05c9f40447532be722470517c08f57d183dd689e4e8c6de19e48195eb84fe03fa214e1bc93101743e29799f0828888e856f105bf779e2193a192680e5529e319d4908bebb3ebbdf501adade1f9d63d10974d39f6eb505b1c5d2e6cac9ab39847067c912adbbc3b1db20f1df3e6665b08289376c3bc312ded2ba74d9bf60845a1f4afe27dda05307a034af0e6bcd18dbb367db8a702409f2fbb16d4279e2c8f412f84aac74c03450dcb2b02a67f43e58c3da9fffb077f24ff6b1f68da2cc2949e03ba2cd22792c81cc6500549dc0cdda81f536ad69cf6bcbb122aa44141540ee345352f08
def B58 : Nat := 0x727eb088c4141caf4cd371efb4695098637df48fd360f1b3d99cd33292a8895b5a844f7c570ac159196533e50a893bfdf69efb8153c12fbec120f34b42a067706f85ad17a593020d158f586179ead077060fb72eeb3bd7a1035153d04515f496aa30d9f998a9303d185bba95db3b544bdf662d746b7edfe1b18936dd862f727658052a43f6c6cdef2078bde54f830313b2da6002b6dc556abe636e9ce58a46d43c81732e60a3a010040df9e75aa228e69677615cdf986ae2079e0ab8227ba040435e5ec87efb9267ba8ef6f4ea78fba459ac2bddccad335ae483122b03d6cd1860bdb86592f2fb68e30014bab281300b4fa453431c87fc5b2d6dae1f49bc26b96ee63b879ad63b3a9a91e0e90ec4c10c0396ea3a2a3bb3732e2fd4900816bf940386a2dadf5794010883413cf3bbc51f3416e42caced2f4ccfc78fc70fbc058500bda81ba0c6c218974031f183e7e9be30799c8079c09b4713fc1648f01a8e1c65c1b69213bad7102933183ef9c30a6acd65d31e353aa72c163f9de6ffea1a2aa97c0e848cd09b419e2e5b2d93579b5a48d2c835c68f0174bdd3ca3aed73e46c5294abff2619f8eec264dcab0a0a3165eff88a066fbc28b1d012b24f16b305583cc6a9025232bd835a0283e463c418afb8777270249ae5af8f545e77f25304eee763ea99852b959bd9430e062b39963b066203482f4388bd2231c9293ac46c3fa5f599c856572d7513f35776712ee51de2f67b38f0a772bb8825094bf08716c0d614b765e8d30d15f3d9ce8bd86fd1d2443b9dff10de44b87b052f155959514b08cfbe6cf32cc3086855d0359155187e7ffa037092b5970e5fd35f3b1e846fd37c5888c9efefe70bb386f61548c80c68447c01d1d0cc4c493ff9b2e9a0972bfa2014c4a3f327cec3b0f87cb37c6a11e87476c53fe3d3c3ca517727d63baf9c4030029fbd068ab53caecaba94ee3215047393b067348dbd0e5b5c9e7e6ef46335f3af0ca6371713d1e402806
def S57 : Nat := 0x330f36b5794
def N57 : Nat := N58 * S57 - 0x4e11acaa86dc08a8ee98337fdad24db9d76dd6e9f4ef9dbab6672a78a61f71a7cfbab77bae5d4df4178a4d264ae1ad7037aede3405623d3977feaf517ef0a63a56860cb487daf2e3f8b1651a8c29810aadd65b69045c6878ee7284544d997c23200dc4ee5b4ee7c6e0e45dedd073b0eef5f05aa0551c8409ad86e106cf3ba0a6ca6668e13f82171ba0444de7728a16eccc94c65c9a772a23013e89b5ceb1383444f314f0964ac1c38009ae2b0d51e3f043c97dc20b9ff7661de0c7be57efe373b21fcfd653897ae4be30ba6152efd842d8a7ba0aeed531ee1208e38fcf62adfd64dec4847da5ef8e4ec8b5a479d0ac29ac1eaaab2636ef0d0d8dea55c2a1bbd1a471f5ed94e34d22ba3fbaff6ab37ce7bd5f1eb9691a3c77bb6d7900e16459a84efa0b1dbd3e0b1e1c3252d4129536104cadd20d30c1c9c4b0bf543cf151df436ade43abcf69efa4e1018910ba6752b2eacccf47a4a793b25571c42241930699f98c6eed734529be7
def B57 : Nat := 0x11a71c1f12c1a708e20bca76b4edd57be8404f5187be48a18baed3254657a078d4f9f312ac39a7161bb6dddfb6b48cdff485dc4067b32b9d1c260f6fb997e7004acf6e81937cab89513d69ed5f4e61520b8a3962e67f148c42749fe4c1bf6e0b6c532f19b7eb51278d18195950badfab8224ab4454fd29897092e7722f73ce89a0b61880909b978f04b7f274980c3b42c26dffe77aac3fc63b0176cafa33e16fea2ee4371fdc2e6092f920bd31285441dd77d53fe4da74ee7440924d26228ef484043f40d62ed1312f5a923a1baa9963cab4f02b89840f47b4fa1a8b101f9ea154129e768e37b3ed457af5a5ccd937335f4b1e49f1ae1d2215705046d2275f515d4618dd1ba5a56b3515196640956b5b0c9845b5d3ec221ebc06e6fe93580dfad01a49982c8cc3eb300bb3622bb014667f18f9ab65605f524080d0aa146cac7697ec9c04edcb181e67f123f480f136b36c96620aefb34c114013d22e92798dd8a1e9976042b2cc6b1d1b0c6ec71d9ed6bcea838103159fd4b42ebbfe4c40c7856deba509547cf5421562aac623cc4286bd258adbfca12a8b871ce44fe21c6188c2ba0de26805cd40e076b93e1d717d5752f7a2ec4fa1b9cd0580a6136454660a8f631b08db27708a8c58bf55dd687de2459e1732c0be276a0004a7969c89cd73bc6fb640ffbc4bfc68f9acd0fe2ba41257df873a3e7203ff195fbccb98ae197a831bf1ebcd2cfe0d965bc497b8706e7d5a48549a046908a6045e77493d6b11d66c15580c5b073f6a5eeb88866c52565569ad61c17b9e3d060703f95e35cf8003b170ca2c70107f802a5bf9f698b1913dc959a178b7474202abc28f965e00583e59425a5f2056d48b755eed65e7e39966f796b3e71afd32bcd647003d1dbb9767e8f19d36c88941b795137ce62693dcb22b5a89622b2d81b4c45d2a3363865b492b1c0e66100dd65093f71170c6cfc3c6d9222d9b1c443e760ef9b6028fe6b2cbae0a1a855edffb04c7c4c0bced55639b36
def S56 : Nat := 0x331b0106350
def N56 : Nat := N57 * S56 - 0x61ac286287af76baeca339ebd8747f326f1d455b7ca93188ca981f910f1df9aaedcefa71d06808fcfe21354ee2d62d5d6bbdc556d491b2965535cc4645c48bd136efb8d7615e56c0a65a337a57924eb429138d1ce17dc262e97b67ee0670bbaf48372406a826177e261b6e0a8e7353c74d6e78d070310c84e224bd3f0a77624e7e746c035a9de43b6544abaae306b019216bfb3061d755a134ac2af1c222003ac1d02ea32956e27b68635b0654b8abdd6fd6f78a5b6bffaaa3de05f9ecf553550c6f345c5442336716a45a9450332d6593fd92a7effc75cc945cfe8745a731cb1bcca0e016605666c74ec7db23f0fa3d5998cd9cdb0dd7980fd5f3fd1b8d8fa60ac9b02b3af822c4e042eceb57e5d376dcabd90c9583d6be91e39495e6429fd41b043396319a38c2e83372a598d1c4f6847bed6f70f85005a15f1aad3488b7bec99b1751a51772f53f929458a2107bd5f4a9784e9b8a7d65e3efecf1031e2c3cb4936a5cdda058ab0b568b
def B56 : Nat := 0x48325b548bb08b574775ee42165351ea04cf2d32a90d2bfd1ee86aad98418a98d900233cbd97eae85863f477c8ed88cab64a83e1af8970030c2b8064fe7a45a6404fe1facfe66824fa39d320ac71e21824af4e17070d7b7bb4facafe3aca94bb81815edb7a6ca192d269805ba60c3ed6b3816f01fbf0bf3a0de25d9426b94d485a4fe3aaa0d942667fcb927e7f33e363193a482bf8bb63a5c5f450c935e4ca4eaac3abf6e30d1a4a7eebe77b958b9ade3b8086cc18309dc5d093d54cf1cb2ae41ae450f937c9232d96407d0fd658a7b512fa8b23f68f7d324739fb4fee8819a41cafa709b5210c699a558405f7b76feb8e596740a2e559d94b3d076b2cc604ce864522e9f57a890b0c7622fe682af3c52e62d9c002fbdb28f27fd376ab5085847af8ae74bfff4c0af807403351865b46dd22a4a9413640f021fff41c1c752ec4db7b53a390684aa4c003f380eae2c6de46f09e2f1ff82e089ed2b0f2f6def438806491a4278771ed886addeee24070765d1310b7e0c41105b1f5e539b8a91a4a8872be139e0be4b01140dcef409cb45c2f646335a3a679300d17781b11970615b676b8b66dddc7e319c90055ac66f7ae38b9c0cbd9a4b724b6a361a04f8c00cbb490548a66feac2c675dcbd372bebfd4a1ae5d092fc9aefb6c1ba429c7f155389d704cd2a331b968c4dd1190d1b9bd378bf3018116f2d101c66dedb8d95418dbe754255f6f223828d3df6f88fb3d40ee5e8dd31575c1ac01c3932b6c8a4f3b257f88af79caf9b18227556be0abaccd33fb0254c31272fbcd13d5c831007aa56859742d00590ebe1ca9f024b837907661945fa122cba4026ecf57f7d3ca4f446668654b8e27921ee40b1976b695274a54695c083bc3a0bbdb0c67a0b51d22d2b4a944fa043e65ed1712513698e66c485cb363df0c0e3459a2ecb928e84a9f874f9ef89fc35027ab5e43849a7c164044cbcb24e82d637a39f4e133651bba2f2a0561e3c07bb0145a971431d5856497d3be9946a33a1375
def S55 : Nat := 0xe0a940bcc1
def N55 : Nat := N56 * S55 + 0xfc19eda03220854118af98fd3657d8775b8061d70f5b35746d95a644ada073868403f5239cc2ea75e7121a731f76a84264ab1da3c0352dda3fb0ca05245ea40a2895e3a923985323f2b83769159ede11e07ee540f097a010ec3208c50afb142049a693f8384e57f974228e034d3b792fc7133dd996738b12180ba5cbf65c68476984b2511acd4325715fe9c7e60b96a4d96b06271fa4d230ae8a922cd8ebcb7ea8d5dbf585fc6b73f0638181e32cbaf5ad66f79fe96dfec0ccaa67786d8e45815ea9fb647ce97789552cfb425609581717c06beec4edf2655e6d30f64a6cebf1330818fdb46dd3df66963a06c60d9df50a94048d91b23afd29ddc002019cc0860a2300a4389461221ff6bdcb69f5cbcef3b6803f156e9cbfeed999689b7a15869d9bbf757876719d6b7fb3d11667bd2b92c3526b1578795b858d0c88232d5949a2d5f0c3fdc14a1514190499816d494df67982aa673f9cf825734f4b1fd06ade2b3c6bc255f11fbdc13624e0f1a
def B55 : Nat := 0x37bc909db9f3f05de76fc781c1921e853b8bafd44bc7c495124c8567ba89dec14b268d46a4e8ae0bc53165a8ddafef21c44a818d6e694c61f4228cd2859e25b40b62eec8968587a36fc73958e85477141b2bd0112b0d3dc4b65133c8c4e4b1535099a1757a726ab8f7dd079d357cf444cbdb172deaf5ab1422edfbd7023c95c989e97435eadeb5fe8e562f02d93f8fc60b3dfecbfbd76562b2408b3f5604029d779580bef52d4a8116dd6b3104d6b4c0bf4e056c3b4a7a3c2a39a19f77fa3a757d83d00f2070d7bc706549fd86d209cb301a8d06079a37f88d6aab1042633968f78fe15c7f042971133f4660c13499524f10712ed4074ab7c4ec2af61b133daac9d0e582d07bc4a9d8ca4542639eef820337b8a5e75ca4341274c155c8724fddca96e15a9d297c17d9ee319cd91222863607534fd900f6bae3f2cda79cfacb2a79f25407e4b0826893c430b42b2add2b3ac38fcd5e110768921a87b744e411641dc648e056eef4cad95f083b3007c7531736498c96ec42ba44eb94fe188bc3a34a2404dea7fc3fd33dc4c8cc21b0fe7eb2f556fef646c6fedeca623f6b524cf06b2168e869cbeb8eb87b4e7302cb975ea3e794a9d580134faf6c6f4ccd13e601fc42849e1306bfbb6f03f2e79a2a81ee219464c61aa2bd75c088af69773c41431e48c2b54cdb3d3d4e15b0dc9649b4d04d7cdfed06d4e27cba5361632094b79ad818c9f5c726b5e216a20c90f992c259e0f58b82c6c9d6862ceccbf47433de4e548077311f9fbf53d7dde8532b276a88952805eaba707a15760975c4dc9b15e4cc7dce8a1a792ed67da8c850d4356eb12ed58b73cc0a709f488d9b88820dfe43423801676fb536c1c51ee971ad8f42b6770bf0188feb63a02eab2ddd5a53ec86d03a063d97ebf4ac8ae88090b6dde624848893901d89962eb3568dce95d1c932a8ec9feff3eaa7a3624b09390a5ae99b0c03e76c22fb875324251083c2614e744e40d07b81144303010ffbfa012824803019e979dcce0b37aa266e
def S54 : Nat := 0x2952131f7a9efbf83
def N54 : Nat := N55 * S54 + 0x1b4ecb8e048c6ba4824904c9182c045153225e8de60bc17e7c66645dce3aa4575ec28b9be8e2285783759a59e18eea53d6dbc72e56565fe197c971a29cd9555ce371225eb66a99ad1db6f1ca3bd34ad155189003b037219375f2678d7232241d7c141e2f6baac153a4d18b574cb35a9b8d4de2d27426b578174ef960a98fc7b34866a2caa68fa6db7d7192193b30f356d208cbcf9d0934f434bb9a00b079c906725cbb5fa4373feb642abfb0386cb68546dda228e4028566ee5ab1fd74f2cd6ed1dbdf727170691234468b1e9d113652be6bd45d0bd7d6deb9e3b8e4b7c6027a1247b1b59b630d858faa05b417934a9dcd63facbd7b0057908740ea0d88ea23a55178be18f14388a163af035e56edda3378bb44f8717e6e5ed205ba0cedd0cffb0aab31a8dfc9ed42d602c723f568887460954d494c83b6c08037c254d9b26791754d46f5a813440376c342d955f4d24f2b5cf356679833551e94c17be9bf519b50809b7ecf573da8c00bdd57b388a40b518
def B54 : Nat := 0x99ed6019e75915b22a78ff043c37066f299fd1b81ec6a60daf511391185076746c4db8402505efe5e2488c5e949b90f11788e3609cb024c71188e0e45fd7c3eaa434763036c2dbd07ac96667309448f9de7e6a8bc503e1dfca41dc7356a63022cb459bd4345cb1abdcfe378bb2d176feeaad61c55a2dee185edb8e5293ceba21f14e786e2de284e3234759c71e6fb7ee95be6fbe2a97d389f8329d4e599b1698959605f91232da76e6bb1f88f421a425762a60b308c5e07c667e2cc8a9d5964e13ee37d431b73c2d23f8d95648ac5ba34495e5f457807f072b0a37a4b2db39300e3fc3ae382f092a04020294c398f68c9a40bb16a00649e32fbc80c4c10aaa5f28179cf83bdb85a48566726feb55482aed2443d84d72fcbad71b73c50e39c7e286a07e401e6978b2962c5b37f5cce35f7337bf7f4535b4e2a5c5675ff9da3d5497dd31b50dd2f75e6e5c89280dc8dc7324afb41aa5248411810bf887b58d0da6de2b451dbe4827493eb535c1286a0cde8bd3d88b10cc603e205a1fb69ac863a01de6a990d005ad7c0d37294f4538dd4a0f0e80b64b82bce17e2539a12f4c4d030fa4b38acb64c69a7e90ff2d412fcf2ee4fe3f795ff79c1da8bd0348c4365fb5abd46b0f89c1710554476272da2738aaa45de6ce1d81a414ff9e52ec722d40a70afaeaf70a13166dca49c618568634da59dbead203a8fc7c8c6ac28aad7160e191a1dbc7cccc4ab04866541eeba57d944c545904ff68cfc1861afd9b24d195f3628fceeeb0a43c54538aa41d398aec7365eb56e4ebfcbe2a7c3323433c0daaf14c7ed057e47123da68f23779c6367c04e1d43914f69758d243115c17d068bfe67b37b199319d4dea4e7df37d4ef9f7d5518c1456440365ea0788fc7e08af5ba272a29d5c7e0e4e33e6a72c885f07c5dfe258787070ee3e095f63acea33f9a840fe02f69bab7273460704a659a8c9d9c0100af90f46ba070adc48a77a561b68f8968714de1a5a8371049fa80bed6a4a72a92161f1d6b9a9cb1d7830656e762b09144388
def S53 : Nat := 0xcd3a086
def N53 : Nat := N54 * S53 + 0x25d774b7a9c308637e4cfe4788f5b3cb3dd4e1e13e96ecb3259e47cdd628a33d3e66367846bf7e3ef406dc59689843d730cc98660cc857a1c3ca14c9f79efafa13bd32a0df2aa7a810626bb2b3c6d096087afd823cc5e01e9d3c151bbfa0900c4253a859d6e8f83ab23b061495466745d0dd7121848cdcca8b82aef85ee6a80450609a42e58d70e84092555debb94430d9f932862d333dc51cdb2e8cdc151e1210b7e862343276a774ae565a710b077ce4dcf1313dbcefc57eb75168e82ee5d32bda5db043b73e08378cabdfd6e5daf219ffd50ce80414086a546390cafef67f17d07638db29396a883930dfa247791bfed38c01bc8eee1d8e2ffdecbdc15c3d0860340267a47708027aa850bfd2ba503ea2a0d3f9976ebab7dd49491cc3b5706a76311146eaaaa8af4f4609f1fccd8f01429414513b5ce5ae309293dd4b1963eb864305bcd76446d3400be3c9ad0ebcd4fe18194529d4a2b8df14a4efc5254982ed93409b5929cd8e7f9626d4d5e17812dfba5
def B53 : Nat := 0x2db346a6616dbda4db9837cf7b95d49094191a5a200eb3bb80b3747adf27b4f12a95fc15361d166223d0e8f8f5ec361bbfa067334fcf399dccfcbabda2934e6638aa7afbf31b9831b82aa614dd03d4e9686fe17a30a4a5f821a08d4d225bb482d9e45bdf21227c6743eb73a0f67cfa1b0ec7b2efe9199a18546f1ef921712a056d4c5afad88e468473ecbbc34ee0f86118a5ccb17ff018ff857242eb90fa35cdc2b70aa2307fe84dad3280bdab229558220b149a2acbd068cd5515168936bf19268ffb41877fcb5eca382bbd7baaad7308a90fa3b1fe01e51215d43e75b50229ab8a211ad6c08b29adf76d6125f15279729889f17ce2ad7ee7440413684e1462bcac389472c1d2d3884fb8462e9584393eb7bf80d4f12621cbc681d9c6ad0f334d97662e46c9c25c5ae37dc691e7da416054734a143fdeacc2115e52aeeefaef4e4b0d7d653f083bbe348f80e6238949702919773c3cc3869adc895b1972479b2a576ef6b7ad8b6823d80d2b5d7b71d271a19b21dd6824ffd10b89e9471aa04cad560772f6bab36f999ee759463b901e211c1dc831b171ffb0aada0db3ce89a8122804b61971b316275f93336175d5493f5be7be5af7d24554b880129d95b971ee02332a2f358d0f04746a7245ff592f1ecfcb44220bf29d7ce32ecb74a7ca5e019eb71aa23fd25b1cd1fdc679925dcfc877630d2c040c41bc9f479d4d617e7eb3b1ab3ccd85de3207170bfb4d458141cd79d264eb53ceda30b72b71e428c20d2ad85ca091579a985e97f4b1d82357b26a689fb84919e59ce9924534879f7075d70a140e40efa302b5f099930f026ec81c01e5ecc96d10c74a68c37df895ac7cdd92e59ca817f4f4066b2e1325d235e8aa04f81a9979c34a3ef6ff967bd722b0f21f74bf0af6fc5550d70416a76ab94d7e8645165d6633a4fd76745851564b02481af42a708e881beaaceceac1210400ab63790e362b30b3baf72fcdb4834bb6b336fc612c0bb4457ac85b339094273b838419b3a5874fb09fc5d7f5afaf95bfd5aaa1c20a979
def S52 : Nat := 0x306bd6
def N52 : Nat := N53 * S52 - 0x1b0cfc73c0935f058acf3f08506d4039ef55f07d728bd68a437c5cfb1b596b4f67758aa2b12e32c52055c9e157e4abe97f23f033662bd3973a606070ff79f799cf8af8c6d9cafb4a9db62c5f0cefae510b0c37dff663e3b8fcfffaf27c4c7a8050e964d2b78b5ca7cc5e35fc9c11e96b87334f4d5f3b7bf65e9ec26e7b3259b18305e276ed9152c7603e6ec6cc80437e98096fe1c7b9fa87c7f101be2664c7dcd15c5d5f8a75a0fb7f3be0cdc76b999c0a9759b5997b56f7f6bf42208f527758b5adca8ab692cbcea64debb634d6d69831db0ca762787f079cff692c67c2e1b258564501770029c9b596961407a9dcc5ed4fb7ce43d53e2e7e32da9c120201c89bce93eb89efebd5bdfd59ab41e7c8ad29f4fe92fd609f32654198b98ea684208dd457f50cd6d441bc8387a7555835199211122584ee626f9c30fc70068ed315badac74c8e9835fa691ca488b80c741867a5c85e03ce74dc204b5a791f215eb19631a08472f3336fc5765f475743e1779ec34a80b7
def B52 : Nat := 0x15f4ebe39fc9acdb6052b891dc96146f7ba088106e07c848a66e14c53a153868b1c37888b2cee15bd15a082f0c0f905a0fc5cad305766d8a2c6939accfe028a3750610d2f2a64c6e89ad4dbfc155fcf484d2007846e626a8f7fe1161ded3a42c2017ed071be6fca3c0ee9f1fb38c45577ec2cb057832f62bd2c69ddeb7f3163279318104aa359bf6eb92b55f32e42ebe9aa5186e46c3aade1e1948ab4eed940b375324809bd31f245136eedfd3ff77ca82e6f2d0b20e3d31c95d1666aee0fed6fd106431b9c0cf3fab5272dc89e50b86274ac645a1598e61c3518afa25a35fb771ebf1b9be57921c58c111f4149e98a865eeee2c28fd20b13594564edf0482bc15e05f9feff25f46144714ef7422019fbc1f05cf5dd3aaffe3deea387f7d681c11a8633cc0f24f676c0a405631251020b133105c0870ab71f0a8736fc113b9beeb1facab11e1a2fc86a76398910cd56d0b42ad8d3f8750eca4235d5b60a5efd67c3c0fed9f3c336f804d3e7fe397308852a73dd233174a87309368820394fa4bd97b59a9d98f2805b839051eb70c88b8268930696f8c72595d055ba20a49563c62929113b4e7cdb929c90604a92d6e26ef11c73a1c1ea0dc50d41f8a1a5e2534f7b196bc86f76dda92ce90e5e75e57dda6918b72e7439d3c0afde3c4d19a984f1ba5ba978b0d4658d753342c2465464732bfefeb44c4cd0e11bee24ae4858234c9bc55bd08ba3be3a66e60cc20042bafb4f2baf1705e77eed316d931d8e6e0dc2f2ef907a8ecbb20e1463b66b8d8a6c22cf73b612fada12d4238639047bd72d4994a2a1e8e13dbf538410961a70ecfe53bf411a0db865d4ee82feb29ee4ceaf8cf9380ba015171327037f590dc228acd35031a087f8d215a1187193f0efc9b276648389b4636873f0045a3d42a86428850b12b9a3a86e345c37ab8cf6df212017e7896de5737e329c22247fef9e2f9fa9a8f1de7329755f7fefa5ba5dc845d41ebf5b82aec2bee6c3029f88f553595eadb50cb4ae0dc2a46aed841673dad2633f93e79d414b4dad0cca
def N51 : Nat := N52 * 0x22a4440 - 0xda7d9d1751f94d1dc908f8a0ae5632bc151eb99da74c1035919a1fe661211a02aae9403b0fb7cc8891ca92f91fceb43d7df16a0fc85502d22fae751682c9697596414ee877cf2b3eb7484e4e29776e34eddc72338686f66fd5c4febcf097567c7e6072dd2b4a7579c56e87c9292cb60e1e8c279d1742b31fd796fa5dc8412d6ff3c0b9e42b78dd863fa576073f63c048ea8e1042a3ec45611bbc722f3be6be67f37959d7eded8081d2e70cbebde57028bc191b5da5fdb7c78be9fbaa9cdc4f52306e2ec48b486dffbef1d3c8a36d2913bf289a51b4cc2cb86f22a733de375197a2dc199d8d464b7c7c7a43252f5d21910bd6548d348c2ed3acd04811864fe7f5a6f1c22955228654e4bfe7459b9e6e95b890d09f2a07ea6349379e73cd7f1cdbaa688a33dec788b40aab7a5bcfc525511c68db96e499f415a4458df676ae2e13e82d8dd39bd344c4ee9d375592e6992f4e22e983a8c990c8859745bf6fd2f2da0a41fa1dd0f42e6345cee561c5615167f3bcf29a1007
def A51 : Nat := 0x80834c770c5c07bf8dc6c76300ea9c61ff00cb07c0a3e2b293c7b108104e3d61175f774039cde8273ac7dae7b21f04736c437710e50403681143e72eca324794884efc932f05221cd75aceb096fb64ad8cadd39be5e53ba831e982e8044c11b65690f3c94a2d2f24a28dab587ee860e12bfaf458cb8a6ecdc4d16e76207e735a3d3a76cdbf129fe9addad118698ea884f99fe3f9d991f4c7d5fda9ae4c1cff5a70150827719f175340621ac9d886602c52c1838b785eb000e825bf16b0e24f8c59c62be4a4a102bcc26e33b91d8daa49e0845a9bb9283dafcd4560931e14f37c51ecf5bc8eadb07211d167a33760c1edd81d38bf74e3ce2b8d3dc79eaff08bc9a69b365d65b6b33601df862f290fd4890fc1063d949100754c19bde89d79927301eb515f1ee19736cb35703f441c5f184c6229957f479b9bfc0e6de50da3545b1e1025484cb403e461599f576f359e6768b1fc10d6238b672133fddb4b5e0d760a445585d5716718257c1740607bf24c5f9b1e6c8dd08756a4df210561bf76c7bc37c22cd37f2e00b8346ac46177ab273e80f92727f85b7e55ab349837c9cf6d9d3fc67468d0ef177d1fbb1540549e156c781cb17a1f534ac130a51bffa09813e44b9d9df2778135d148c5c36f7425ca48888e2a9ed8ef6205f2eac01f150787e67f0ff0d32edfedc210e7f9dc5fc9fea647030df6d106170b814166a59ef094cdfa5539c81d40aba42bb4afda4427e7a9e8d72636522a54b2979afadb14bab3f4431d03c69455f28fef5cdd828320ad6a4128d66547b5c2083d0b628a3e3615f21d66f8c9efef0827d88f3e1b4b0401bd3f8273efac8f4bc8b8e35654925fc4a6cc8449bc14e7b7f9b7ebf8e18138e800196cd0c8a5722d9c62fd198b0d22f2d86ae08eb57d6aba40313ce9d0f7b87bdb1c7342c2c83c8364b5816af91987862dd45da2f935e1a067caf1d63239312f24ddd5a139558c201474319a1542fef069b8b0e146843ad0e4dc5bf29517903865522ddd2bdd8debffdf042c8494b81aebe04923a2ffa3a4c8bac353
def Y51 : Nat := 0x2a78396d64f13ce23ea3e0dba9b04df97c43ea7003d21e7938068bfc67deb2db1935d0006ba94fa1ea40509bf7a17a9366349dc3b518652e9098225b0af4d633da2a049a940e928ee6c3c0173d41313e647184a2f9e1a767bde6cf828482e91a8142a6bd91c3281180f6c616e6838357901c9eabb03d9d6659f6ce023b20f21a0d547bd8331399f4027907303479d51a21a1f09a23866ff78f1c99d7419a07b1afa58f3dd3bf211136f025149d725505b83628ec3e1dfa8f4b51532c249de8a79f137f564c203a79fceede01042f75cad87aaac221a1f727e9662086b88dc05edbdd7e71fddf8428ccb03ac5e35d72fd14f24d5fe368cbab7d65d53c9c890e8ba0a87b0178eafae938bcd75654e4172b49df57122d1c1442e08161710cc5d701feaf27a4f0a370304bd56a5936e7849464cbe79dfdd709542bc3255d6af95d9d076bda63e6de3e336a7605130cdaae961f1fd6867ca1436bbcee39f48509a6a798c58ed379beac143c50d41fbf173dcd2e5fb45ce7588539038fa569892956564ba69997641c9cdf7ebc6aa61ce3fdf02e4ce8f07f6cf635482f8cfd0d4761a8283cc96fe030c3e74f50b937608436df9d96b10cb4161dcd3bef4ef1746cdf37de46cb3fe252a9c4a4c2c5791e90e57689aa767a14a25b9eee6533e2465d1ffd3ab0774ff353e59c74233a26eb76c9af87a877b6cf3da43aa2c14586707ff92b3ce48a95e8b4d990b93bdfcd5a2e37fda9af7efc93d5d6b9c3e495789cc22ef73e2c3369947bfb1f64303e14497a5c45b310d772d4a891e64e326fe13c0b04062ae506e4808a5788704ab5b95f18923a5a8a9622cff0a6c0d99e26e94eaca784b1c71eb3e746ef592de7d8d37cd133351f14eb687076557a05e4409e3c350bc1091b7f00d5edfaea18f1a9c6c7d3b64adf1ac001c87e6e2dcf8f12e3c021a99d620f2a760c4341c5f48fd15b1b2e4e4051a0fc01ccf2cc96bb6f5c6df85e463e085058f84656fe57bdac70c5f7041591f2dd9a785ee0f0e2c91724c9038f69f277cf8d8eef8c5ddfcb97d271f
def N50 : Nat := N51 * 0x1034e114f666ce - 0xf82f3e9e48e7c749d84b7a7fbd6411d2621914437984b04a41ad8eb675b187cd7cd8d986860c8949be4ce9b5422cee1628c6829ed27cb4275a16a17e6f5a93e4087d5aa0a1a6c1e4b738877c31936b046961734be1768536bac5f5a8a7de7e3a296e276c5e81cc9018aa2659cfc122ece3a2935e8ca240eb00bbecfc78a127d1f2e233473af066b0255c12a39b9cc3319a94101b8f47f8a32a89f983ab8901b76b5918ce8a33197119477ead3e659073f144bbb333ac469b3c2e0ba01bd385f76c7665a4983707743b5b5122b4f9d251779d833af80797d0adab17bda3692104328bb5354113396cb4a4fbabe4239b9f4398e653daf93553d8d9f1262a7f94da04c04432c122fdae1b85ea648d9e73eafe26ef8b386dae08ef6328e0080293017dfaa9b4de77756f8be6885f74a3020e64f31eae5c33a8923ab2092c112686142982e4472f895760b0d8bb4687c6ce8d31b2d11a48c31bd9d0c9bb27ed4910ef465369deb28f4178fadf8f3801122184e30f34423c4738e0035
def A50 : Nat := 0xb033088cbadbdc4b3f150c5126e232183ce7d59ad22c2234fced3bff68e0c51d962b8941de177c29ceddfa9d4d617b001ab0fbbcb29217f95c389b584c89c73c3f8ac78d32c5fc92bedcdb7c34bc221bfad9723dabd3acc41a6717ab721c18e656d403eee1d65c0f69b7288d002e40088ef14113caaddb6442aa8a16d3cf84cacc5ed13187010ec0f9eff0ce42ca371e76a5a4c9bd45af1822d5109c363929d1246bc0da1c02f11fc81cbd92b282f7c06c9c8c59315aa5cffc5ff2b484ec9c03b2b8cb98a993eeb54dd05b3096ac4015f002ad93875b561cee8d59f5b6482d501b0d30c9edf1298f075938e1cef9d77a2c551e953efd3d0c387b6da26e6502accae874f9fbc91df7d808a2b19b119b5f62b609027c93388f8b7dd8f4c093d3d3a780b2c83b12fa943c1c1ceba861d8a68615e35caa2a957a1443c9cf3121213eb9c7d62b3e6505d33b57c9fdf92d28715b4cff1a86cbdcfc16d89207725505a6d9d5ddd0b533ec261e07327932b4b1363b7772e1257ea5c8be85ae1f891ef0bab1d71b1be95e794f55097cedb47dac50c7f9a24cbd96cf7ed7c3194d6f5acb14597937cf457411b36ae2335b934009e9741ae8dafdaedd00887b2f38714c0894ad1be63c995c62a12d8f6696e842c201210d8f8c660d6158d2ef4df7b33a7ff831be0f1a2e828513961f7e7efb81b2ef234229ca50d51c672a62db164c3128657fc73603c8b0e6395aa0f6b623cd7dc79a96da6441d11bd6094b06e6004a0631eb3653fd5e3a6575764e59c01ee9c193035e900f174ac420f8cc2f104744f184697af320a05a34d03f666acd263dbc769dda6443a7fc86cd58025011bd393a3a3554fa27307e2fdfd89509e789eb38e19f76224283eece9a3f574b5b3690e468bfb26bf8251916bfc81476182a6e5a3305f5ad56ba07c78ee9b5f15bb541d832e53a940a1b853cf4ea0212d92de56189011999f8d55b5cbcbe646f292e2b04c9651258caeaeb4eb4bdb11015cbb0dec67021779efeea8679e2e7e42ad8b355cad302774b794319b150733ccb0969096cc7e04
def Y50 : Nat := 0x61ad8891cb1321436271f12f4f9aa80a9725137887897fcd4daf81956cd9059afdc9ffbf8fc15a494f6ef7b9ba32a77c10289fa048d46398f636b0371b640ad83c7e95c8b9849b1dac149fd285b1cf88e50836e4e61bd356ea6147907f9c083823586be755390f6dcbaac33c43ac5af08cbb40c57ef08ed5e51c6cade4d1ff9b13f1a32046ec5d62d0191a05f8c2b0f7937af5630d14d945c2d8d97157e93534e9c03b57d606a1a76a2ed29ac48b6f03b44ee7f06d01f5b4de9bfbadf7a4d6ea0d265f133dda28a423a7028dc198b83b5688a5bc84110ccff1acf9f973c29b8f0dc64937febc27d10d3ef55ff6514a14c626abf594e2deab2428270bc3e4d336fd7076b87149434ff50cab214a6a11bf110639ed08a9aba5da81784582ea1d67692327a98d1ba5caf8fe8c9ffb4a7fa9104be8cd51e653bdd79cf34f664a4025e17333726dd9600fd558a3c33bafb25362d70e67a18730adde12bed9735f302c03d4255421f5448b03f9fbc651cb006b5cb586b92d30e01e3d971f36da95dd2fa01c73b735453ca424e9850d7a3a32ee745037dd4b9044a93aaa8aba05e1af6e7f92161e1a0b0a919ecf064bdef0bc5cb6a47a1657826bbbdeae47b438edff08bd99da408c286140817efc26704fac67aa2b83f23ff0ac318fff68a1f43fca391ee631f816e5ff3d3fd367036ad82832b4cd58a0ba8220f90a5a2dfa5718f570081d17cc0784f24d0a338d8d3d5ebed335173d0b60bfdf08740c0f163c3707ce19931fb4d689dd51b34bca322461e2674bb719ab8630a83bf5e7fbe789d1650867c854a09c53c63f0642bbae9e66c836c247838a90db380cc362bc13e44adb2c33d3f3e57e1e5262f34cd0fd9aa62f27fb33daae24125d3b2b93d00a923b335258a2c923fbc4850f5866dc42d03ec68bb8b90f85e9369b9b50ec3797c5729f84da775d0a9cde9bc909da68f612625390065bd71ab818a8d5bddca955c86ca60ce2372c40a2099f96571a2cf86d3e42b312cd4d91ea70711456ad91344b286c84166c4a9a7cc0bd88d35b1943524558c30e3cf
def S49 : Nat := 0x2321c9f0
def N49 : Nat := N50 * S49 - 0x37d4372065396db00c3c70744debf02fe181bf2deb23e1bbb74a08ef8f0e2651c84d329b04a484e0a8ee9accb26e927e79893d8c90102cc80772a9782db416d1a2d3684e32fad2159a0f099dc8fe6e0f21fa91f7e9b9e569c7c735e442d058ebc430ecf94fb912f357b29a571ebac3f13a35e1d518209a2275edee57990f19242c42e6f4f06ac3b437ed88902b4f88a99827fbd2bf871bad96ede6a1af0e9932e2cbf25c8f0fad4545e9e83b719ee99ff93d313040a5a7db5339538b61e831e5893e8692039551d5478500844d501057d20dca4f9cae7e5c1e46e2b38111b23c9559e0f0a1228f2b685e0c1cf8bb1ce5f6cf4a0b5e14d97a8724c2415fb6840d8614ccb0e5be62492f5f5897b802292d1901efa834037a0a3cc87fa82a643c9fca4e0fb42d1f50e1dde5cc60f1cdf960e81720131364bd96f9858a9e13d59de57ac75aee734cf80bc258ca50e89320a04f1c6b9bf90597431a4805e86ca621fbd75dec85182279e744ba359c1db2b85946c0c62052949cba489bffb
def B49 : Nat := 0x7da105fe48b1bde02089fc9ef0ebe151870a0914069ad62ca309bd332593097b4b8eabe9917614071544e52e652a0d797bdf4cea21dbd5c213a05f8987262b7fce098eabdbca3b1c2b667f99dd076ecc7eb2ec7c2f1aee5a1630c7bd25c6d9a5def0a58e507d09a6042154dd352ede10a381d1256297d967d7a7807a03e2a30020de48488024c61cd85b3c390d4e4aff29a8f5a431259a504ecadc71b70e0ed17532f2f64cc70c5f10f93fe1ea18cebe3acff114047b4d67eccba755ec62ec39045c1e7e03f90f687a5513ad27658acf91a940b13004fb3bca44b5b185c94dcfa7f77aef52037167ac1883b701e05d768e003dff6ad053be97a119576d3dd9d075be546e4c34b71c7e7681e265314e0d2300aaa48aa8fb2ba8d33a8a52ce773cca310899e22ebc19be3508914034447e8d29e11909f452c2fc1e43996e04871cf9e2c50a1197cdc5213aafaeff4f38536f78d1acbd108b2c22a8810ee12b945c051fc2ee534e29967858a000b1c88a2f14154727551f65bb0af279db68c51b810f332c31ad756803a82e4e1f8261af2bab065b7a6dccd8a0726423067226c8fedaea688c6137cc564aaa134e9ee965f7476a3fa7ded583947a3be2195116f2d339966eb15383d0d2349689fba3029cfdaf68dbda691b90774bff1395d961b7f5b5ce7ccd0596aa5ac6f058e5a8046c9de7943e1e0d048f603d84173041514d69b669560d27519f02d59df6c8de7638e35ce660a72f44c150e2900a72247e8e41dcfac6020362b7b0c3be603a00555baa35831f26081dbdfe0734c4551e94894ec5f889473ae313205d5847c0af66b7c0479947b37e3ab242196caf0299c18485779aadc755de131bbecff0ea4ab860a8645389c86463266acaeade96cb485425b44d5dc31b047e05e55686c88f3650b19a94063ec83bae52fb53d84b900b7e32bfc851ec703db90b2821d2f5d40852e19184f1f7fd7eae0047fb4802c1182afd75144d8003bfc5e8de47fe7af967ab635c18e94b5c681d37bc54b07b20537921ea3eea40674a991cb6ed8e726b8b0c28c0c7a53d37d68
def S48 : Nat := 0xd2f71904
def N48 : Nat := N49 * S48 - 0x3f41d0e1a7de284345d989011b892dc2b34a5be6bd05e8d9f9906d82edbfe2ac593ee891b537313ec6fa8afef0d103c211d10778b972e3d6eefd1f06097a21f2755dc4e9f8114b682cd19f6a26d0d188cdb0934870c06582aded703b580777315d939b25ef20d81e5e06b7b6a95f382b60b52556a77d5684d152f6e36e92652750010a96c4fc56dbdddf7919da71b11fec4476956e9331dbeb58787292da1b029a0a32d49bb979597af2c206abe5721927728559b535c05ec18be48680f1f798219072a83b89b6f2a3f5d42370fb2c5338f422860b401f36ae0583e3cfda43e25b4f292b0714572496a69a3c23d8ef74a3d9c3ce6f06924e30b0a308230b07140de5c9206c77903fa3c056955ab49c56f032413456a9dd392ee13d1d82ad707be7ea0e8adb6cabd138cd9dfc530c0bd20dfba5e766f9482d7dc70302fdb7629897d6be06fff56e91b14037cf66d1c15b3da1191b932a056bfa5aee1581b17c900219b09496a2c0c40cfd3181266c86c857ebc8f05492ed09b0fc12451d9
def B48 : Nat := 0xd84ba7d7636ef794589a4223ed323d553a6645150e71d10492e7d9ad00ebf574916b33d6d6432c458d3db447a8070b35b9b3a4ab960162e357b9d519f079ca4c7f5151a58b641c21e444472970401b2592a5f50f489634d15e22f8486aae4febf80d54e6990bfa7667ed2ed644f63c2ff0ea0fdb0039ac3caf2508fe6e7799d2175ccf849a610464623c5a99ccd08b1a8f40c8d6bfb88995b2e4a0c44b1596de39113e6a793f745b245728e61ea06e1cbf838705852ac97af55e074b4582a9875cd232cab8461cce24aaffe396d73a47a605b60141342c6f8406b0ff28a0a3a8f401a47913af3e1c7ec5580a4ffc73c721e898c0ffb1c5af028a5dedb917e1711415fb7663a0aa16c35af939f4d9867f34a1e4e426c7749544d91c2c14fa6bdc8c877a2d7d4433529b705e368a5c4364616827015ce268243b55bcde5d67e284f625dfe834fe5972e64d62b87d1db0d4d28d855cac82bcb2c0af8dfef8707af5c32fcfd14fe376c9d07e38c163d827ebdd9eae937c2b00bcb4213dabb7671baf2619d9cc4e09c333fe67bcaec0ac0f12e5e53d1d96ed425052356f1b68ea674df7a42660e0d042a8949cc0f56a11b57f6738d16a75f16d235e398cb33d87a3094a810f42642e8a09e1fe63d2333e22709d8164ef5a6bd15052684d7cc2358360b92016c46e5ed24d7f2987c2a0badd02f4e8d305cf3e6dfb85c7027c41d3fb46c411913a7bc0f97940b8959e75aad3517114c31cbb86cb5badbfdfa8c7f956fd9b359b1dfd2c52199b84619ac7134cf987cb3f72f56c86535e965b748688b83196626c6760f8280c5aca0415d4a69140c8827438277c539e45ca951b91c171278f671e403f38c4b5cd15eee9991bad9811cb1253dacd40ee0815554c609c168f5267147579fd8815ea6490372a64b29bd820898c1708a3d1df4f8f0f551e7e55413cea674d50343fc7e0891c5bc9e6f298eb14ea62c034ed9d4b989456b848b6d51751b5378ed12cc3e8ef5ebed885975a7f81abde6c03fd88e0f5b60c96605f6f047d2dceff05aa22e417b672ed15d8f1d2878880827b14d3f3
def S47 : Nat := 0x1b2aeea
def N47 : Nat := N48 * S47 - 0x6e502ebfce1ce7b6bed1ba7cf8db54c0d1f70e1e51e2b085ab530853a8bc29c339b1a3196061225f2b9e7896762bea7ff7b312b972b19ab2c24a88ab3826419b07e421adda71f31ac722efe87bdc62c38c14ef3b6f30eb6c9f9f9f85ec5dda10fcfb5a1590c33111327163a79e65d587fa7f5dd6877fdfaaeb7b0d60e3cf98b69dbf7ee3dd8da98f39ae1454ccc639a6330b782bb346f1dd9d5213a06cc8d50cc36555244d346067ccdb2a58bd7aa6d3fae2ade9a253d4d9c133b13203fb33c93d4d645191fcaf1301e8778898c86a4c3b18d27e7786292caf247967c128cc2e7d07c18d4aac455f0750bf708a82aa3f4fa10c6b8277ff08fdf95698569fd73bea4858cf47ea8d81f9d32a277ece61a67601006cbc53238f0c84ab734890ba16ecd0525e63fd8a5b11791f1c25dd0bfc023e8255433dcf93b30f8367a3be64b861dcc42501c8eb195b29ee97303c56ffb559dd9c1b5301e372613cb3f428d92339521042de1d6552948bf62923eadca57d9a6800e4e715e6f17d03ff728169
def B47 : Nat := 0x740cadb3167842869593d2a32602545d93ad5ca6db356dec6628ea22bd51c96a3523e5446d2e06e0224d4ca2972d95d5fa1c78c9258cda1c442b1285e2ddcdd5899c51286c69d9347d1782fa62f21a762d0c7af7ce1c24b93257ab52d7250d8753854f2cb2c929d98c7c48575545b090b3e49b9293284eaa671d346dc86ef7e2ea5a01bfb76f12ad6f1c5b0a64a9555ce95776bb0563306c4ed861d42295f993d2dbdba146f8730bf9f44b9c11d0b4afb7a723bd9b994e1dd7c466f8a54c8e7b2fa42ddfbc30eff109a71dc8173e314bc491e7342b7c1b9871fc350295624cef14a141a17cb669600d8f176d4384156bbbfd04736a1181853671a85883db33812dd913cffeb0258aa9c8e5a07a9a961236dfe456500ab6f768e7a56ecf5d89e7a60801a81dd57b7ccb9d457e05f43cdab205dd2e577f9eef2c937ee305832576745e2b37436f7e10a4f6edfbb7709f7f00a3149fe01958d41c2d26c4ff006da0c6a3949062efd7785be7de4eeca191e8029c6ad4dfaa79192a1e137d644732333058881c74c5b47fd47c335ffadd43abbacbcb873ade1c77b7f4bc489575caaed1e5cbd04ee802d95a9d357e2443198808d7024929a4d58864b55d9ff607d0fe970d68a634906ad4f78bfe7a6debfd2249b18a1191ac4f1d39647fa92ac22877cd81de131565f9a1917b24460b55b13cddfc087f9fb9bf48aee0dd72f59465421f6b3167f5e253bfc048fc7658564556ccf7d1587e1a970a5ef76b9771e3981970ae53b2104ff536a95cd5c3d8e3f317143a9d25f98c7d52948f1f1c377e5dfcd8114a354ffae02517bbc643f1c6549dd78118d350a5aecb85bf6aae1d19f88aaeff51df96a9601ee501ac5543206f62754c6e0ff8cd09ecc45e0fa949b972e11007d8a63a8ccc8bdeb48337540ab48aeaa2c2ff0839312ae05443f6829de997059b4669b21ba3c6672a65c609004049ed89e20b55fd9f6402b28d7af245d70a155f1e0c3db7b3d540ed965cd18bc5914fc2df60495a1cecc97bcd1450094f0e1d21e9e08d51aa37b5fe3886aeb33bb21d3799ad563758e3d41f13fd1d
def S46 : Nat := 0x1552ca82e259f78313c29
def N46 : Nat := N47 * S46 + 0x5a9e2b8cc1ad5b520e1784398f9dbe9fd932e90a7fdbd5150a337958aabb7c3a0f97535694a37ac28ad5e4ef153e44a0e5c7535b5f813a9d6eaecd1ffe8908ed375b1a8936577180361efd4e7242a84944256c045e74b074d2f0ff64905ebee54e980c72f3ada68f06d53d5bfdfce6d2066bbbcd96217b6035d0e84442b6528dfb10464ee6a529fc98d993628499959eff21794fd4180e1f590452084884e51f1c394188256ac355f6d83a96b2621e65e56aa7c39e22a3505eb536d952883f3e3304435a5228e0346505a361103debdd67b60c19f4c339fa6e8c777320a4e170f8ef13edf693a0bd9bd7b717f767bc2d1524c4bcdc85d64123a6c576edade5bc2a1869ca51df2913254f994082ed30677a334921d40a97f8c0e2dfef91ca2125cf1884408df8e0a3c76b4e9fe04d226080c9dae310f304a8a505fa2d85c430cf23e43c9d46877903ef37652d32a610b8d9c070a42a3568c8ab4b1381e69425d49d31e0789973e6fcfa8f05dbfe1cc69e1204629013bad3b2d34c9a303e7510e23ab6348
def B46 : Nat := 0xefe4a382c4c54191db27459655046bdfbf1f1ab2aed61acb691e14bba51dc064a389a3a4b961408ea392bb217241777e40ed899cb3cc8ba19bd443a830d624da46f1313a05faefa303f4a0c37f034809a5dc08755894c88d4dedd3f012e8e6c2e6054fe150ed8870e7160c3c800fb7483fdb868a4eecdbcbae17b9f13ce7c38871c93cb6468e946fdea88d5e3d9041b0752c0a02720c920c1f4055f3af4cf2135c06c394fe3ba4a6b2c35acd878fb5681958687fd29b3e517b0083e9f7da157c194c3dfc9efdd8719f741a054092d5d7aa1a9e6c3264f641c572fbe2f9d939e9254f3207fc816b85720d1d2cb2857326ac81f99b9c40e429b8b44f2a2372f361630efa74573f269b7bc96038a0b24cf9fa7bff54f202542c65c0b5b7edede59324099581dc5064a21c41a1b3ebb8ff7d41e8f7c877d6fcf04b3519f7b6c727ceba4e39a62549247aa944ba91d9d7a50e803b9a8315a4f7a856ef8ddc8371e471b75ae11285953e27e000cb0bca9670387cdcc8e5f9eba571258763da06e19891a9bbbefa0ca299a19f45ad3d80a08fbe564313df24d4f5cd67db4195388ac283c1f859f3ddfbbd0c87c444b073fd6e522c2696619c2e10d91d521959794a6932257461ad6b4f4d27329332ed27e07996d0907baf711412ba070b3a24fc8a570fff5d3b5380b52e09b791c69628716e5b010adc47c999063879ca30dc48309b2d84ff26f6e1b9de24bce7b3f1c726f8f77a4642b62009fadae8c3259dc58c7ab19ad2cc7be728df99bf31345b44d2640fda84f8dd49dc1920ac085f8135bdaf5c64eb00546d961e523bd05402e8734209730f7bf304043d084c70f0149b0e07b4d9fc207128d6ad0444f57e38bc30a7b5e3583b6db7ec87f7ce7921b6f90523769da1b1fc874ef16cf801ae67b39749e0f98aa5ca5b60486d35d4671bbe74cdd345fbf76d0cdbff6003eeb5da497d388d23827d8dbcd398fca54b0ad558ccf0a4cf80a71350a8f75dd405b1a07a899631c9d3dc71ba3019e559d2f62875ec3775c6e3849a0a71fd1c07fc377ee66b9ba4b8817d5f7e604858ad3e697b892fb1a302ca7babd649d1b
def N45 : Nat := N46 * 0x439585516ccf8ce86d - 0x3c4cc03652b535c95fab63ef73366f916cc7d363d8f4ced23c8ba003bbdadd0c4853f2ce184a4cd44ef70818e32be377ee82dd4c3edbe633b1c59ea5a91b24e3139016fa4dd6facb65fe56ee57d7315606ae3581becfc11732746861ee63516049e1db1251c934df8ba6c685eebd9ba7fac5c8f569ebbe49c1d3651d1105295c9ab3608490dd320f2c07809d6097faba803820d8866094391f16132a517b2e3b08e08e4dd9ba7f98b9783547af8478098a5ef3629cc84e625a67760f5587bf288990cc150ab8419438966e6429603896b1a9ad9e79591b470768754af517e197889b22c55b65b56a01026a80d4bde64b2791b20d08c998421643da78d4c01c15fc47bc1e1aed44f342796d80f608a313bc3401466ad200f055872e81e721b2866b44338a8511cff8d530596eeef47ee477c2d0ef5a3dbe8114caa107582587ff12d9f8067997d47264eea6e0ce479babd9e29503544f40f34a9066f2a2b2e45c46484b96c058a005e6b621a4fb8719d4c13b46c1b500345991325158599e7d71aa7e5db4b1b66d1e0
def A45 : Nat := 0x6578db601304cb3f941b44e910125f181ae4995c2669cf267f12ec131390f794c39971a867c70bef5deb64e8a4dea95aa62190f6a55b89c687adeb7226237553e27d77ecfd368872e40737a35ba437416473f177baa5376bb4af82cac95bf175b77cd66d151a7f537761662e4269ea91e5562e817cfac4fab02e88b7f36c88cecb8da69eb50558f657fcd55e8f368332c1308e688acc49bca4ef770fd402caa5e226873d278325d08f46a2c28e320bb02a81fd82ab00de9aed5b37f7ad2c0f25d945de21a594d7fe1a90d87c5648065db1eeb9877c6e2716b4effce66a9488636a69e012bcfe7ba14f94720ba5858299d1430ca724d6ab0ba4eaa9e8d8032e6bb9bd2917b43a8dd17a70dcfd94ddda63c57e26513d1f1836cf2f4e8c29c0b85552b08efbdda822c46eec6a36e7bb0a14e6dcce76c88c4f9c19a9b17feeb0a0e8c4824e64d872b6943ec8d7d8b89ec87d12c9046cf2b36d72a02a8484f4eab8cd4e1f4a5091b705e1a5f20ac75d3bc3629df20ef4b6e80694dda0ddfac48c817cd3fe308ec941377689875c22614a994df0d9bd8a2678fd2f5a711e17a4d67a63ac78107f1e60162383be4e64f774eec383145605d405446391605e43d3f670d9da2332fdccd45313bf09e79d3ccb2576b9b9380272fc9e347b58acfa7adeb8ba39ffc6e17cba0c7c206730250453f0bdd9a93a68594e6c46a770f6eabb5c2492079bd7a13af3192c9e1490a47f15ae22db848a1872e8a281e37eadaddeef5d20899e9e9011a4cf705cd2b5ea9b41f94f4be0ed6313d475e9273172e56b1c251d5165acba5c60b000c2c0931365adf3f53b09d086c7bc75fd41f8a60ea043293fee676d2ae3e86a01f7d58a6d9a7ca45992aa2ff95b92eda50fec0bb7276ce7a8ce5e5c2dd9b7bf885d3bb6449abc04e8306f3c5d7f892aebacbe378c3f8b842a053e251719d9f1140f58e0854207c02e1b552acd9977020a07fa9fb16d3cba65da006e023752b613db847af0ac67bfc0211ee8b6feef15beaa9e24a92742cb4d993a6e2299a09f6bad09c368227089fdf84a042812758403c0eac5ce9d882c84a39a1aa19ba87d3d93e780e3cf67ddbe
def Y45 : Nat := 0xd73e456fea5413f101737fd2e8d7da005e36831956aa19576a9d8e8239c892a90a4e93ff106ed2babccd7b4ab87f9b2c45a28ee4a6becf2d2cb23c004da25077a33efcdac7ee4aaee7a80c0f83a349853127d91ed226e6bdc2d1bb427b56d70f3c9dfa7091e3c6973f52d00ec61463ed301f503e5924f5ae4c3e855223a38f40df347dd26b6db8a9d14b9565dd640ec7af47528b2b620b62dcd1d927189b3bb53058147cbab8abba6d7236768b45bb2a652e7178c8b8cc48c95ad1b557f99eaa686604803a8789095745b9f3e1412a59ce608ec5005d2656537a69b2f552931b2eca35a40d07f30bdd58e90cfea15fc165c186622d62cf26aaf2941ef98721d9210c8ef1cd909df5fb23479844f88006b7ea511933b45845777d7edbe893ee42f1bfe4b76a9d6ee1a5b9a5f33955f84decf2fe2c4f09bd42db3f7933d2dc897f2873ba8b1c5a8088e0439229f6724ef0495f12ba3007151883057ffab0d31785b00cdb0d19e31b0a779a214836bd149b73575dd894027c3116f9750224692f0cd6f69938da15d6f2c92cc3511deb41d4fdaceef5078bf5914be797bfc73de7e4e4335f6f721eb683b89e047f625fc60f3883e8a46d9fbb808f94101daf0f42fd11a57839aa9301851b69b444ab9317710b1f3b80765e81b0d0a7b640ee2e5c8ca7383b11fe7252b0db20b82aa90fb9e906b76ff951fc50758135e6a46dc80ca3318e51b9df63198335c16403274f745a9b74d11a169eb1bb92b618d5b33cf4d52f489d97392c85082c5b02fc3bcf04889ed8c252647bbe459a54fd792367ccc2a6b01bac4ffdbc98411719f1ca55388808ed92ff5192d664814c3b6d2e9fcbbfd22a94cfcd148b55138a0700e52e1b28b87e94493a908085fe854663e65eb3b084af46ca65e0654a707e619130f66acd4dafa2af101823fa2700e1c8e2e5cce854b7212e312754965bcc1dd10af159e16e910d1d6c7d96a42242aaee29bae96094d32119edaa12fe0f2737bf892c02457e5519ea8622b826cfe6e38914520de2d7afc8fec3324d163c2c19978aa4e610f8d3960eeb9b662f4a37ff8fe3ec28aa0567046101f6065093b41061e378a83c
def S44 : Nat := 0x17f5068263f3b69957d
def N44 : Nat := N45 * S44 + 0x2b4833b755ace65ab4681b34811c3c362821b32d593c356346b9c2c908a383e4db92a0e76552c2276fe6168cba76c30d9bb3b8aade12ce9a4b340891e924c377e324c6675d7a256867e03e179e29c1105e90b4cc97da571dc1b9a6856ccea872f9061d5f5dc62701805ed8c7ea9c94d50080d2d7c2d15aaf4f7cdcce772551898c01b11b55ff45407662a0f0e4bb9e3f6c497d350ccb6a23bd196993ce8e80f33c025caee50a0f4e0cfb6dc59ab549dc256cfcc026da567f299142af96553cacf31e4790d5734918fe65a4f019c3b5551b91c95a31594d4bad9cce796f68e28e549289184004d6ddc9203fad2467278c463362a344b0a1f104152ca13719567cf9e0f65be33932ad2d8c98819f8f6a515590734ab564aff0b512ff8acfb78069b8e3423f65a38270ec409988673082eb3b631a42bc851dcd0162682b074eaf58817edcb9a0c9dc1804c374802f95235ef0a8673d1a893bd44bdd19dcfbb3a87da354049a316bb38fae841a1bfdd9e4397386398d8a7903c92efca6660b68ba93c3a319d816c8290e6fbc81d23a
def B44 : Nat := 0x50045bcb9a0efa6f5a1f77eb9acbf7b7edb959d9bdb4d3c53329ad0f7143520e0e8e0c2ce9aa919bcc8a994c145998cbd22f4c1fab7dee715e2b08cc4353c4f636c668a17021c52f9a1404f87aee76dca78d7c1b700fad700838c3f18d7cd6250e90935d438f49be6b50216f9dffbe3e342b004c91f6dc15e3461108b7adad688c82d6f7f931cdf1ddd6c65a1a3a52ebd3c298440888974a44d5c715425448412995c426365699808fadf465931ac08c1c4950a9903988d012c769d046cf7519b2204177bcbe7d279d133b31c19bc869da874ba4c61017817a4d8369337cacb570fed2adb4ae1a7d37c1b390098b512e7b54c78b01e5e8d8db9f52ba302fd9993804b7ee2c4ba02ff531af17bd07c870f126db3e05a5218656b61e1da530856efa097014741459790c0fe57c4b3e36d05a2e2622c3beeba13e9cfce20c31d5890921899ca12669bca59e858aa3847811ddc4b454090427a05537cf0b88b4dee8b500eac26b0505266946ad24253a943e7162e4c9acb8da9babdc1d6274841782953aebe188ec16dad1ed91fe5cb4308db8fa169c182d02efa780bac3bf9955e10f98c9286fc8400bd8d10f866e401a8f99f88d1c3fd8ba42746e2607dcdffca28213695fe8b27275bae895486c49294d9ef25e094197489d6730b658c0a850e2640bd2f12d15ca1bd9931f51f14b4264b58e1aed70f8748e24ad03e7922232c6867499c02e762c37cd4fdd0a316c2cc14bc746ad86b2d1ec860bb4a3e7ab9798993ed2dd705c3cc0872a6ea2b26b4fc284860b38d5316c1fd7824e389acc70194773f5c22fcc9c587199ed92793a0df2a6155ccfeb938bbb73309a63401b2bb49470ff792cf29aae6b6fd9ea557aeebda05cc58ee0517c49b754478511bb137fbe2d23de2e249df2c6e33c6f9e014a535f0f71dffa2e91da9fedab71239968f67474d3e367b84779594a89a500c1611e191bdc79783575476937c1f0e4e6fc216b1702952fedd9afcf3a34570e0d598fe557cf034dbcf1498c464eaf9015f872cec7be0b2330b4709c38ca7514e699bdbdf422a7bd2216fcc8185ac04d3027080d719a52b865172d61aaadd9494a357e9b7c5b2987358d54d67
def S43 : Nat := 0x1371744b34
def N43 : Nat := N44 * S43 - 0x15f99204d22210b3f1580d23917f8b7d9402184445fb8a992c3efcd2f994b9673b801f819ddd13451d3ffbb48a91619215d5bb87b5d6f75233927ff27187ab97e13bf1389f8af6e4ed92c2d639eead388d8a5cdc1cf06d52bf2fb1ceec969887cedce08d82f925da90377f3ae37a24c657d8afcdf1bf8ce27496224551f30da03be836e6007237840635bc8ae1c3b3daf2097898b5194e24a1ffd13ad9185fd41e4572a6517291d1889e9ae59ee814b4af655b87cc8fe302a8ea6c38831c615f03bdc8e0f448de8bee452fc9b914c0d55991570736fbe4f87cee78ed82ee31c4425f75035c5cd0b8efa19a9fd53613c2e8cea54867f16ebde5528c5f98d18db7cccbb3269e1bfca25a804da2d79d822ae68f0dd604f6641b14348b1ea38f48dfec2307561602480c87da6bef9e2c0166453cf50558f670dbcb7aa1c4eb82cbe71bee66dd6c98a2c93834a7bde31c10bf81e3b6eed6a67a758590e3c9f3e1dfb66a85adea71f4ff2af0a028d6acdf887b0f32391a3a24b512a276a5ab5a61cb37d65bca4744bdc4befa349351b704bf5
def B43 : Nat := 0x30834d3ef287a1fd81110cf54d8cf8bfc341a14d366ecd66d0e26777f02ff85e33ddb5b34a1d28a08c163695ecd26059b05c74092f13804b2e87c10d58b7367b20f0dadc8155275b8d110bec0169b23bed89376352d9123ae6697556a49d5faeb65c3c4b5c5bf14071f49384e0bb7cf383e4cbde2bd41a2ff1968e7bdeecae88da5bb220642d31ef51c5f3ea393455b330c237f0137a256fe9809796705b7166e552fd91dc6dae08ab7d579ff66275e0be767656170a6b6027d722cec333d0993365013904f1ee7f4c23039408f15829c02ba0e8c4c89a0ef97bea3c87a38dff9d33887dc1aac6490f510c960c3de6ae921481a505cc2594396c4f767fd616b972f06c4b5dd6a68fc04d91516d053d090015914f519818654753b5fef55f8f2e092cc3d5e547bc2b59a89d797a4fcd9aab399756584dcb4b63faead0f531b99d069f53b9dd3ff8c0c2dc2253586b9b6d2541dadb07c0ce5b97439ded5b0f528de7cb2eb8501b323115acda837f38a53d6576afb003b3b94d2ca458fe6399901744a28a27c7fb51a66e7f3c8d9b9e1fa5067af7a202406b3d80aec95fae9dfa556635477ba9e83c9060112e790886cbc914eb8c4b71c0973779181425406365683d31a8ff993dc152b221f9ecccffe4a7577bdb69cd9eccd48119aa3027fe73928990446e5db3219291e5d77dc51a0c0a859abf85d4d495b5e00f67bd9ff32f30b42f80b8b9e955b452b56b4aea11b780e77e6cc99390a34155e13b958958881aa0866d1f1d4a9c921c2c53767e92d2b25c890b0e38f8dadff57ffcfcb39b93c1652f881efdae0f02eb29fc27695762c7f4998b0fbd80e94d8b47321eeaed0fa1a9fdcb7210aad194d6433f915a2377d0da9484bbd2bab573c497f5c44240acb6a58fcfc491f9c11bb38266097a1f464156788f0ed68e5acfd4e63a507137e69cd5e7c17eebe14571dea49d58086e3baac6c9800272f4313de41f4e50c079c0b9b4a9cabb1feb8e9033806b72faad277afc6ccb935846b12df264e20d1a1ed00b92c752e4825bb2c67997c2c6100af614e7fb92c2216564f01405744d47902174a20bb1c92c296f0d08e1b9b83144ff8e5240e1dfce7376dc8f20a8632d84
def N42 : Nat := N43 * 0x5db76a70091b610 + 0x34fdfb746354078476d4162bf0e44243075d20b2017d413d60e6ad6e556dc5777ce85ed87b04f29c29ce27db4faf7f37ef0e1eeba0f0b7173b54feeb8815e05efd68ae80f74f765e133119df5d10947e5dfdbad6bf37b3095b2860f9e6b43243d5657785661ea6838bc2dccfe2cff501b77084784857117791d11241532d8b248353200ef1b1f0cfc58cd164428a4e8644fcfc11b87b4be78f45d4adbde120ad2c1d870a538a26092ef01e445dfd25921ebef463e83a8383cdfbfb055593a829fe5cd71772a221653d269ddae3ffe2ac8fa89f225eea5429092a6dc9ffd77cd0ff136510830b23a49d7b51bc49bc5b7d8d4993978d4e06a409715c1c2184de246e1adb703efed237d1c4dd6bfc98bd030bf7ce3be76850ea14d470a1ba09cbcfded5122a63e05def808772ac90c72f38f95f56aa9c4e98bcb391443b83dc9145f82e89d319afec420ff60f6f2477794bd6323cb661965276bad2459688743a90b4ca2537eb4e6d35379acbbbf4fb53a4f9b61a3e5dd5bff305ae8bd92c89944c0e5690260380736eb6b10c10c2c4be2dba8e31
def A42 : Nat := 0x454146df41376f15db23295c1bb930cac77edbf4f1d1e1b4b45a2258c77dcfdc4a1d72dc1f90f039c80706b7c9ecf6e1e94c56768b8db0d5a5b5aef5c97fb3ab32d77056358b1ed3dd5f8cc02ad1e8b101949666815638d2dbcc25f2d0f651dc96dc4c6f308adb85ef80cb773d30da57c4fe1ff151bbe07e7e0c1eebcbf9011266996267a1a713b0b88a5e314b5f32a1c9ae0558cd67ce4d8dc5f2baf2bd1271cbf417f238e55006b586943c7397979fc8e83582dcd35badc9016d2e898e77784030bbc8eda88163025acef6497d468aaccea8d1d0e12c6355fdf865f32c7f92e03f0f979f1ffced0abedc1e35ea564a9c2d8f17ed449c964475d86da047a95ced7b6578d80f18293696b4ef9fe7ac99ed7b795a41f2a9ad091ec860f3e0cb61cbfd21448e9f9ccf8655317db59af8fd2e09de0cd214db022225841cb5d254444cb91c8e87f05d9e817b6bfb93ee601a17987819f31a85c47870192d34c45466d8d688c41eba106f7dd02b268b4be2b309e1b3384377bf5c6071ce4576f62be25f86861dcc63c94aeda1433440d2dd251813209abd7cb9b0444fb4e876febf42d02633e7826955c7ad19ed5b0df82395ed1f5dfbef64c1b9b75f9a453b29d23e6aa7334327b237c45c4785897b14d30d070b30c0a0ca338ba8c48c8560923cdac77441aaeef2850ab3db30b292a5df93e95bfe2efbca671881fc61f5f5ddea70d46196681073f23d0b8071e480fc2e3b8e744bedd63cc5eb7a10feceec92f585db34b3dc6ab37721c8de2e60e1cd498938cf25a040c39dbb553fb99e6a0c1e4134ab015c6147184abdcba51ca82db639c5af1f7f69cf032778392e00b1285a05e7e13726f8a707a8db4962416c8bcb14d9d46d12662d75b9cd28114e8eb0a2cd1d110e1650fcb2e92c820f56289a0f0fa7beff751bc831df65da09a0c089b8647e7c6d8d4f525a4d0cc3719c2e79a76b32a4822db660686efdb1b4bef053b41bebf2a9de515741324fc2da437ddc083a2f539da747fa61ed008e952b12142ad6a739785f06a2f1551fa22525f3f7806c7cdd686e3c65df272094915c5a5464dfbcc06821d1f9351cde5a2a113537d59126930f9e96df74df897726051918dd7f766390424b
def Y42 : Nat := 0xd2367cd5c51b76d66990aebf6ee393c25c24afe5b27e58f0422b0cd560ca98756eafec4394193f37da58a17d0da05954dd85bc7cea81c90257e5248fd14ee0d29093ff1837837094f2aed85069645b3c9922b0ab8596bc7ed9408265f8aec0a8891147ff7b22a14c13b89e83961855f4f5901ff085ca8e43213e9b35fcc4899ec77fc65640dbdbcde4aa03811705aa2ce1c877978c7e2224bb90792bea35482519a67db3bd2b367c4c704dc7217c28dd09212eeadd9223832480d3a2507afa7ff3cb2b4d30c8172baf7d2c41a0c268bad79d3a491acea5612551919ff4dfcf628557519e5991b8fe12bea99102c76f9376655ffc184b0b32ab2eb7c1a70917042fc94165b0c44c266bf9da2266e2883d3ce8bc618510adbc65c5089fbe35477b0347ea16b6b4cbb08c05b614f0d201d24f693468a3182caa9ec9e3c37da52e2398f1af62cb284b829e093cce41270a440a4c66bb78a78027d8e999729245a4994a79dc4c1f09a5ff56d7419db9dc235fa2ff641d50c881c68de2cc349d40d172636efa9593b0988cb6439562c12d593e558b61e0b4d7bc80571bea21e02e7f365f4983537d68e431e3ac6cad9c8c6de04e2aceca0d90f053b79c789d19f4fc70e07e8d330037ad36e133711d5beff16e2b0b39a62566d448bedfbf85edcd1702584548be065b954398e5e91036011b04121513248627cbf269995f86710f789ecb4cb63b6d6515e965f619c636333413c4f30da783072d1580b93160eb6c29a34cec00db7c4bdecae002514f6e4f6d2e601e82ec97acc7b6a8eda7d2c4d0fbe2046c2f47e1d60dce157a3bf9757f8d03c81442c1e9e9a0435ab1b29e5a0eee76254e310e9eb7ab18011acb5dcdecb9cc43b887f6b1c382fff61109945fabd18db872adb51e9f25c1b8b86e220d9fbbf0fe54d0f3501d63cd731e67d2ed842c1acf06dc31e953ff41534ef502948925522d1cc904964f9412bd2ecd501e789a5b6b524398b37ad26dcbd171b5029a986a775885ba2fe81f495a78f67cc054e0138e5c70fd50f1e7e3050b83aa8d6a5c7704cdcda0c072b3fb3711a072090c39c1d3fb746b542d364a187b6b5a423f3af8e0e87fe4b2974bdb7a33b804158e256e080a166414
def S41 : Nat := 0x26316c
def N41 : Nat := N42 * S41 - 0x3143cf2c766f194ff912433965fdd892b867afdb33245a9fc0282085af5522f306b1c0f19ca1146fd3ca221f83e4c841a90c6a67e98730254cfc2ee9c8aeb6c96a443d3c5f8163ddfe72128d5aebdabac36047a052716a7aaff43a8289e49bf8e33206f5ce7dfb0a25b0054cdee9365ac7ce8448c504d7bb23eb7fdd2877354aaf4c763eb51b82b43b7833f5dd1146eefb126dded53aa181acd86f5d1a0694bcf38de954f44920bbd34143af1c34bf3706a35b75bd90d67842b535a12fa2254db3594b4f90873b3bc1edd5deef4dc142a3c2c2e02b5eed1977b0aebe8c236ae5b59b3bcab1bedc6a0816923d2c1136d33e840386a9f5363783b69df284a08750f96af4c232db6d2841124db0d47b5b91d6e6a67d96594c6070aa34280cccb16e613ace57ff263ed86ed97a5a07571251f2bb37c139574ebb0f87e50425b6b678ea8e9714ec40f87e7d7193447ddd3df87dc7b84e55b66d8cc2c7668fcd89dabeca034b4ff00e79be1ea0fc6468aa4efc6ed0e3a309a29966260ce2f7b782b4109074c89d2b7778104c2277919cdf77002a5e99d5
def B41 : Nat := 0x2ebeb60ccc498634a6a62f98b7e303045bbda0b38cf45f83bc54dc630778a6ea6581b2f9e184b8147936a491323b5ce3740d9c6b16b0d8e5f8c56834dddeeb3091cbb2ddcc14af901b4e282fa21bdeda6095d9a8890543ee54c1e5b2bf66a8469aaa447292b4c7df544811435774f9cd0118e601d99b5e1434f246c77fb31be622f1ce781362d370aa81701d882ba02ae10c4e964e81f9cb0feec605d05df9c0e3064260ad2c042f432433fcbe4dc2b6eef24bbb2182163ff8c30d8356feecb223cd87193566778c067e6eccb9dc11319c713806745309871a6f44a60b1730221ad52a085305e0df1129ffe06730525f07a57721c1807193c91ef83a69e710ce0ba4a51cc5fd39bdad97e6cd3f329fa7dd25d77dea0685aadd833e3ef9cd08d404745d26c35ffcfbb102d35d6816181f3c1822752597b51a0891bd932289ab962fb28b242d869edc7dda0681546bd04583cbed1ebb6b4f9f6d5eafd75d0e931b3ac35dc1b960cfc89271b29c66d13273a18811d81802b1fa92deb9d86a119a68fa7eb4979e8ec431bf4948f591cfe2e245f3e46a31ba3b1488e0ddcf590e6ad37ac366a7af8abb72797c21c2f5ded7b174501fc8e3cf28f699921ccbdab2041f76bccadf92edd513d856d047bf8d186e51c994a42b657245a5421812ad304a5d740e94925646d59b73e03e565427b2e607a809320a73c254d2e1e15405e93ab0f6bd1fa52ed7bde713888a899f598762ddf0091d4aa70db2ca8666004e2ade7fbfc6f75c244d72ea13a4a08aced3946bbefa4a029264f0c37c36cdf9f87826c9495e199c2f04a2017b0a0087707a7957695ef580c261410f1e1f0d2c35f3bf5ab3f7d874a6adfb8332ac85b69968cfcc53e80ace7bf1badd39d4b0364d03dcf5180f372ff97e385febdd07a567c3c77fb34b99863afc5bb2a056ed0febf84daf678c4c7d9bc72db1a8fb175a69c65572535097290fd366b2253c04f42162b28f8a76b85e4251882f709ccad3f5a49803d49ca670a7ba5361ee9027743085ca6d2edb97c899d8d8ea4b2f617db528127b18abc22d64d323eb4cae0a624fcafe13de8b611028bfb228f5d3eaf7246f94f31585aac58621b5730a5c4d6fdb42ab3aee084933a28d349f
def S40 : Nat := 0x8205566656
def N40 : Nat := N41 * S40 + 0x294bad187e95ee61ca10c16c5e9440472d7052bd0987c6d66537d5976da405d3659d78e89d329787d99f91920126f19cad5007723347adce69e9f8ac1875c73c9d949239f68fbcdfc4252952e6108225648e82f6379f602bd5fb31c090b82c7f7662500a480599de463246e611a5457605a48eaf9ae0679683a598a828103074a97ba7c884cf6dec24d533693cc39fe410992c2ce9e338a39403490d52f9a1b4e3a68dafac74b5eecee9871f1d4b3989fa486fc84137a58298117516eadb54edb4508f35c91851771b6ecbdf61158fcd481ecabd66efd3fa617a53369d247f4f195c77295c1ed9df6648a9aef15e82562ea71879338ece7ca4148632466b4801e717f2d796c933c450077a97d2159b8be735d6d9fe40895cd2217948f4ed1ab64b70d5021acee59a452e59582ed596d87f628ac141126c066d332e20422b684f55003ee0c9362a558dca30d0f6a585a5bd338b9f95a471866567816ac06846f9297b276e0567b80772157d477414e5a558f8ef163242ab8ef1eb9c99e3e12e91621d7160a5b083586d3df73287fc604bb9a6d58432b9
def B40 : Nat := 0x67084ce623ae338c2c7579ef1b6ce5326f71ec7bbb78a8c495292d48ce8c7c71da1b58d2691fd4c4cfcd7971a0475a774c83af80af7f665e5eec5786730307db3982a58acdbabfc3115a140e311f9b4a825039b452335e983b54d4de164674ebd2bcad971ff3547a40c5208c776d990de6146e3320074b601783ee9c0b551ea1129f15c0cb7924edcfabd9e8d1aafc44db042778eaf6ae3a773b20fbd72112eaf6123da98bcdbb1e24839e89d76a52bc886e7b8a162b93f3e8facb1272147cc560d9b5c337e02a4a8027bf4eecb771dc4fb6d33ea7ad7c8a6295b4e91390d49280617240f785f641cf867bef5ce460ff0e2da6d9871d9c2f2a5abd26a4da7ba45e585cf0329e510d4312401c623575b66cd6282c80307b8d52ae92769a4a7308de861e89a92b3c9575eb6ee24d83c0bf5cf37c2295f775b033704ec7ded2bd844e3514a1cc5b166cafe8fcfb2c6d1e81a0dbe44233449b09d345c626a53b40155f7cb41cfd07924d2d456da845a239454608abbb5fcd21ff2bacf7c8f5b6f5922b0f4fbea908539527d933dd8c4e0c2fb65c9ce0f50dae1b971f736d4fd79b3ded2adb7d77042e319a732450bb3206b66373bec78e930c5e6ee2d6071cf88c703988b82e3eedc7b2d70b3fc17aaa8892611d36f91e0ced508d5238accba99b595df83871eabd82ea26d8a3cefa0312684ab38e649848c13ba1f8d81591902f04a8f8ca2fbe9376b837dc28609d89a017211f2dc898dd30d8db83e336bcea7bb43f0c76bca80e9d09758c3c18cb2257f93fe4dbd1114211f818467b92bb6963b74ff1ebe6e5e400ef0f7a3ebfe83d04efc317bbb338028a13cba8897ba1fe211f102b47793dc22e3b528c30ae2f4596fb83e71ba47f315cca87e4d44088b568350ca6454e90308811e4960cbfb044b3406046dcdd3b4715789ebdf417e576d912c3efd08aa742b7b92343ee57e659f4f48f6f075609302ba019dc4564e8266f769fada0820acf942009f431f95a3cb7c198030c0ada36821186daf9acdf7f99ec9be0eb3ef25008f541f31b2e488324d5e4fd450b121081fa11ec6022650ea056a2aa146649b96e48984992bc0d3781ea076b1430745c4f4e7d7e86954f4ff8ee847dc265b8e8104c76ccf526a
def N39 : Nat := N40 * 0x7a95d842f + 0xeb70ad1d050fe9a45dd310475a10fca912dd872df20a9df5d7a657e410151271fff94862716c4a25b72b2272c1168a9cc519b1da9ab1eedefb794d971c02e3aa172bd45a6ee67a98ca897861639f7ed227ee07c823313a649a648a9081ba1b2ece26f2c30c44e806c2c76e05ec8339c1da16913dd299269010ffdeb39980e97931aa8a5ff80cc012996a394751bcfa51a68018a26cb35bb3667fe26f3524ebfbe1f065871412b99f11aa230449bdf35c29711bd212838414dae14407c663db77a7fe2704df7be40be13809afbd3fbd05ac45cdda6f00e1653f2685ffd376381d15e8cb57a0c0518ded46d21775af339918421f3a965a9217c197dce4d2be662bb1b4cf9f670ce7af2c3c4311a39d43bc4ac2841eb74e7175f52599af3563942d3ffb37125a226163189a8755487dd067d5240c8f4eeaa20ad02b9fcc7b4d001c84720bac4050b8c1f679f7515640eb8a8420d5c248f2fdb2116e6fa119f5894dc6de46eec758027ef58daae2fa6b2b56dfd7b8f0bfb80ed886791e63843f00f3502676546099a851d29843950c028006291aac91a5b255d64
def A39 : Nat := 0x120c2d18486d8becb02df846a89f41daca32801e7a48af8493024f1b4c3007cb6a698c50daf72337cb411f3897f93e2ae10d2a7eb14112bb9152c5ebb137d5b48e7c9630aa93661a132f95cc4255b7dd2c5ee8ea1208ac42875d89d581259fdbf8c5027531442d0d4a8b3fecec606feb460ba91e74602d8cc53e8b74f2905368f36cf1d489721c0a88f283b37ba1b36ae157de36ff645b4599342a43da1c68afba34a2e781f0b0b4b9364ac028ac3fd90fc45eb698f9e525b470d542a54f690574b805dfd8bf8cd430d8ee03a09a643b3e46b29d9c7896877db842b744b36cad7a98d0931cb18ca90563c4b7e04e8e9c9f9ab115bf1117b0e5c7f55349f6522e7ab01a3eb1b6099b7d1261e254f3ffe02587854e35116e836f5858162ce8789a192bf504e398de7a94b201032cc8ceadfaae9a43932cb8e6405cbe28d6d3ef671f2cce01a89f8441d380b2bec34c270d22de633b13c09bc26fdd7e6761a72264b3dd7ab85ab8bbf957f1bd1ccfaaafcf58162bd3a0ca4720f0e03fc6b05bf6a3cc5359f014f15ac2ae9b9a180dabac622bf3fd6a49ab6d5f07a93d03a77eb56643ace466b5199d4d82c4036844f1c6697d7d7c44ee0f182600b8d093ba9ee3866081a9d36fa0d03cffde287fc9f0a31b0aca0625d40a5f60f00af10e6d37484120e0bbce001f1f14196d031347eb17834fe499e95502075c561352eb83ed43853358f9d2a3a05fe91d59d461219c12588c7e54f113b9fce23fad4cf3a38f837648559614120b25f246f9c5a684d8b3ffd5ebcb5c2c87c8980563d337e593712d058f313c59838c1c0d9045af9f04934346e5fe65f96758b560e88aad144b7ab784757096c330d549c0ebe8aaac83d8a5b5a3275d5afcb44ede7a75a451231fd9c19a6f23c8cf1eb22bbf2d0db7fa2e411acd1166e424092969e3e1ab5225fb4d24f0abf47e80caad921ab3b41b74c4a5d83c79cfe756ba8260b4605813df8763414dd9036c095d9c16c42dcbfd14c764d9ba4335912a3882a0a25eefab23b6768382dce817a61560aa9790c22c69b5e868f92e743c40a5e5d73b1ac6363889d8cc73c0fa25ab680c7f124a591b7ca427afd4b7d83febe4437ae1b197ecf75f21cdf1916baeaa93064315f79dde5255b121b
def Y39 : Nat := 0x15ec5f217ddfa9d51dffa886ae55c2821744c7d1bb09b515e78881fd21ed7824aa3bb5a3be243f491ea9531a6f5bc6938351473e57501c7b333c3c3de5407fe6993cf08f08993b24676b37fe2d384915730ad2ee83add7b57b09ff60ad5aa2404a17846b93f4a2d7ae2499e8a6aed80a0723a051ed95d7bb5aae1c3f70063ac2fc2a55aa99b411b12eaa3d97b9e64108a351c210745d890ad062590793265876adeb4e8e70f5a4bd6795fbd66b4c8ad4440d400c2223824929b32daa6aa87b67248f236dd8b9380dd0e1684c8b478d9776bf7b835552e255ea78260653c0957b3b912d1d7be0fa2d12d5c6b5dde41f1607d4a9ef77a1a2930ac5f0ac60b8f85572e76109308153af6c974ca4a2673bcc282ced2df06d231237bf9454e21672ff9d33fc737d2c6b84cf9c8e861861eb96a7f2062514a9de3ad22b63b8449253486a0c53d7705f5207a7eb2397bf9fa59cc98175bb3d5b9cb4d8d390af6034aa5b4b68070a89f4608891c282ff41198b6924e6a0079d8ce324583a458e4ba8c7a13d126027d5a54e7e38839f51587ba73ef9f98f68fff27d7ac18f1f890a17c523f1b94a2deec219bc3cc36d6d38829da0211e3fc02adf6d2ca2997b162ce08488ed573a71e540ffd47415d21885883b92db966ad2ea82188524dbd3e63e098eb85cfaf4341ff6954000783aedebccffde2913653962fc3a12729b000604c560aba833e22747b68b50e96309ecb3d7d282c17eacc0adbed128ae0dca56fb01afc3076d1ca0bce93cbbd8420cb621cc4bf6a3b4dfb42393e94abec3756b334ac50ba3915eb7a16fcf484df2f0f3f8f1b08443ef24f517ea45d3be3f22441fa29130e237b7d02e381eda4bc8f7bf38795ae2b49bf34907508f4518cb7b33c1a88e5998b2849a779cd945766a5058ff407c120bbba0551eb56c7bfda0f655f8dc977c540a7b7de087b203d9a979437fc7a343769c1fded234ec68e8469588890ae5d1459ec9ba35fd87d3e6097963e442b28aa6ff14e9eaecea8089aa1c861705a6c73850aee90509eeb1d65a8863739e49a1d358b306d41d744b87c63de9c1d60a729c20a193604fd484958a2824fe45a27a0aa3199524cbc31e851ce8dcdc2f871a1dbf820b4be8715c2610ec53d01dfbe003d
def S38 : Nat := 0x17a79366c
def N38 : Nat := N39 * S38 - 0x629e6784493d5030b661e2d34b276e4b9e4738c545f6c36c325b6494a04845ded91b276cbc43701fc73618d3b733dd572ce9dab3c53122326c7f239b1724ab74a081c0a7865be685c91c8deded2107396bb520b34cf35e79d3848f4e6a2a6c5e9802887f8ae44e37f42db537b6b8e8278cbb5ce1f8a8b36e86e635d8048208d7ff628fc4f29efac97afdcafcd11e5977cd34a7d6150744c893bcdffe444921382cff5bb1b3ce44b59e8638beb4112cf9a9bbb3ee1a212f0c45f194de39dc963ab1ecca9fdda7728519d6787619c91aae93ae031ab5f53c5f2f379bfa04a01c072f874dd839a90346a5ff3df5477166c0d666879ae5708ed9dda1649a6d98267004396120c3f48307218b9f75aedd657bd67d2771587c0e401cfcac0a96a423d6750787645e8b886398c211ab9b67b84fe8be237eac9ec673bd58fcf68c5c0e3eab10a6b078ca746c77224a455b8f30231ba726bcff5cb872ce9bf0dca65873834f45dcf30bffdd2212e93b2ee10947d9219a08c844ada7efe977c3bc6176b927087bf1f5bb3524219f494a61762ba851528d8f15403c8a095252f
def B38 : Nat := 0x21638ee2a75a4983b75b1b95bc9843ba96c3d4c7d6374668c876b03409cf3bfc53b5d195adbfb9cedbbb0377118900bb8ba57eb968c791b0f5edae676f912a35cd57f0d5b2e9592aca5e36a343de285dcd83c69fec7ee34e8afa25ba2b2c7430857d6a4e2cb17903fde463e5dc69b2332ba67d0d2d6aaec41615feb05dbc6995bec162a8ddf86591b4706fa15879e76db1df6d6498edc1c1ab264be72eefa58046a8687bc2b2e8e292ac9325f2de964fff8904616f95e8e24d350a1f1d25119d22d02eaaa7463614d9595d5637a5fbc3d92e4e6348cbe4e995f47a4f985206b9487f20ff2ddce0eacdd40fb7cdc9e65d334f9fc850f8ddb948d92309f0a5a68a65956076a53a0de968a25dee65ce38ca3a7cdce4525f8c4cf16d2281d7b2e0daf3b9e8167f85b42383d2de2f48d1b6b4b454bb2f7eae8a0754110b1d9335f51361adf92b4b6c5a58f768f97bdb0cb923727bc185101584367e1d0c14d034c5005c8e34bf3ea02ce6873652b4a0aa76cf99482b8fac6ed95c53306d539cd82edf49f169a29fb4680d94bf13ff4fbb580b314d311496f85db9427b84f7dee0a03e04f6ce0373cd05134cba343c41c2450e746f9c976b67d6adbb89f142ac6b475f1809d06609e389fd18d87261462b6bc6255c0538d871b13da75579abc8839a2ccc0c5ae59029f0f10d482b17aefdd8bee4e6de64eadfd61831d7ffd8b5f62d14029726e2273aadad30359f7f9531f5fc83bdf9f29822a295bd88e1ab20838591e214cce289dc0a15a3b5e40d769fb057a8c220538fb05176ff6f45977c5d550e17a9ff09f0e1f2b2e5172ba1562ed733ecd9360f487859d0fc87e460013503e0e5f8dca77ffe8062065f3ed0bf734e4d938f7a051bb41115744c450265fd300baef822bdbc03f0777983bb04e5d7e19d6a63414eed37ad63864b902eca72880e72c878ad61869f1e9552b1b9f27807a70f67e696aea98170ecc6583f9f64d4c6c92e5ac7a68fe814c1a565176277136ad75c4d16b61d2826f034f016d187fcd38ae405724383c82e1ab1904e12316ff8a8ece18d6681ce7385d61f25c4cc9f4afb8545a3692b5a60aaaaef2f2c4b0c6a66c47f5557f8842a33a0c479e1c893911875629ef1632505d5540b081a36c9076b229b9dd58
def S37 : Nat := 0x4ac67dbf
def N37 : Nat := N38 * S37 + 0x19809f7f120beb285d428fdfaac0ecea21d774d547ebc4ae0390c69fcb4c96bc44610a6a3b1475a74503289310fe1cbe8c269ac0f4240b4643ffd7fb10fed19835e46e4dce824c9f3cac8318969bbce15a75bf7be20f029ff3e7e16a93e0a712028660fb5e8cf3909462d3efafce176c750aea1439a379ab0e1a4160d4279166756ee7924c1c10114b7cbbdc4beea20e6c6c370651ad92deb48063671e1037617377760cbe1df9e18bcf1049f0f9935715aeb0ade164e4d38628640675e71f9c45ec4e36a28284e0ca23f4573d1057c03bd24e80c5713264fb6f5dbd9e7165beaef857668cd9201e60836428699f81cefdf4db6954d0f4b3ee346cf542a90a1f9ad639ec00d218c17dc663e2aa5fae73f99605be47d95ee008b37100e2fd60ec1b17a0eca77715020020dedbab25fd9f3620d3f1968db070d4b544913ba61d773e46709cf4bf439740a85dfc06bfbda962a96bd31a32f15f55f652335e3102642c164c40d255056837e37bc98c31d0b446be28b8f80c683985c8a35db58a89a18e32ab8ec948d89dcf171470104c6222dcf3f3304ec2d0495adcd81a78
def B37 : Nat := 0x49b369a2adf86468d2f842c32f4ebc2b69e322b96d0c4e2bfd883a98169b3436f70dd631bd25111968e6451a22abd8a5d513c13731159ebaa663189281ab47dda097267f7120ef8f382900da71b082a14a721063e183bc05204bbc00329af027583672ea1a074940f2cbd2e0bb945a16538f8bb40769cdeeb43c1038f4fb00146a9f302be77faae1821dd742a4068f19d17e51ab25a792745a7147442b998540252767459de09a3b914ea8143793dea40b57065dde2c2b3225d655cd9f4db3bd6234bcf02f5e1d510e8501ace4a7b5f0e5f151e501db0d4565e7ec633a698e1061dc006d4cf72cb07ba846d1996a21c1196644325707bf3392b3747f42cc2b9d5b7bdf29eda92ad52de80f7131b330d8c349645f714d6e36a335a6c65ab2662405d33780e2042767e169f2363234b93eb7dc83df14916b1a682ab56de8e6f554c3c49b994548d77b606369ff382691e080437f3852fe6096d24799a4d247b260ef01722f5880543a1f8ae7f322caa4e294b90444dc7a8dcd2123913d920170e8e56dbdf1b4299adbb61419b9d7d4f28e346b750ed41171fe07655991af046ae6ec25701ea4c8c0d6ae7cab40b9a2915006f4440e01534e617ebdee4707f763f132258681b60d10761630405c513314e311883bd1008e5cf4eea04053053127784039cab4d77d1f6ca817a9b598e6db49c141e48f899e174b8f32e475965774fc1b8dad8bfc5956c53e45c72d5896326789277a5df5c538c4b9b718c91a7f8efab817bdecb21cbd959f9deef7698299b3442a7df5c91c204b880634eb1e3d3fdeddcef4e6dab701947f3a4cca7c7356fe4a9ca7dc589593e2438f605088e4d8652469b33f70e7141909ac72249c4152821373166b48cd7364b996b7cd7164129dd6f611174f17735d819cb354da254add2a45fe9a9003a57263c1c39bc7f48d08954b579769b2227be15a535a046df3adaef8899f807ff912c03f2cd25ae1cb6133c79f280161cbdd65fe25afb9e0c853a4faa722c17d1a1b14ae588f82befc9b43854b78bb7e7295b7f6aa7dc45ce2cd55db426918d740d3fff9e878a8a04254ba4a05e16173642bbc92a0c98dd69e40756f7249015629bcbd4e208ad48be61347c6dbb7a116890ba27f2c0d927d6249e617168c87483b298
def S36 : Nat := 0x52ded5
def N36 : Nat := N37 * S36 + 0x3456d6a4005be3f2f649d47310049c873aa3b459e0bdd7d2f7fc7c207149105c9a27f81936fc181848aa9fbcda9ed4a1928e22cee35109defc0d51cbff4898094420bc711c5ef8da16b0152331e4088ab1920876456c183a6ca2935626db5e99abb3c8d1df9320ba5ba05ebded62ebf1bd8371af026bc5080dfc73bc3e23e73167eb868292f9af7cf634c677fb5ddb5b68e8e948faef0d2c81bf4d1fd39c2fc395be187b5fb8dd3a7b65287bdd4480b96c055b79ca4d60f697b77506207e5ca9cace35a0739654b6f14cc5802042dcfd7f9f89787dff5711e04f116d8643bf6eed99194d7756d8b81f245b5dec1c39c6e029db39affdd08c6646b285c72ba4da4e819816c95e920150e3489ef1377368bae4fd2de433e7b90d90b96bac2f2b871a47e74c208bc2b8f1f7d3fc8bc0135933a3e8c08283399b51040c35123628aa9958a066b4ae81454f8f9f831f493987000e13f7d07f81dd26b30141a291b870569a2bd093d350522e74430939f5f7a11debe7a3261223246d7b18a43663e20f1a352d3648d6408f2488ada4ec50b24cc459c5852f2bdcc0a635439bceae
def B36 : Nat := 0xe7663939be718d8f72169392daf8cdfaf7f76eadfd1fb5aae0689bfcab02beea94edf43f3b56cf43717fe2e5f708ec320e8334a1cf19f34e47dc619517ca6039c2667b8b3cf2c204e42e3c0f3e9282345aa066e386132644351d675487f82930ee31b0828284c3eaaaa79383b6eac2ccf701679e1fb7c495c714d78a2407a1e7e474054492f14ca3fe1ba7a08ae09c9d639dd0c34009d86bcf531cfed8fac77edf7794e8616c417ef1777a5653b0c27230af39554bd811f8d3299fc43258565853d84a4d031450df14533920acab70d27fd74de0a16c75dc24b45089647de3ab8cfc718c711389612d01ac1eacbc57194e540041a7aa7dfd8893bb01a8bc1258748c781309913b4586c3300bb12f773808b26ca12a2284466a20ae15fecbabd5a90cf6d11304e6846e2fca1275b18c1a214e17ec895fdc0b52148654eee72b8a0e0bc09c8221e45873f9ac685afa0d9cc1c5e531ed88df88cc92c6f43fd43930b2dbca04eecf61214bf406801a5040e9bace3dfde2214dc963969d2a53ea09fda350eb0d22f1fb632237aae88a7b73d85158347803316f8b11ec487c93425e93e5edb6a3299a834e31068b6f2d57436846c8fbbcc537638dfe545017d6e53dd29b68897f1e48e8842cbdd7990a78bd05239e3bb2dc766db1080b5dccb93a5c122cd8381fd2baac3d47626b69f9259299e427717790c8735cd05ba9ea31ccda00ba317a81e8c8391de6a13f4245f25ead40c857098bce0348e3ae8aa650cb83ae3352e173b60a7f0d100a5a483af503bf04b93ed49b4ad12896f1db04dc6d82f09b79ad1507342ad8733456b25eb5e41851da8b621186380d6beba3957df666004d9597a08de507ef7aa92b2302b4bdd85db70a9989a3876ef87a382dba92274b9f50960b82d4f8e31492442e3d303a4f80e8278e888edf359f7f352c80ec18fe36cc195646c996179396f9e465cc429d9b382b3041d13cab75272d4cb8d8c0da950bbd861d5c1a4bd9d055749fe443bee4acbe05355a9bc50524d13bb92f8834a1b30b54096c812c4ee7619bd4dc255549feacaa137f2810dd79a7c7b5eda85622dc11972aebf3fd6caf1d90fd17499134fa218b319392dd1e4bbe30f2e4a1045d2f64178ba0353d92e000497c6640ce2fd578b4a9f1b493cabbe8b
def S35 : Nat := 0x16dff0bdf6e36
def N35 : Nat := N36 * S35 + 0x10b2c93fa34c09b5500fa8bb86c93aef06f56510db08943fc40351ec21e32953605bb53958ff63bfe275daa79c8fa3460f3b45d6646067e9a063ef01b451d174358c98b74f223ef9f015f0539265e5d50e5a6f3d415e027dcbbda2703faaaf3e969b53b91062c3802ce11acdfaed551a58ce3f521500b398ab37e91804fbeebc4a49d2c325efcf1592212ab4f0acc704c1883e0af3017f97dca9c5304cabb90b466c702688af5e6a790e86fd3c93b3a8367370c4ac76fda394e57065f15ae9f2b868145217eeea364d87f3044181f57840d62b87560d2ad85bc012d77e653c47ed8cebba3213e4a5aef552660e875dd54e5e226fc77787ede968e20b334ba4ba27f80822edde0ddab72e9f0dcf4fa3b457ab80b7393f4b37ee95731bd2e4f6d6a4972e904f7f554798526b02976c52a6523c40a2c0b2e9586fb63b1a3d9a275f83feac13645717d9ede3673f5abfc472b9d676a85f8b8f367d8c63bd09664e34fdc98e1ee28cef62b1cb41dc0528c6eb1480e6fd1a49526f2fc4c923695ba7a5c4012b9309a9ffe043eabbc25d6f4d4d9ba17102f6b5aa734fc61d5ce782069f3b5
def B35 : Nat := 0x37bb88dd4ee0d8e4950c1da50d05141dd046d5bdf36c01d592f745e681cbe56ac451d694bd7a31a99d3d8c9b3ffce6de8d85cb3dbee9392905077d59e12b47827898ac66bf5e1e82e63c8376191eb231638e393320e2e047c160129ec998ce0925c9bef4ad6b30f173148f3ee2eaad27b851bbbf8ec9cec4dab8873f693cfc04225f733fc5e8d54a38326ca855898b387ae721cae852a17533d71f4392cd216d561ddd6ad7255f46ede4ff3bd3f13978a205a842d474ba408ec3b25ee9bd4d068b53e4ac5a1594360e334c5e2471b8138b4169ae573eaffc1f242e3d34cf4e6db2cecbe0add80e49acce06581b6bc9427ea49e8df342fb3eee8bd44913deee7618fd9d5869d031f40e533d68671fd41752bae46c768827ad709faec59443a173f05c657e020af284ada2992650be6ed3ffc067c3d02e02144411cb4bd9f59af46d9b1e05642c0c92b4877b86ad384e5dbcecaaaa7505c31ed91299a20fba78f7fe060c462e05aaf77df328f2bd8bd88d3618a4ae7e99e18dcbb5778b24b4359aeeeffc65e77a9f2705b5da736146f767047087e9e2e61df95e860eb7abc65ab6d765b288942a030b638373a0b5645406c032753034658f5a6cd0fd783ee558e4e94bd8503b1929b847a6d4c10facb921df6052bdac0683786b0ae34d1fd0eb32bbfe15510ee06c185a7c756b2f716bfd6407607b88c65a4d1eb669d30f1bb5cc79cb5e0a3d25b9d85563590487cd6dbba30e9c4194337f16452c0426fb550ec4960e30077225db9e6f8fe179ff24c735dc090611cc6039262bad70c6a405efd65ff957ccdf41f7c381c4bb58e66f4038cbca354d6e7a25d81f1c9cb02a782130c53005ff05101340890910837cd98153b785374f9be2d8e69fb521874e72fd1ce9bbc037e1d187fd38fc9452403d363f7a3ea067851c430775acf482d0d2c08f4c592d621f305f981180eb0edd594313fe601c9e34e19b46625e4d4fd8f32aea8ea16a8f272023d302fcc76db09a402140194a981baafa8092dc9c2354aefb5c9af4248fb81637924a83fcd4f77444ae33296f0549444e44684ed8dd5a39c575532013a2081f44a9cdb0d35d08bebc44209330d337ee34dba030069e515d9987ea19439b927b1869ed6a8155d326fa43056e262b765cfc51263a3ea802a6f161187e
def S34 : Nat := 0x3a7609639c4
def N34 : Nat := N35 * S34 + 0x1ed459245fbe1e29a765b2f4d3ccd0896886fd5d5430e7f66791acddc006a241e08aa6043e771da7acd1d5622367ecbf84670760ecec6362283f7e0358472ef87a80a70577addc86f90204441d665ea2bce006fc8c64259c6a9e6291f2b8a09dac866e0136ba7278e027658fde1af89a0eb5fe0934efa854fc30540e6a68528e40abeebc61e11bb571eeace78402291f1ea8e6491a91d542b7103a2f1b9e4a248c61aa8934b05ef2f162150961633c84f7ef59b49c7e1dea6360c08118c687edfabc0aeaf191f5ac1fb125d7d0ca53414f023363711a3df2b54702b5a1994219d378ad73ef8e8a94a5964e7794ce2b6811efcff7c9666c1ae1e4c94e57cf2f9c380be480c7345d1391d63907e8f1c9694294536eaaa1eb5cdb499614b3062e8292e664ca2de2414c8b54ded4daa7115cc0067d42f841c1aa73d3113f309ed8d58a20c14e471d63fe2cd413fa973a0984d1108e7b2f67a551e6de481de895c4f54e85a342a74c96469ece39c1a85b452491c2002cdc63de5d19361a9920d80bb289fbc88d1d5b26a23858de833770f1cc13ad8d21b1e54888d079a7ed3ccb619e9d352763
def B34 : Nat := 0x5566cdc2eadea72c5285151ef2139fabddbfeb9014651f23928ddd6bc3f52f2622bdefbbf5719d60d6a279bed755504d3af9be7ae59549761ce4bdfcdad0a612b00e3874001b5abccd7bf44d79f95da5a82a418718937ffad622d530b72c3aaabb820ed9519cb82cc31a3eb3dfe19bfd89dc03a49a192be11240ce574e6dabf3e203879f5ae8f59193c02e4b843c85ff9a3e0270b0d56261738c5a0b2657f8212d2fb7520875002ddc36946e4f44443b8f67d39780236716a03bc9073c1ec59f0c28583b138a5e799c7badf0520f1f7d1294d0fc228c2612e8d6852a6cd2fda0daf6cc965dfc0a9af529cebee36149f181a307b73ed45c99809b3e49bf7efc42b0a4dbf24b369bce0cd67db55806403a99aa180c019558c5b92000ca04997e79e716bc7916274c1ac4b2eb7812ba53e6612bfa1d5ae2f5fbeb1665b29727a71382c008c70d4332a5c7e8ae8a5883fe52ed1cefa0a7ec7a0504751a92f5b6e6332a5d2c6448c414a924bb11b210d25e7d91f2affd38ea2a94ec7d693ff73145766d9cfabed0ee1f9da5ff0a0b909f89b89477f5e6122b7bc1181a669e6c075c24313437ae4bd20f998324425285a3328fe7ff082c51cff31c2b64fc776004038a58bcdca19747892912f828d121f1ad4667811a2f202a3e08361a72cc1a5b48752e1fc87aa8902f9f3d13e298867c4e5d053fc968892e5db8c91092d06b9c756a53cf70584386c73cf809f64a7ea94c255ad4000dfd7bfe81295e4de832d2452ae13c13f2d9a34a8f20649a612f4fe66b7e097c68be0ea3a53d9b34924c8c00e5801ea4e66e87edb3177c7adfc65cef00757d06bcbe7701fff68188fa01eae84a0cdc9107e4a2e25bbe9ea42f1fcda7391a2917d64cc18feb6a6755cb640875b2e5f48c4ee638b5b501f18e3829965f2cc39b00cc81f25c4257065f9bc2f5c050134076ad6fa56e27fb912b1fe9c0b5aa8414b624c614b11b51424102e0c91fb3ebef186ebd09bcd9cb66bf9820bf935cf73674f723bdd76cdb321c2f94688833512272116bcbecf368819af9a1b7b663acb131749496dab60cd29330cb271a5f9321ed27765ec8143f2d2860fe6b7effa27ab0f0c2846b268d4966276eb1f07e325f71b9f43644909eb883808db76cff42c6798f00bbb8320228639e72664f966ad92c75444ce9
def S33 : Nat := 0x3fe86ac0f9cec8854
def N33 : Nat := N34 * S33 - 0x455a09df331b39d535546883930242565d1b21db8e2f511fb428116b8056b860540b5886dbd2611405dbe00b16eb2020fb4d6cd4aec28e00b765cfcb94e242b803a703754c48ee1212fe6672566ed87627856731117cbe1eb53d7441e767b67b80a7052cad3026699dca249d9d02d3068690cb1473b7ea46fa2f622047648f2268c7f4a972440da4785e474720cdfc52a01e1f6614693383f68b4065efeed01f860fd87b9629a652aa7e76cb8b677dcc41a06d0ff4dd7626b7373d6a2b8ae0e7a4d20c82d5e5a8d26df35ea84493033748877f4ffb3591bf655b33ac9e8f17cc5676a40da72f136403fd9fcd3f676eb01557f23c5592524d753c72f095be9aff8fe51370b446794e7bd8090e14415151f29c88686da3a99e32637007450cbcd550e7fd9c55219b8ba52598e5dec87d508d91e730f8a4fb6d4f25bb94fe4f8d1bcd0f8e7e48642b3258d07c5882db8f02e45b7d8e2ed4b8553c7fada4c4e44cac414f52cb23db854f8deb6c5d025c4d80ae8b0fb7280f1ead7d0cf82cf761a2d58c4e2966f7450d5b63183857dc2eafe4c39528eff209d78e6a0c1fd79b7660f1f27e56ef57d0a42f
def B33 : Nat := 0x13434198b2c9cda4078be5700eea780dad01a2453f72565b73646a0d940785944144f08e04aef6c0cdb53d20ac35d0e17b09d6880bb5d106194afc230f6fee20a994ba082bdafbfa090cf8cad85fdd5abf34d77fd1a8eb2e6c19b8a62e32cdf9746e4f81fc1827392c30d68d66c3f7bb405462e2f0cb251b34f528fcf4aedffc35f633c644af37f9ee3effce93149734a09c70f788960db69d77492135bfff8aaab414a6486227708cf6cb8b878a21fed1dd6eca34374ff99da714353f178f6ce14c8dd1e8b61fdb53d7b336920ed1cfac9f79495a37bc719385a6914d53ec079b4ee9257e4821cfb2280a9645a247bc196c8fe617d4da84f16046a0d681622edd24e5d8cda2e335b106499d4fae9e5de7ec4333540eda0f26689220e095b3631e392db54da4d9bdbbfe65564639772926d8d7046b67cfddd7b07621ee0b4900ff39056c0812c9ea03bc68da437fe9f08b79dbc846f20c2313fdb85221735b195d529be7f041c42b78afa5f68e979c3e0b894272957e38a316dc0a66df39b5c18635c051f545f7ec296cfda66246aaa8bb75d6642d497527457741e18dc943e0dafe0928b9ec04af4c8ec8a9c9a8d5def04583d02f42b0c85759eb2398930cf5957448e4339e32b9470126abad54a292003d92c8767161d4f3d80ea900ac50e83dec1927c9a0ab672e467be6ba2490ee7f8cff2c143003e6ac09326d5a66297e329e2506a9edac54c023b64909d41fef791aee5ece1b7018a84746c69cfaa93d5e191c79621d040f3a212244998a8fa6be0226ff79e96418b8ce8b5b545b47d73eb6d1369031afd0077d574fccdaf37ac6c3e2c5c407b9ebeeb121efb98da75cad29fa3423d5fcaa468c44c49e8a1bd654ea8e6216281bc61bbb9b49bcd3ca3c62ff0767d4750127da6e1fc0dc3370a92191a1746908f0fc17e76f7ca484a0e6dc9f6fcd4902334860f9c3d4dcf4bd56a63b1e33ea670029dcf29f94169826053f53b72222bca109bff6429d209e415e9d38961322e3a47e103dbacd430870543a4b849c60be7292e43287bbdde4b6fde7064922e08fad640496a11ebc01738a1ef3e7d564a266265a88a2faed99181c967f6f518a66980eb87fa8111908c60b438cd9b8443eff22ac8948566a374c82df40132f629397b112bcc4a20c44da8ad587ec9fa8f61aea2df99a6b9733f11
def S32 : Nat := 0x3d8288f60c5
def N32 : Nat := N33 * S32 - 0x43d7f3c8770a2f131a6181eeb35878f353d5e9a2596a94f274fcd5c43da2758b7c093ff00780715229aecb43cba0dfbec61d0f71baf41fdbd0ab88137492dbfd49b9d44e511bbfbecb508bc7a4e5c983384286bf150c404976bbb3d54bbd503d1e74edb52521561bca42a1994c11acba3050346a6d2ce1fab1c5842866800f9e8e0dbe9711cd77bb175effb7b024b15655f9846fb2885a184fd38d25ddbe32d701b0e050e2abb0c18c0d4e73e8c1668f38e03d94ae76aab005134f40b844ee0c6c23df7dc663475e6f84fd18bec0e46c7fc9a803b1b191aef56fe2e6b8a5efc459dcbd5007da9dd8efb94918b221234e7d175f214bd5d2bade32c52478fb12455e65a65c290cefa5e200e9b644b53f9e6850877d0927d944268d3ece2d1194c7de4380e27c4ca543d7b6f79569957e17f2feb04d5c57f50073b4a180159e621b5cb9b4afdd1949239ac88f90efa1c48159e0ce65f6542cf067b14810a475b6e3c26c6952f97d531a3fd2c019fee801a13a199f7fe26757c91a21771b4e6c4ffdfc7b2321190ddd24a5fa2b621cd3668e3566fb8a613f5192338d077b570d3ef23a52f794e709d7d5173b4
def B32 : Nat := 0x14159edeccd8c40b7371278b48bdc65ad8484c5db27d95f614c1c182704d85086e49bb5c1fcf1773437ef7f13ae1f7d9fb5814d1ee32a672c4a711ef013091241a530498c3a9253ab4000f980c6f0eccac617718e27349e1ec8347c517903acd8b1780c4c5811f4f09483c21ac132c656953eaf94b3638c2d031fff081d30975a48cadc5fe7f835965ddae1abf039f375165e5e0d770e1ca33199f817cfef86feb82a723e4c892fe3aa2604565174d29603537cff9ccf62449fdd6dd99dfd459d93881db9de530da9045512a0dae653b4abfd3b48db683fad194f848f355d8025353cdb34882e36d25590f31c9b28a270a4cd76c9dc50a00395930513e62751fbb32b5fd8019fbd068fbd20e6bbc43209af903a444f63e61a0775410280cd08a6013c182a84455b6d100f9e6b286a9404ff3fde4d33e80f3c2a89723bfdea196dd464918fe50786b403b4102a8b8b3b3f9d783195cf1bc7ac14168c30dae6e0a8f84663a346d40339d347a7034601d338b903408dc209fc2ecfc8402135fa3116e5123c373bdf8e3c08e3b6dcc486e36e8f6aff95e4379e8beab4b1816427bb030aa93614c6ffb8d844ba59683bc2f8e540e3cda05d1487a1eedc0266aff621f3b86e34121230e6ba9d97ee9b18da66cba00cb87e03574778af964e5042d137f5ada3f3ffeb4a05fbd8a6b1223d3b9753c7bb4f98bebbd5680f9a5770a15ccdf9b7c9d8e724e69ffe8d363f715bf02247464159c14eae6fc92bc6348917113e04d73b4bbdbe6225f9a42faa9459f65f8082af9a7158022af9e433edbacd34f234b9285aa33c3a8be602912f45b7bad3e384a18fa2e38fea4936f28be6f43277af54c0ba60241518ec48361aa6bc9d4aa2f4fabdd4100dc942a649e72e15538ae4f8c2e2361ae6734e0ab5568bbf9899718b8420e772aa624752dc33aab10cd3f3f83dd3dc33f5f97d320c8fd4dd638133d722f673bfb5abe6de1210153e7547271cb56d74213d5058e46abbc488ee10fc3e42b2128a2702637d12d7360b30f6b3a2ee0e16d89e4803b0e052c83eeee55fcb701110b23b2c588910f09ec74e43ae47412aa0df2e62a6cbe1c836fdb99f6b621d18a0775db629b6bcc96c49525d9822de16743120636fc66fd3c744fb349d95dc5df1f7ac36fd69f13aa919a605087f84f6f4b5b4f06e94eaf4ba68efa283356366b6
def S31 : Nat := 0x106308664
def N31 : Nat := N32 * S31 + 0x64d9eff265bab31a27967ff3004f0f634b2e835f42d6fa8bdb639a922ad039f6cbf3196342ca80169545fef5ded01b3353c96118dad3c1a6b01eb183ece0ccb4c2182ad1ac88eead6ce382dfe53956f0cda1c3847f96a52f3e00543e142031c56fe2ccb32dca01aadacef3e2e4a8b02ba2bb3c8d3143b2809cd481d111801738fd13cfebb0efc57eb6142ce850b07a4547ad458bafb863af5ea41ca7341bb47007ee48aa4a53ab9755faa2a0f01fac82165af2a70b93f7d33eb45e98008d7938fca6e5ae82b9dbc44834d4f02b6abc5807470e43694e9e13103943c7ff48937304c0b892be10249acbed2fb38e6798b6ee4a1bf6c992de23cf258f7aa126891f1ff705d22a8ba126da53f4fac4a674235b6f7d67abb6e260cdc357b9cb88963ca26165fdccd0ea410d651d86b26b6feef252112b990fcb0edd82effbcd3040b460b481c9f43a12109814d0fd836b7296857fd4f2ef7f99b6dec41fd737cdc5cb222fbe72ff1e3e07e8518a43275c6f264695dae96e17e09a4ad4b909c5ad6e641207a83d6261d502133b1f4082446fd693ba4c324c23b52e7550dfb2493a0b32565f9661129f89ec6a2c3a88f
def B31 : Nat := 0xd4949c5afd2d472f288c9983446120dffddbfa226f4631c49cdf3f72363808a5c359a128262367e9bfce5a67e096dd39781c664ae5c613073b855e27c6ad93a3d30d39df5ba0b65029710f372a33522feaf65038ba0019563bfef2b09972b25c65ce60e6d77882bbb04660a9aa4db5fb64bf877df024ba3741dcd52c8c84803fde1e3d2b70ff30cde96224ab73a8fe36767ab2b7509e89fee5ba407584ceb33f2fdd89ce5b47a3e100156ee7cb97158144872b9d935e3fa887351fc1a3cab479c1d497f08c1f284ad412b37ce7fd8b519959450b1a4eefa352a796f4d087b73093c2c4224ba8a05fdf47d3ab35050f6524b40e446bbfec7bb6373a4bc477c86a504fd98bb14e1d8321f127746f59c71b4c8c8a27bbcaba78f0e44a229a3729e7598898a065211570415162af733d2851d45ffed12135a3d0f7441e6dd90fb6197023368d8046f161714e4f9d34bd4cd6d42214f0421d69d13bf58905b6ad61c18bae538e1bdb560f999c0747a78ef38c28757a3fe04a610da2fa71390727bdbcbded73674747704af46273d9992674d107de5644fbbe76c3728bb5dcf32f050c16c146b4c0ab6d715a667d27edb0bd7aba2eff56da0e54f4b4324af357f1419307a6b7ca9065a8557926fd0b13ad2ce32df46c99cd6ddf33159d8c00c09c2ad9edf2d314fbe2d26e53b61eedc959763640979289ae64d8826c1c5839afe86b46d505d1ff0798af894f1b38366b9f8fdbb811244d384276af47cca6fec1fdf22345dad7be15316c2fed220d6497d26299c062ecb2be8646b98df3ebf1c4c4ae25bcd776358273d8709686e0b6a488733a464c68267381e5f7be6e68ce43a5af611d01541d213bf5595da3ba48b18764b740936d863ac2e5e7d5b808a66f682ea626b859a8cd6ca205fee342f2ca8e7fceea4d802170f29b5edfc49633e37b5aece992e8e1db323332295712146e3ab0d7be64259896627b9756c86f949bd827d94f0cca0a0e0cb90d49d9fc4e8657af3c3f8fbbe49ad23ea481ef34f5f429bd1d86c81660ee4146ba6af26774477b2f726af7a7711f68a8ec3df4a607112278048025e7bfc34ef4df3cc23e9dfa393762382dafc4e6aa8000672fd0804e9fedfe0eb244ee1f6fc44a042af548f57b42ae3462abd21de27c744f150ca61fb7da0446990cfa78c5e7d43408ceea86a054eccd480cb92b70d8dd6
def N30 : Nat := N31 * 0x5ca30b2ecc + 0x49eae57e829438a0d080e5ace847ce40489911ddf9c384f1e22eeb6eb11ff8a69fa802b05d8aeb6dd592d989b02fab056e045223bb1694bf1172ec0390d82c6a83a29e6b3ef407cc18cae9544ad4e6a763d9b118358e9d4d277ec99e43c925e36a140de559570e31eabcdf362060f6fbb42f870eda01fd8eb74c20a84f3e360f940bf62501c13515e1cb1220949731e0246aecf09fc932e40d410c3f527bd6e91b2f7c57330f0ab6c205a228e984c52c22b8e311cde44f3941fc119f19e71a6a54c3461f98c9f8dc9af11cdc72b09cd9544fa1894bc3965e6533c033aa476031dbc3a71619e230d1a59fadcf70219011fb4af658d0536311893da7e7e99193191fc1ab779c0a2bcc62de7978d91276467abc381f06f4ea7fd83f67ae82e43ba7a2a254d53a99ad5a3cfd062f333e422eaa53895532ee5350c8a1e8bfc97b9fd75f4cc9b42de35bf82a5cd92902333af64c6ca18e854deb58627b5a1b8637600096e99b90f630f18f5d781f7f909a1c73edcba8aa577926a7e47abdc3a9d56b23aba3bef2ed594d930ba6259e14b98b241a3f8ef756ccf1c120e0d31714612264a294dc292c703f3401bd2a156bf085
def A30 : Nat := 0x1caae866b6c0d5bbd50b8c8e0818610b235c76f629b8cf4a97ade72314cc66eba626a8bc4aa2f4d3f7ba6b0a710b75e54b422c91c23f5b4685e7c5e9ec5ec13a32fb160478d24456acd142715705f52653f135b279798bc4c2276434ff81af5124504d32c158b5d26d3129360c58335279d6cc3790a25351e000287749f34b8c165ae73d3d63720873c16710325ed44defa45f733164725115f3211fab3d0bb7f52f9198c0146197fbeb9515aabf6b9cdc6ce14c02945e266c847473425f9b9e21d0a50b4e79bc763ad390522ff1a456faf371e422435af4929f416b1d9f365c66cfdd8206f9a74191f49ac624d0efc7458643c7068a706a354357566cea2addc0cd9c0ecc452de8637286344895d2d0ee519686ac18b66db8083206e962b14cba0c58eabfcf05e8be0696df2a5f7307444a4a9a3eb8ec00751032d19bf34682117dd59e1fac27dd6f050f9c62fe6508ca8cd42e20fe23a911f4a3166ed1fb87e416074f496513a8569ecd2e937f4f22fca6660c3031e7ebb563bc1e91d14c0c13177bda1a717447c3e391835cda1e9421eaf71530e6ee5f970124c40f7d6a3f6576d9471eace3821951446f693bbc7c81af38785bf734cc6637f2c5986e3a3a8aac1eeb3a1ba5fbe3e2ba37cb4b7f2714291207142cae148ad133baf75a524b98109150b5d2d53cee3dde9a8de5ac464fcef10e61de7527e43826336a7dea94d911ac6650dd2043908a9a0fa6ff8d542de004b467d8b53d0dede06c817e56710fbe60750044f08b6276e9350e8a8b0fc8712db5e46abe7aeb9ee346b31db5f2ed4f04484ce862a04ec221ca5adb5529d2be77a5ba86d0038de4ed72f71dc7f8435e7be742155f4f776733f11cc60eb5a5e471966521ad24ccfff9d8cf50fe725ca1cd6542479ee599ea92ca442d6d4df27fe4c673e397f53446311f750a37728d154b00cfd427a5240350d953dcfce853b77414d1a9b7bdd539fd77772944a8d96ebcdc183d4854d65e53f0084dd3ca30c613c67b2568cb21320d087f7808f974a9f80ce250d3a4daef2bd1298e4854272878ef4f53ca8a9a796fb705d4862a5357262beffd96ea478803d2d022d15ad1482bd6f04ee3880d2efc0c97a8b486ef0abdec0c8e2e6aaab654921577878588f614fd4919e9a1394e36f2141839d64ccf48197ccb60c1bea4a1877f031bb71b66a5a378e0fb2bf7fbb45e209
def Y30 : Nat := 0x15f8bceef0d4c102c1a1ac82363a787882e6e813ce70adb6be77f789898786b06d01808d04590601771754019345b876f9800e111985fb8686f6f7e02ca454eb9e1c5b8ab24902588c31adf726940d9e02c56df99e6cf4b5e995006706bee81d278a934cc8a3090dfff51309bb7ba5d241af07292814bc32397f1538b452955362a6bd5cc9dc4dc96163d41b3d66f1ba3df87284f3dbe0ffa020e75e91467bff1196000de358c76ea3bce0d8d9342d3fe3e34f22debe867b180734d98f7833d155653e63de72288cac458e1f8682252b560cbc441ec6b8c8e367bcf53a2a26adac9ae5495c17c4ca2fc1570480b7167c7c8706bcfbdc9dcb279e8c1f547560a6663e3fc0f1ae4ff01bdd8723013ab43a88d6770b2be30b2504d0467637e779ce3ad19a473c1e69814d8aa9795916bb23301e1d9d9a06164265f653a2790882d2e958a7a05314de8fb81f24b7ea3cd943f7b97c017335c0d14339aa393c68d62af0c08d0d743b1dc6382c2e12bc90eaebc1b7e4bdac76f18752d36dac996650dd5cfb21a4537956479ab2d52d0ecafb843f375d4fa5437c45a7598ce896b8c0635fbcf1e40a60fe7c91a7df025e73f3374883c1eeae71b79fef5b42025ef27e19aeadef5d8616e4e3c7b5b6c55d7bc5dedd038509d8c7385258c2e6538dfc85b87494d1f39f8e3ebfd0c1add4f6b7f31efb404f6dc433324feb2cca9f4dd341eca8f7aa970e4959dab9556c651dc30e0d38a270c9fc7ee9b45a308525d2c716660c1320e26f1e6c487f623dae08d49e455185eb9c67db97a67de1d3285876822de9462f493caba8427d40146a03e13209acd19ee717e4453d9882e4f6e5064ef110797b0775303de127dd3438fc16115038b1aa584d7dc1b854ecb55b2afb634ee81ed8f5bbf01816e78320c0b601198a5e9ad0a4d37ab8dd6ba4a814a977d6d42df146191a1ef4d83bc62074cf5154d70a62fcfde360ab26c0a069962a79c149472c324e661a0139df4aeb0177837221280109ccbf7699bdfdf5d0b4ccb73486c336eb1dbc0db5e75e410aa0aba8c10f555a40826cd1399c43d753f553ec5772f944a5171284d1bfe2ce5e702de38b329883f93764905a9e3d2244c1338e61e6e0741ecc1220cccc5f10ac34f0457093405a36eca48411cc897d09445092e991ccf59b9d7b2d959c02f17786b3f0a44b0ddfe5b62b1ef8d04531c3bb0e2
def S29 : Nat := 0x44dca8cc8a49
def N29 : Nat := N30 * S29 + 0x85d4b2a3e6cc11d63925faf71cbed632bd5f825f08ae0689a66a4f6884cd7d0e9cc660e83477a2882ab874927f625d325be46ab80f33aece52a6b324f7e45a27d392956f9a9df546f3c76c6a83e86db2d9e8fd055c85983851c5491198991346889ca8463a2f7323a607387fd99e1bcb17ef817e62462f07e08c9df0c544fab9129a74c0f254df05cfe7647731cd391da30a4ff882ff95bde328aff8a353ebe847abd676bbe73b47f910f1ace3a3eabcbbb0f9684bae098250a42328b0eded4b875a311c514b38a03ee74b337f149b2133ac47d15a7b19f6d745d09b7cb5ca3d40a9346b5a24e09ea66c15208f6f07b0a1475b98c484a03fe02c928b27654147b8cb714ce28a6f4cfa3b5d0632543bf8f0add046330f61a6ece6b1719085783e1dda114b7b342a71530d2b34ae2397d49fd79e3aa6ad0a9611b0e846c8e23429c9ccc1cc82514923e34686a91d2e19ef47faa0f7ac936e1675b17d38786ca38b86f86db7e006bb1dc584d940fd7948cd2109accb75ecf1726aea58d0ce9e65b23117069ce6ffea2893b8601c7f00d88426758b05f0bedb3c8791c1dea7fd1469b875e22b7b312e12c750006b62c370be852
def B29 : Nat := 0x5e0436df295b90b80b4d6918d5ae32f0e7937eaa34d0008c28e4587748fbffe1c2e910edd3007037e095dc1bbb97378f66c309ad3f4a02da367f6fe95a5b70c9aef2faafdbbc888681548829b0e3eb9263e62013cc35de9974e318f4625c719db01f9c6161c5902d1782a03c67ff06b20ad0bf148b3e676cac23a70e52e8d10e340ec2973d25e6af61f454a057c5930c2f06ff452efe20eb17c7dc380877b80410dd5aafe4752903593db974db07981894c8fb426cfa4973dece05981bb94ee6d3674357d82873f5ca8fc0292e2365084d533c352af36fd9e3f37b21400f7922384fd02ad17803607853c520f2100ee34702f561eaa670e92ae8856cf99b40e7eaa2ca382a526eaa85bd1eec7052e6992a78c5325f40eddf6833cbc908753c9ba9a2d7884844efd6525604eabc83aadee6dd21c057a984d224bee58344d3508364dfc4a01d2c67ebe1c11e4de523a07b92bb29e24ed4fde623e4eb705d16bf076d861c5a73610d831aa2a7b122444d90e30b1e24fda95891e4f8d895a0bcb0910e8cdf0d83f2357573e40adb8908f476fbfd88210f1dc439498ef5d8f37aea87ed4b0d4696f5ce368e9e5293a7b6068e3d23d996d54f7bc75ef9fcd62567dda2978ed2f0f15001a7c859457c0067bd225a0d20e8bce187916982f7e83a20b20655d4dd316e7cf775399aa9826e34e6301836fcfb66893823b5737c7771ed4a1a25b37e611058eff4d77e8917eb7afe7e99e3be9922fa4dccb7ad844345e7c57bbdf5c65fd1e6959806e1c3a21e25d3eaa42b26dbb97abcd037a2c9e47826629f57bd5fe1d5f71a0a24fa0a9711baad1c4b77d43d6a15c41d3da34976c815928abd877200d855c282d9b47e6fc12b996f3da0d90447b877536d9bdea0e4e6375fb9465b698de3e568c802a9786accccad3e4a674f6b3d5e796a306b759c8076f5c72c08a9600d77501dbe3e33b9f4a5eb0440c92f4870c338780d980b11fc50b989b899702e979daf27145b375ec79058b34ad844d7f27601f7c3a241536ceb41ebac08fb16ddf119b1c4910be6ff228ae56eb9084cac9d6abc9a1c672c51da4489239526a7318f379d71ee8ac5de51bafdba602d5fb8aee5f5dfba08467bf35745b67a9a0adac325d986f0eac6ed066d08a0bfee4856e2d09187c24cabeba675675485041dace340f6a5f1db932e695af38b58e97084fa39790cd46052d2a24ed7fb6f
def S28 : Nat := 0x10c24e1
def N28 : Nat := N29 * S28 + 0x2bbcf2db5cecedbfa8a0be16e97f57416e579ea9962b4e75ca386df2a0c3f844757d5861b37d3c45f72f1bfb4a5aa83cd727fd98342b10e0ca2f8432d536b03569e738be7f4571a03772d59704a18a62efcaeef99ff2bafa466ee54b291faae9ee550a3b9e17cb2c7a202023a95c81c90ae4e3b35a1c821c82371893b8a1f0b221bafb4de9b82465649e0a08af7a111262caa4e74dd937a4d944c7da1336d46feb36e4adaa97b8d0ad72abed753be1a708abc81414d17346b85d6bad51549a33abc87bebf591f67789f4c0df86d3eecb5a9b4c8087a6b2d70f17c5eedf91a9c5c9415843e0403184f6e828f706f21ad20023cc120f26ab107a3d202678dea171fb9398c510e4011851b72e2b54d31bdd32993d26551c1b7581ef43b0c24683f7adb985c538337aba5dde8205a28ce9999835899b03734368e0b1b98a1a86a6dc0eeae04c00c9d058d29393ccb05e18c45c39d262ab8352d9c9b9cca6e751145af9e507791cc0b45b1090c99601fda4b1ca2810c49f9b2f2f63cbfb4a61bfe745b0c66d8777bb2e82af536b0935f181bb6a2d7283258155949d812ab544c8286863a22a8a36b80c80e0dcb63ff69062ae29ff1c0
def B28 : Nat := 0x135d639a729824e933629aebd98c6228300865db6d3ae6d8c79775fd6b01997686249a47b748c564a705350676680d18c6e5cbe22d731241867097dcb27b0436161024e67feb5fc06f216eb0a056347784f397280a94c47f7fbb89ed873f2908127d18cbba26a932b761e325ed8a51d8a64a151e3332e791243c13b0a89c438620f8777c5315e377cdc84dd079e1d03a9164e81c5ae7510db212d853df95b93146e2769afaa297a319c33df2eee676f7307d63e0d34e40bd5a78fff4ed6d1074c5c6896964900a5b7117e186f73f70ce044b80a073af3d73e1158a9d8bf2f7a62e0f59927ddc58951d9466e092c6619ae37f622f61db5b066483146bca26009b49fff789ab298c171f642a9f49cc0d8eb942c9f2c5fe3c4d22432b52972303751fdc9283e80a42f7ff51c183d8a59299e1e241c64928c898da9493e762fdfb675c34ae9d56341c689cbc331a28bbd985b912d1dc54c3b8aabf160ab74eeb7b1ab97ec9abd04e1f134c4beefb4bfeb050d849323bea378be64cb7df8471f1655a68ec1f43fafaded7be210d36d31402c041fc84c0c505ecf7dceac2da9e83049c5106603c0e5f54c405171aeaca38f09fbd95390131b660c1c288b4dd2307c37b97ca2d6e36d7d3006f489c772a5fce44ffe655d72711381edfdd1520edcd94bf666e7126e05fb247342c8b53ac9eb339a8ca89d36bce026fe804cb0fad389fe4e1b56cf754ee9ddee42f9380555af4f7233df94128e47e0731683ca3828ca2134a5b8634a68c98c8cf75e7aaa1eee4abfb81eea6ebae37095382c2d5a8b8645a82960ae138d50ca78a453152c9fbda3bc968be372a64a9fa75f4aa6d5e0334fdcd0fa97d9c1e4fa0795d3802c7fe70d6d9f2a119b51ec78e0da0dd5bde70e05dd0c70c6c35b302aeb891a8f0c7ff87b73877b2d3f1ddb6ece9e2786833d43ac4bffb302a773cef654b99f86747ae848d34fc8c6ee974b85dcf0787582cc46f0e9f2b6730a21350d18b6ae78f567eef453e645864d460d754ca259c105bb2a5431d161392dfdaa482d2c5cda894289a1184a59a3e303aaf2bbb399325e2c698f7834f24b04976b38c41734c89c680c5f358f0d4252e237d0575fb63005b874aeb6287dbd14f6038d2bfda06f62d45847dca04df95f4e15fdb3340748bdd097ff67e4803aea575bd5fc20a035fb8611542cd88430348dd52a8ef73780685824055aa0d633c828a4
def N27 : Nat := N28 * 0x1480981b + 0xc886cbfb5a60f618d3fa6220a8ffe770fcf208589ff54b796c8a6b567c599b4e7b7f7185f81a8ed357feec9fb7403c7dae146cfb7a95bce8295eedb79947bb7b69550173247a819df2724a96ca75e9277690d05764cd946a8617fa80436fe077590fde064ff573b43cc45466e543998e990ce3eab85680205451fdea4807f9bd13bff23d1a693a14237769996f1df86120a20f8d6aa593ff29249cefa9dd8f0e01a2a43cf68811682556d33d15ceae45fd53c1158b81be69726a95f8bd4d6051baa93166733e04eae7f970c840a5b12045dd399e2c097c03013267f861928e6f752abaa4592e850eb379c5f024516baace0f8881beee8020b1d1a012c891e9f3d60cdd715fd10960f7ab0d73ef74fcd3081aca61d579ae29886040e3a47091557fa566e7d470987088d2e0234ad0583dac8155c93f7be3389c662fb2dfda90f253d04eedbd27604a46a6aa2387c4eee4e7dfa1726d69f373b9a7d71315a119cb7519b6c66d099dee9a49b97f806c2d0ef464c0476cb3a9ca3fe227f50ac2ae2cd9edc4c197c0faaf8233301b5c1ff82fecb6924ccfe57c5d61af0a534e170dbae95232ff6464268405ea106da600ae2f2b32fc3a0
def A27 : Nat := 0x23ea976461a8c35c8e162a4a60b470e8d4b7bf36e0c0c389cc117c747aa9505a49d61e2ddc11b99a91ec5bdf5ff66814b169ab6b533d8229dfbb6dba7565f67463b075efe4a7e64988e354fe0151a267d0ab21e95a09ef1df862f10632a5ef70e7fd0beaf053ae2c4bd89458df2e0b71d2e756a5ad90708666520a77c2191b4af86fcc8c67e957a369c792b52f45cc0ea5a5c748d45e57782ddf8419a3cd7d787a35955a2748d2f232e2c15f5d7526a15a39b5f87d0941ca84b2b4d30d06daa199feb119ff80c57abb249e7752232e9dee920569f39a03a22dea194fb92014f543811f6b0e14fde72f1c6f5ed25e3571a3e51f464762b22c6088b58bb90cd50926c9b6f20c8bd6f2773e7c1ef0f6cca1db3e02bafb750f84145461a33350c006dabd828045e213034529baaf63c34578a86bf94f9970f0b0cfd3119f8ff143d383fab0a931a081da85bac1199ab1071410019d8675c4f5482d5142ebac0892d5635813b8cd4d35bc0b1099b9aef0be0510432e6537be89f7c59db1d9614ad0e4c2cee6a7da5527d6fd9600a5dbe4097cbbdbe9ad4fc69fdde0f2588f33ad43e35c9e1be3d022e3524c190383d4f37af52cc6a53ab8cf871c49ec57d825c518eb9d586b838d99fb7a1838b04b7b14ca2e74435281e260ffecdff7010c79a5f5a71f2c1c21dc01b825469a49b037b2886c79e385cf111e47c181631da1b07b9f75c799d8293fb39c42c814759dc9d2b561d165134bfa3db7fbd087862af6cad9e8a30881c52b7f34fd5f660469805f5b5979522809fa0e6e5b4d13949bd477d4590caf652db98c8597d32d19cb5b6cd33e67030e7acd1a86e4f0fd96eadc1d8988722f717839390d293f33f137dfb0908e38ac9008358ff18b9f813b94ca0bcdc8a2cd0157b4ca0a19cce63286285e9747f09f2ff7ee07f09f3e171c275e16c01a3b7a434480f4a6d07b96fe3bb6335f86e501b74b4c93a472f16964fd10733e5e7bf55a3b6b0022babfd58e3c6eec8d1d1f3167c7213f56aa406d6b387957cad52e0e898edbb132e09b571b46a728f79814e8ae8170806a6b2bd94786f10d22d81b50019b34b33d6fdc8bf808efd93d6c171b00ec2b4406bf046976a218985fde2a4a545862eea928e1f43065066fecc2a7338a37f2bc94c89833f374ff71cc5ac60cb76644b1d141b34de761ab733fe5a0824516843f5d8b942e8f9b461a70b04d347250adad3b62669b
def Y27 : Nat := 0x132c4abc66802dffc44fe5d4ca89bd066a36ea38a3e276e67acab63e3bebd361d90faa357d0e792751a470c2eacee6add208e5c8190fedb5b5f162bad12083351a73dcaa335ab1d32bdd7efd9d7e62bdf3d056dec1652d4a7ebef873e79757d5f185360a4365a64f874bb3e03a794a5b289c4d3dfc88868c7b46ba8a49961113af0a5b97c5ba83d1b3d027009c597894032d9fd0ce443b8699d9813ef96fe3ad43b8f89b394db1a577da928c71377158ba0ebf7cc1011b985ecdb3a8526cd5e27711491a13bece9fe0c01be1e857ab65fa0ca3bf1d3636765b9186dc60af815dd5164919a54999680601255d69c64c265662a2c6fa373c3c58efa3b9253298b9e7fa2853a101ff7127fa3891d4d2a1eaafda7fcac827b8d6a0d532f0d3c205769759ec32f50fb4fd96dc61161b23eb9695b3ec691fa38351a40af5f2d6def17103c9b4f6360e6f736045df99ebef6ff3c853626a411b812bba8e7f3cf842eb65766a20e50791ec05fb2faeaada56cfeda8451b22480ab1ce3068bbb5c4f571e58135df1ce5f085d446e50ed16de95d58d61c68d19bf241da35b1dfede62018fe53fc3dd6f3990f08485989a4bf83bf6b840b1896d3cb6a1df3099c4efe2391f373ee26c00d96677af314a1cb90553e8313a9244ad7aa2652fcf633b9ac4db3e9e37f9e620b75e300920c9ac2f837d6e88854a1503b4cb27301ded2f622b3b265d0af72fc6912f4b7e623e7566b9afd6adbbfb611360898d3b0ed01813bf8581ece854aaac3b2dc7b777dc1c7a236155b91a1a1c574c4df464705efb4e9375831ba179000de8c1f007c3ba51b870024f943750742f8616ac65d7ef688beca115489d57bdd4ebe950bf588bd58543f5e3d1b77c07e941f38a6c367130b52f3390e90bf5ed651c48986972966f6187cdaedf5d25ed9b96d105a9bf1ee2ee7ebb08bdbba30c92a2f1e2d22bd4c6788b4bfb39561709e36039cd0d12e3816bcc7a533b2827a5c9e9308b144260e166e131a8bfdf817c949c3328e21e1419a0c6f2e832f2af6a00c6a8a4e757dca30c90ce10dc51cf8456772bf7c3bd36b08c32d8a142f4a5b89dbc6b287a0e303af0e73ed464df4ff38f4d6253a2337d46a792a597a568e9f6e01b082fd18a3616460ccd172151607e3ad79922c5fb32ea635c5756664f776672afaa6dbbfda9d892c4f4efa46c8927a1dfb289816bb4df8e7d67cd8085a714dc00c0d827539
def S26 : Nat := 0x1fd3baa8a577097c84
def N26 : Nat := N27 * S26 + 0x3c2ad163fc0d75c5181d5eb4d061e7fc8bd36d68f2a9f49467c3e02b55742faf4fb70655233beb20c1ba1940098c6812286510f790a9b03adbc318c1605d86dfe70a9dc494a96f93f8e62cbc4b070cda1edfc451f0f1241cea43f393d8e3b5f8bd9dc10d7771c141add49b137ca9a348a993312dc03fa349a257964fe7b81a370eee36e462c01605eb61b92fee747d3c4149f658ce7e3af0cc9489c19ee99a91348e4de7c3046f52bceec0ba1887e5aa1d5a6aa9526739377104049b8c6145d581e720077c17dfa1ecb074fb637eeccfe1aa0740e3dabb4014f718b8fd43617a5eaf1b8365648faacb357692643b3c9113365fb3dc2168d764d0b4c6c555e1a703dda6459364a845498cfdf624686623246dcc57da93b550a990db9ba794c5081e0486dfe67fb0e6f4fbe40de08cb5cb2fd74f51a9fe30c81594a94534c36db41b446f0ef7e07643da26d4cd91c098012bacdf57596edfcc1f58d3c5c5f06d604e4a7496f5e28bd3260cb629e8644f3dde55422c161748c1dbaace04a4a525e949a0de4ba6e824278c740ba53e6ea50acc7dc3b93f45b27e2fba19acde4c2ff27b2835864004af9f08bc18224f3a2c12d44cc739a144d8ab2bf
def B26 : Nat := 0x27390b10ab6433a52501ceaade97e23d96ccbc85296aa472ad03ce2b73685a870be3718d7c492e4f24d15ef72040799de4b9210c88288bd992ac7e5e8a6311e1c764f93f4f05923c82df35414100456049da4349850afb68126e02f1b4ac30cee8bc09872384af4932e99a576d3d541e1ecd26bd7bb066b57ad79eb30cbe19a83cd74b66127be32abf902ce3fc716a16cb8982b6b12614c5d7448fe1c7a86b9bd97baf36de06e814d6d85d630f44409c5e1d365534b4c8846f5e11bd23b94871a0f4d275660075b69affe5da022fd955c2d89ff65f4c18078380dcd67171ba8aa59179e8eff7cab4d0a0406f6df63bdaba1d41bbb1482676042ebfe700a1cdd16c6f1f7b4986eb5749674c134098bf829b05d393e0dd7e92f90eb140fced657a95696cc84e2dcbb522119bc8fdf1ab1c3f59b01c6e8fa753e071651ae0623b5249dca85f447f916cbb1a2781a24c4313d1bca428027188a3c846a5eda76654eabc33fb493d60f38b6aa60decaf750f40f6a286becf06ebf00f9ad91090bcdce001574c07069ea92fe59a466fdf9b78bffc9291c59c17baf89825cc10e239e690cfa5ec061937c386692694ed5bc4adf9bba9e0dec8dab2e653340386ab8fe5a4934f7d03b30a3007ea9a9c283c0e80f35ddca7df70dc1f8ae87dcba57ee191acee508001b972ddfa1c626f781f8df4832fc0e31158d00dcf1ba50724630e523e3f7d8254575d05aeb19a1815a3a907c78717429dfca6fb0225e9e975c04468e5a15e8e7b4907f8a2b4e124f244a77e71235bffe6362a481e8e2c1ba2d46246cf523198ea76af21d9f95a1606f0bd92995ac93d82a7aea128806090e0c882aba01e69b4fac5c2355ca11187e8220377675328c19caa3a84e93c85d4292ec2d270e11e6b96c5e6d21bb88e8dca36a8ada36163cb8fc631130c71e021610d505d1ce53f6050b6f2a334a61541d192df664ec208609db3fb4fe0eeeae0e0e81e77c7853fbbb139a82ecb785837b6fd7db6ef25b64ce7379b428dfc4420aad3c1e1c0c25b4884076a9540b95c8bd0f2c09dadd6c8d3c0974abfe2beaa5f99fe71a7834db547c556d2e9c7e5551de197de3d30069e9a27d06c64fe6ed394a69342b8294d3ea42856499faa0d9e852b141c38cd70e5432079039396ee4e91dff65ceb829979c081cc77ded2b7f2ab062af341392644cf91d622932595f28a5b8651a97991213859cb15248dcecd412047dc149849235
def S25 : Nat := 0xf602400299fc14
def N25 : Nat := N26 * S25 + 0x3983c56ec26ad279b22350f4c2fa2d4e3eb748a383a764399adb6b7aa2a9f0cb3e1e10d8f6bd964b02284fb1ed1f0682c05589e43128e4168458b3c24a6f4f3c9d111e895203ec583d7dbc86c477b74b2dae2d742d249ebeac37b8171d3177035de49b58493afc6d7db6c8dfd7d906644423dc8804c196a3f9e8f7a4c1a8e5989c4a97b1d3b4bdf516123f6dac3888a2be78a49ab14439db80ec012b62a78f602b05de05f3f7813fc5c35222d04f10ce879f15a4316414c4dae45b499cc62fda26b5a2cd3e08f88c5d645861412436b2220bda7e7f498a74365672a198e9020a5f764cb842c73d2f16f8459c91c92fdf89499abb346b6ef313f245f3d488730e921fbf772b3c81ac8af65e66d7cad0a40243c0e9cf29631756f52f64eafbe8ca55ec75c01e4e5230dfc99292a61f7b41d15bd0d50627e86c313367c4438f1ff4004f2b7fa50e8cc477f600113d4b5ffacae6a8b5c4029c4dc3bbf11740559cbcdbd0b78a4bf168772ed25818bf9396278d3d9c72b3a0a3d36b26f62215f533f26d943488fdc6556f59a363b41ee78646be0f6d30138575564881165a0fdb00df604822d762bc9665233130acee0d699f931dfbc53d2f8cd9b706ff430f
def B25 : Nat := 0x3524e3bc8e9155f9342a7fa41244ce08677153a4151b5cf9f95b91ff00c404c56f040f8c37cb1e1495a3fa6495b626810e77fd3aa23925ae5c6e917ab4443b98c095853ecb66844c1d0cf1e0d0edd27185859ca96afaa48d145950a03f46072332e91cb30f5bcef351e944a39494f2fb63ddc1cabe9aa7fed8acce10753d211c9bd0b0a1c2b7ad8f4429c2dc4dfd139058a43f5c149947c47b63ff481ca4e1155fb6e5cf8d07b02b55dba9e45887207a75b9d7e4e6e1c3e95df3bfde94b1b15729a130d402eabe674f99f73e0be434913d535e596de79a4a0c7448cf74e6d2525b8cf32017e9b1f6e8a40971d946d944dcb67ae7046f206a96c5d4882ff1c3e73f4c85b6c05f3cb48de025b546e85c407112943db4e62637f2d64d3bd514eabe371abcf21019fae994e1e34986551bbe93331f712a9cff4222b195b5716583de6e7799eef403122f82b4e1ebc8ebd74dd0095cad2b69675bf2953ea0f8b3322e8d4c71e6b190cd3af5d14d6549a9464aa45044a70d791cdd6cf93d3264d02168bd3d26de124c8bf4193ff40de54d5dc2418a57287af768eebd6c5d3a0b4752cf9d4a804fe9ebee366fd7734e0b112863aaed69bc17ac457db4d9a8781fb6a7bff00b5a38aa9e6a0bc1d59bc915e787f29493ab665e6d036ca869f04ed40d40fe9dce70d6c1a5d899dc8415e66fa6371b8e6641866f1bddc79a422f3f9c629655394f175d841e55d8ca68325437fc838381f3cdf6b0a6cbddfb295630cf9989316f8b43743b6e3da1cc5539171fda1da4f17d6d57541229e2da2b592b0bbbfe1f4ac457c4c64838d925710a81ab755f75a49070e1609a336768713fb6b90805a96ca51e5b4f06831095f5d784e2049a87c96c61b3f8162016b092ee995e7a21e63f066165b438e5e88661ea856cd590cda27724b065c42b4fc73870a3e95bc50ac8530f1ed172fd442a8ca9d0020c16229f7963f4e568b9b2921f9ac5f4a8786eb0fd99a807fadd356ffda24a919b6a19c60f193d3fc1fc95da02dcbfd7aa97f8c58f8c398858cb9c3f1c52d34106803069b0d908010821f257d694de769a86fa407d710f882fca290a81b119854b52cfe675aee85c5b66f3c75779b2557bb47ab2f350ffc5441fada0763f277fcbfaccd0e844be40aed9f2d9880413b2657860c90638c0d6427e200723b45ecc63d9f4b71b89b0d756b07718e744784da73dadc202306a2d68774740a971b1c1c29eb5c902fa8b2aedfe4774d
def S24 : Nat := 0x9fe15a2665
def N24 : Nat := N25 * S24 - 0x22819aeb5b65899b2006aa96be0c2383859e697121ead793c067f8d32caad4ca437df0b7bd60ba112db3eecf3453e472090ca3ddc2b6c61ea36ec882838e08c6a6ac7db486f0b4db17af0a17f1824e621daf72c115b38fa9bc6b94f759df6770f7dbba5cd5d44e7c6d1d135c6782b3e5268a5b0b2d352dc2d2c289d3058991d289a0f70f993e23796635ccb97af4b467f63d490d33f025857b8e69efd518a5916c173503c54781999a7608ca1b25a1ff85891de68f80d6e3549aebfb5ffb5a36ef45f4cd2e339f134ffd0b1f3fb0cbcefe48f09ed3ba98b51fe33bd93dc437f4c5500e6434567d2ad137185e44df4dfebf5b1661a421893a52fd20adedc6149873deedbbb928730e4516720c356fcafc0d86930a91727691cf2266241ff91b75f648891c7a167bec99f23f2f25254075f05e83b49773e968680751676fd3bb3c9107ff9ad95bf1668e875b9e3b43e9cfb4eb8c435914405c1d14f59f88566c8376537f0c00c9b6f2f506ff04d490bb2387ed4bc10103c6eac06ba49ca00129ba645101a0536b4d1ef50b24defcbce99891f07614ea5d6b4c4e0a6b9313444362d244ddc23b5fa02652cbac2e61cd888a9878acea3e90b23318970c714bb41d8
def B24 : Nat := 0x8cbba18214897528282a412f57366368f8d73de4f99d3257b5ed86a719a8ca07a4f782c97825f744537bd258b1eae220d5e91520b3ac5bef8c7b7623bb4718fed6b5e8013991760748f6682ffaa7453927199360a90677a5ebe6e16097072e5ea9b9bd6cd26e4853ae8b4bc86ade6cb85425451e195c22157a00da964a3d8812fabd9b08b9b1f08b2fff05295bf477a5103ad9be5e95e6105182bf209477ac7de28167cb60b316d6c42a91a409d6ec934cf730952039e165e15c9b3a3e2edb07deba9d3128a8969b6ceaa722bd6d221d4541cc417002ac8259b521e5ab08943a209fbbcf2f946567826d8258add2c6ce8fefd7d1c6c80545eebe512c281f9576f6cf1a4474e91c9700f6279a1ea938c914ee332d975b5f91a77bfaf3ff50187f37696e8eedb77aae8f886455914df32683cef08a5043e0d8262b60e6d065b1bc471a0041e49666d5be2525b5d180cb40592186d828b80bb04ff1a9511d6a350f8ad24de4a41ae61bb385ded43e58d811186ffe3750d0aa8f3d4b1fd4129d85c07f61197612559e4e454892b6f4bb810f890cf0b276e3ada52684c82c4325fe5972cec6db6aabda00fe6bdc4177f484485333a8e800b4eb9169207cb3c294d756e7a68564925b67119475155919ce95f434694270a8b1e429ae03833c6daa02edd67215009799a1c0a27a4f81c6e9cc4309fd5156dd0dd088f52ba0b73ce932aad6371e342da57733a723f152e8491b510039f0f4a487ed81782870712bdda03bcf44c771a51f7ba3f345ac1a42fe464339d688f8d26192b6b58dae52663f657cc628993f3b0509a4d6aa579ce00f1b7cbfcf9816143b1d9b9a35d25f3d58eb2ba305c26373d7c243b745fdd5f9777deb06dc323a4416a6162c25d12b7b0642664e12a8752101fd3c3fb8491df9f81aee000346601422af7c872653988e83c51b73db73561c3ad5dfc5d02a0b5b02c6f045dc0db2f4f3e521f39e86c85894d72974dbaf1ff20b4cc204245a367dfb5def382b0ad6ec8c4863c823505ec0a0bbd9055f84075f66077b8787f23f69f19cf96ada670db6b343ecedb2e7bc078b332cb72650f7a767976da2eaf77a33abc249d958a39cff375bde0aa260345a3102f2d0014d6ee2d265626f0d2f06dc96888517ddd9ff96ec54561346e8954720fd302ac605c5c1f5e1b3ab65f3fa3982dfb68777e42883623942955f1c0b2cfce8ddb1b1bd55e3d4f1be857d4b23c43bff4f3d5bd3b5d376e5d3b68b9c5a5679
def S23 : Nat := 0xb41ae
def N23 : Nat := N24 * S23 + 0x56c33ec2856dff78084d46c2328d1a0a36d654475a55ee3e7753fdfd71c33101db56525729ae1e058ff6c24ff77511edd04e86437ef25afaca555810e879ad175c00f9e2063b8c162dc12eb7f5ac71c6c5cb8ae4e4bcb9a5c2d35d7571ed40eae6f007ae12950a742d5a68db990e4f366defe0c51efa577e1c5330dae435be3e5782d8116a4029644a6295f6434a8212e8000fdc0ea7c8735bcec90437dbd509d7dc8afd19797ead9db87d027f7961136c7645ec9f98133b1ffa366cc16f07c26dc27939e26b82f806f7817d3ee5184819118e167c62d1dc3352e8233c221168d997f45f21ededc73ad9803cd5a8f5fd282f433ba0e614eee8b991d9c080dba55999333f0066982998f45bc37f127f4e5ab1b4c0e52fe4d1b52de25a0752733e210bf6c4c9a8d4761132f7647b9e935b24b2208f2ce70da5814037d25fed01de1e761e55256b1fd0d95c9557160990788d64b4471bcd916c863c789e561075c4c981de670feb422e1d914f31e39d50b71f510fe831a13934331fb2e7785b5fc37c8cd2628f6fd6e2ac1b391b53931646753c2cdc52db559f1ecf7a0d15b5e97e964a12fba35eb3e653c6f83f863f86007e1d0ca52425e25eeafa34143fbacc7f5
def B23 : Nat := 0xe7c6d9128fdd4baa15b0ad0b6de8d49ef06459c9eaabe0dc2f03c099e0acf033f36a52437646e4759480da105049b6fca1be2ca980924250eab9d899493e65de464ce5f5a49a3cbcd6777728814db544fb38e67aaa6f59cb5a8f38e84d32a8a171148f104ee050a4c27343c4a05e1907fdb7246a1d2746b96651125b2df3e4d53a79712b9c1d01bd6c8924bd748218989dd65e1dd0b99d09227b773d1d888bfdf950413fee784bda946aeec6db0dee7503d5cbc888ab97735813090d3004b25f7f40c7f156f3f91ef24505ff9be7296a387b54363b1f182c49122bdb7f6454b50a8d52787203f8093037d33cb390322b69def404f67d909bd929745260b3c68c224d002c9e6c4a3b592ba8ea71cf66d3d98e67e75887fd85d8e7a0e132bbe4cab223db02b8b9430bf8238c993f389d42b858127d0a969d6c870685f44719da9095d05b4d06884ce3f85e1d145ff77f22742aa8312cee2761588b738b188c029692dbf9b49927a85fdb26e0ffe4ff03f5af406b783437b6d5c88c166d4f8f8f2284383795770414ccf2ac38cd5acacc193f8f47c4a1c8fc8d811138a444686b2bf75a543c2d73df7702bf3ae62f49ff11a27c10d32b60f1a0304f6b886a928afac20c02ecfb028d86418c85e26d5b47ef7c7bbc02b8524cb708d235a0ac7c14edfbf86b6413eefee6b02839784e9ea9b17c9a087303c21d8260a53e4def1b1567f70df589f374da815cfe572fb4ea03284c33550de9cef9382e1acdedb10b0ef7f02ed000be41dfb398575c148cc1a4590fb65019d280bb75cdb780cbcc65e3449621c0269e626ed48122ebdd935a6d43115f67e6670fc261f01e9f223a2c542b489371f2d9a36a1f3a26095cbe58e3e00ad24b046c933bd373ef68283cfcceecd9467dec780b394b479bf9cd023f8029ad25eb8ea90ba96e81e48fd5d8119587cb7de62b8976f92941616c3866ac1786b802950084848955307bb6fed273d6c834781a06e169d4ae61e14c5ecb62a476f50595845c76f38ef4e3e3336fdfea69660f04c0009bb48c968969a345a1e07bb307e0d40338d258be94deb3cbadce9e6d431b9e9b53ff3277dc771446d9e7d6695a67158e2fc59c924623b51d7ba883e434838d71a3bd2400cc0f34b99c485b53c1b0dffa2770de365eff3ad09c0bb2741b1244b0dbdd384945ff2395bdd4a1c682ca77d3d438994f135dac74d675268216c9c733dcf83ddbd8ddff9ae2c2f32452c778987a7423814073f5754e17a4a
def S22 : Nat := 0xa1298b3cd5164104
def N22 : Nat := N23 * S22 + 0x86669f4a2e979426eabdf990bdb3aae4143ab79f7f2ab55defdbe56786ca796086f2a1bf10f14a41b71e9d30ee1f07f61e744a720429af29c00a439543115b0d1c46c0a6ee30847db75f52b911260bda0e6b1fa85f417fcc4a74d97aabc67ff64e2c460507fd63781a5923347d54a15d03249d97ee2897287e9c6fe93cd7568f4d6b09c1990f6ca1ee93301824d536094e99217a77c3d567e2b857d411203e71c8c7225eab900785299898f80142b8d99a71cac5aeae44299aa1ad0f28fa3c12c666f59409315aba585dbb955e4a5cd2e25b6516fa339eb27939b20982711326f094d4ba4458c6040b17c19c66d2289154e76ae9b613a050d74eeeb7e3afd11bcf3c8d31461a1d519ebaa0154f40230b041d7ad02e84c910bebbd53d2baf287cc08c8d70f2d420d50ab3b85296b28ca1e542516182b12823c9cd8c17c04d697e38a1c934184405e5a528d12814a5a96eed07c7d6a7280780ec7bfdfbc01decd41b0f6e3040e7cdc17ac98ac0f083852059e6f7456a158cdcc964ab5a62055d65ef2c7317ba86c823e6536d9bed26383406a549e5a192847afd717edec8862233e4e3eb2c939cc59cd027f05f0cc43c47df62b887c70901d827e030a1aa496184fa52d5adf
def B22 : Nat := 0x112d38cd27c463f3185ace03e91bd1cd4e1323f621f071ec1c66b096b4af500a40c656276dbb52027568ff03f873c8e36b7081581ab12e743292b670f85e24061032257346d654c35f5065a3105338dc8b13f2eaf84d68fcc8b4b831536ec9dbad9a3e416942bb8b0ee9277a64bf955ada782d0f5716e6811fabaa4d6e3e49f5acebe6f7420f28fc986fa227fa8ae0d611ec2e9632de910bd763c448d5b9e48d88c3925935eea96d5dfae89398779c6d82cc823dd0e61e9d7d957b71c5db299a96fb76edcbdb9bb00791811caf883650a0d594e5a8c077f9d23798615552b3af991ef72d8d3af0df5da77a350ff6433ec7c37aa71714f6e4be89e33fadb05cf9a0cf14ba3b52d9954b77a78a2fbdd99b3c77187659ab3ab073964523c8b646fe5afc393b70e811b992ba53331f3a4580f2384aecb9ddeb68baaa1eb8ae0c5a07038501d095ee382db8bc51f5d41a129d3d9d2eefd34bacf14802127d3fa3c7b43487b3dbd973f210a190d4549b245f3eadced25e6a9c108b547056b1ee8c8cc8db0c31506840d0db7987a8bf9d1e219e9cc3f747d7c9484aaf0e2d3c4d4831c1ef59f6b65f872a0a5538c9640bc457d2ed1e9171a3ddded28cd6ef4ed9493a97266442018314ddd1e6d94c3992f67c9be707fd216ac1bf4701cb2a7e164a42ab65db5062a2492f55f538ef41115f45e7260ff0db4ee874ff8177f375e5f47181edb062dc226defb91df6689ad7450143bc9a602f14f8e3ea44819431343d62fbfbaa0c239b869539ac1aa6a5a1f41f36914950826aeb9a04a98e315d65d7b062227a5eb0b8fbee0be38c8dd1ab33efdca480a866d4ce5716d69f36cfd36609bed68b8dc24d15f07273d1649e97809fca246c09280caa8e21d5d657bab20876f161ea69bb24fe26c03621cae60637f4b0607748a1e9046db523737c2cb30d959dbceec622919c48282ce5c7b981bf63ce41027224defaff16017272c9de46b07844b34898795a8ab77a0392b5d42c70f34e22226b078f2bb0cf9c9380627bb78c274bb2bfe2621b6d5b84a2eacb847c1b1aa9ca63c005d96bbfbda7833ceda051ed73e71daa6a670d55e066dca67ecc4c353ba3c9d3eec5e2732e2dbc2264e485c5d67ab02a1f12907b4b168e8cc2aefd4ac5f943a88eee207a8649136204e4dd4d429bc17a3d00e1e1549ae6243826289be93ae0177b1a202ef01b31a3c135714a066d9428da8a0b587ae4ee2d8651b5bfeda585002ec9b16f7dabbc1bddb4c62b2dc9b2fbecda8e8f
def N21 : Nat := N22 * 0x258f622df20bb504efebc + 0xb9478dd250cb57bf8453156372c7cb8dd7b5666703fe735c6406a5f2fe242b8deb22027c2c81b6d84ee6c40b57cfda52037573931ed6555993d6939582d02d071c400eccf40db82f536465ca2b09c3f9449420d38e3d48b57c933a2b1918b0a97adf9cc75dad96063f670674d0b7bc928712f2eb6f397a063a9b54c791bc51d5a710b978f461f82e089f0366dcba287b88375402670b48db1457f3be1f4e2e3873db62a1d48f87c75b8a91bf37978f26e4846e68f1f0348deb237892897d224cc3244ff15feafdba7005200f0a7c9816a47a0d7105fec1a093bf56868e1cd6b2a66e195db8a28f4b8a0bc4e0d3801a9e853fb95fb0589a40426c0904b753fdca6ce65b708e58489bcf7e390301dc79f28d009abe21ec4b6daeeef9736dc53a41b26288c143b7c3efc35912113ac97df731c4f7644524b25aca63650b1ed3f99b62d5332775051113c716373fd9147ad6dc423d244edc7cb9395db033890f0f984964e45af89b1bd7b44a883dc4d64c459d43e609f1988d3a0403a100b851239e1d9bc335aa655ad9ffb4f1740f8e14eba58c244e74696276871146ff747e7076b0cfa8d3742909ff2ce6c699aff947001b5826097f5b938e07ce5361178e162e7d62f8e4166ffdf9725
def A21 : Nat := 0x2b43fb5d0b9fb16b693ab63b06cb9fd86006a02cf1c98f66bcdd4cd9ed054146c38fade42300644676e0bcdda416f2e7a542a9c692cc4396c54154f1942611c2547e49a4fcf7e87cadc55e8a7d486be86f5b6f189f090ea9918d61f86ec5b1b83c9f83d4de79c301a37f0f4deb9abc1803fd76f51ac4f694f5027b4dc1b6d66bfa444a8f576dbac2a217d2f555d8b5fc67e12056fc84e05e4679944f29e17e51ee9ac39dea3daa77dfab245b646ee6c1f6c68254c28aaf671753708424f3288188196dd58068788b6f852779ba281dae12c0b3f1bc4d52b675f44170e161439a25ca2e54bed6dce2a68dcb2eca6b6233ba4f771845131daa0b26764fd9184798be704ec434b69cb2105dde68265f9d5e0214906c92c7f164c1ea4bd359306f87176da4817ce133e8da2a1f736697ec2a1dc9dd5455e5169358349f1a07f1764369f3107504a227440ad75d3525b5be7d49f59d3632d0144f126126ffef499da6f638828c3ace76ccb68e3965b3dbf010bedd5a4e8d39fcca8e2b22cd20edab0bfa8c3edf4ff834394931c573705bf9975999b24cfb4f1532475133a08895548fccdd33f6148cc6b363037171db90e9625d55ee48ffbe19d3e59452f393ba1c3dc26269f828faaac8533129140f3d9bd56fe133cdf22829d46f1653d9af38d619e26c039555d96d03dbbb60478bd5f79f5007662635e7daf336c96bb89dc86d13432d7b43787b26ffdd64d42ede88286e15f0c82f567dc9a4a57d8ce9c9c809329edae0c9d8f5a37de38264f2b88b1bf30162ffb88a2d4adf58dd74ceebb7016752a7153c3ea582a11783d97269fbcd146262ae99a633322b3bb82b1d28befadf32bf2aad6c30603f81f08e1d49c575fc8b328033ac1e53b2635e3cf9115cc8d58d3b1128e5251bee134f0914b42d321a0a21ffa7184f7f9d6f0d7e1e8d71afa8848a4e8456ac8de331ce59f138df3a0ef472a8364c0412fdf09e2e55d3d835cb2784148bd4e9a6781854624e77bd9ab806975cc1c49c33a296d58bb2fd61120019e8aa84a78d3dc393052272a0a44efe0fddb3b90d676434bd05809e3482a80a90a0cbb467924ce44e6a5a0e9e49dfb3e79676b9cb89c5445f17b2a89b9abad975a15ffeecaaef03d2f213b58c0a836548d676a3f1d679a2e3a16ec718a7c8a92f45997306787cbdb1c8a79a121e778a3512364d51a08fa437e767026df0962091a0a06294913f4814a40ab9c8d45078da19227c169abb961e52ac0f6437d8aa876a512e222b2647c6b5131fb7b7c9ee58e6fa
def Y21 : Nat := 0x2da1bf37d516b2c65ee0982ae2490498d1b85aefad943e16fc762b4187f0d051cb8aea714fefeda0135b58c2c1bda163f65123069d04e7595cb3e56e0a5f9001b7d53e6b3de035c9121025536a6b26fc03cee7e0053c6d0141943a2b041a69e443feadf80c62439ddfb36337418f0e1ff36ee1e04a5ae96d214a9dab78ec70fd705ae774c5e03407d2d7823870af5cfa465e2ca74eee0de570db2347c95e88166d2531dac6d6b6b1670f1ac3669cef8b012c68a481d097c75509f3358faa7daf75a6d30f626ad1298cc45c1c89d572ddef46af70e74382d9326720d250538ce3e4f76d09431893377ac303217c660a211cb1f47014bfa1b9025aeacb10b6aa86d11cf9f94d7d74efa11aa583d30b4eb80fb89dc25566b94ad79f37ece5a1dc0f251809b63bc8ac964808e398eba411642546603b9179ae645979d55fab953b6f7e64e9ab6cb339bb789274e32ba6a8fa454c9ae61ab78d016bf7d0b9d4db95f63effd64d30069607592b2db386da6b20398308181c93c1481c891c99b4898c0c80c881342af0e7f873bd3cb8c5ab9ef45222cc321b4f5c1d0d07e3a4925050292c0de105797cad3224db5e6c1e8dcb126aa4c6d4065d060cc0329b3c3bdc3e3a189b28ee086ac6c758e3465f8451bcc1091c50ca3ab9bcea1b94ecf797ac3e20324d24abac065269411557675083916d0bc8421094af15a565986f2a07cf7888a29b1e6a0ffbc1376ce7b0b9268d2fe07b28d3e84641da69be9bb476d980e4656fcbd1d6b259209634722823ea9635dcb8666059f9674071877381247dada9a3e245514fc50c0c48d218dd95ea2857c1be2cfbf452456583a98285f25e6b8a217f3a8e9343a5ef4ef178af7f2bc3893f41d7e539b0d630aad7b9114a39aad51ec4c8024f591ea3d4c71f35a9a4814d3442abb8963da5df6e11f96cea123cc724ab32d431bc2a35b2f5f39b6d3d8c34d4bc2b8dc3d8176a25f864ebd25ff35f597ce5d9db17ea564feb3726cf08c2ed5f6df2e26a0c43d37e38e84552af64119f40ac080306ac5ea3f643ace26da6fcbc4ed71c7442d6c1ec7856bbccb04e0cca47e6d0916503f1c4d2f60b2190d0b88319f7eadc16861085bab57e16daca461667555a6dd4966425513a030d597e2123423925aafc807e07611ab4ccc6825ea3dffd150013000e4dc171e84584750ca960659fbd7b2cbe8267877a28a9c77eb86b42513d827eab115a3e9c53332edb1f792eb6e6e6ccd6169f6d2dc5d7928d57c9f21675324e8504e5d4b5534dcf9991c4d91c
def N20 : Nat := N21 * 0x2f02b1bd6f4 + 0x9e64e33adf6012acd7bb41a0e3f9e203f7bff3538cd3eafe6a1976a25eea4c8b4f7b54106e4db42d3fc8374694f61d1df52c4da5e4429076bf3391222c81942e3b758db1c550a68534bf940a5110a29946b30aeb4ff31f7b2ae845a13d9ec59b812b27049e11cc80db7f746f9587148b081a534275fe039061967e11f5ab887b25c8d35c6afc84f39d0341eb5bbaa1f1a0f1ddf5a372fbf648358b4129063ecddccfa03ee3d30fb874f33d4b9299e48d07e89d2e58f2f74e93dbabe6f56749b58fc38606c86ed1e4d3618c54d578daea12ec9000d861e258bd28f42517d06444fca6167d060b72ad5e62ad9a2dbfa7fd8ee2670558c226dacb80faeb9cdc3cbaf43345ca37ae19132b661c74211b0e52a349169223e3efb989961c7f2de030d817a564cb7459d78362cbc8ae7da7b9048a4f6788aca23757f2f8fb53024f274d7e6fc35db6ae260cb59bea6e8a3a45444ee7df4bcc4951f32cc50cef1063ece813a80e6053f81d26eacb6a0f5ba307fcf9ea7b8c4f3aed5d70c313b3dcc6370eae283434a2db5560b87387d535e220bf07e512c1525983ed6ad78b6b954f1d9fa9fa14d5328beb5fcd642010d604e18d09cab6fd059b9cea0f5e7e73e1b146a5c6656f9b3b375b55bb4b3d71
def A20 : Nat := 0x1ae4f0b4e6f8d180e758a8d4691fe9b61d3854dda61d66d70f21981fa5e6d9f4dab63c8b7e4ac36e27ec317a0969f710f8b25d07b7c6f7b5b171be40d6fb10ffdbe529704e506e0153fce21ceaa1b971723de7b0740639bf86fa673a4c11899e2f898181968f4c27c1339d6642604abd4b146f4a3e02d89541311c608cafdcec46d5e0b0c3cae70bd4ed9b6bec5afc3b0aa4aa39543b4e8139a9647a5fdcfc0589d727fc56a01ff78404bf03a843c05b624ecfbe5f15e33d9e06ebe3e8f12ec3c9249b450be79231e962db865ef2fc2be56ba43ad83ca357ba75e7c3b1eacaa5043bdf1391b17d94eaaf2667d873031a9cb2fcbe14b68ed09185fb7497638d38f2c65cd54365951982f8f5feab8f0051b56fb2c5187864eddb3ec544becac00fa237aeeb1e38309cfee239409525c131aeda5dad5d34857e3bb92f220e58a49691ae6cc49394728de7484b04ebc0ccd76c10c9e216937f6c6b594e5f28d814af3dd0d4f5fae66ab5b91434a8af1904604dd6d6deebfa9cd3f4caffcc024b507f8c6c0aed78f6571596817203c8052c31f314a2c0c0c723bee33e439b2d47eecf5225f0b421f624569fc38a433fab3e0955369817292689efe69c0b785f6d400a481674c554aab7f8abe2d6bb62221e22cb86ebf97e37d7be9214f30724f89b4b3e1ba351e4c7bb3dc810912216fd94e7297d0faf5af4e06736a0e9d26ca0dbc654a2982d6a085192db97bb7dd4ce8e06c87d1e9c3c17f3df25bfb225abc1b4958686ceaf4d23f8db4ae3504b809be7a4526f6e62894ff238e3f17957ad10d25c0db3045205553cc51944ef68ef7da39d19728a2068e74a7208ac0608f587d2c3aa2b83953f8e2d7d977054e9634651ee43be8ecf5a286be4e23c6f054d1a79c2f1826d3d5b6a4745e7f0ddb30c1bb1472094048fedd395e829c873d70eed1b0af766dacd594a621e06b625d112da96375e9c3bb429e38ba4abca0d7e2fa888c1726d80143b1b8e8f78d11fd90521116b0a54f19e5215dbf5eb22b49fcb296cbfed6fd294f86bb6144a382621d2b84f8fc889d739b16ecc85da86f8be27642a403e6f07b22bfde409601ec800dded8d875dbee4d0d22927794b1645353db4e3d60ca75e7c216fba3a2411e92e5ff523d11e7686633a24a2e9c56afe9c80372e58142d9406218295459c2742b63767208e9999635e131bbc3e6d15ad427c306ea784eae7391f369985db2cad1d8e4c001288e39921bf988658fdfdef3d424308e4715f70403ab041a73687865b50bd29f80b1bd85e6a8edf43
def Y20 : Nat := 0x10ba7af480f9cacb4a47e08b412cb5c8b738886a8632ca5f4ed01c568263ee275e0e8f4c416045944edd5023556fdfeea1c3252a65ffb42ec2d5e97cf8ac089049278b3d1f7fc150c9702888129fee48b5a8e0b01e2a677bdacef538d499ff5a6d549ec441e2fada2459c3fdaf7ecefc492ad89ac0c0f74587b0dbfb1b9536f48fa22ae06ae50042563e1fa6844313d93751669e30a87de201da0bf81f28dc2c2435e2fd4e99bbf86d7bdcd81d69149b11f0ad6200e5daa13365b6c1f9938d2501f62b6a97794c98c841db3d3bf409a0c74fb3127d99023d23fd9b92359428bbe96eb16850b7caa36918fa4665dae7ede594cfe2c4e5961819f2e110939d75175df70562b6d1bf0f63c70eb26b5ef14ee7e0ae85273b43d1e98ccd11a619dec339495dabe899bc1faaf595b3767c6988ef56045824684b280863e9facf6a711928df83fd3ea60d08fc3004f89a3430b997b16ed9bb49904e375795890adac4d953c1fe77d9f1cc1e81d033a6e0fe388ddf23784a907715c5c385d159c753f1a0acc1d2b399b9d0cbc087f478538897feb0bfe35be3fd6fcb1b1c6f35c783d3851b0960bac4b748a19edd86bb9a63d2215c9dd95cbee8183f38b6df0070d925e374fe6e0bcf4c85bf5be83b74dd15a7d1e77ada98847d817d78280c529c45401354f96cdf3c0c8248e77515bd18c0ef99f2724e2673d9df64fe6acd40b94b7452e72a54af03a5688c1631dddf5a973688f3d94ac6ad4dde89d672d6301c3f5a909917a61e9c8ee2f69162e5478885dc32452c7cf1cbb68d82a4d33320506077ee5438401c09ebe443955a19da8a9fd6085f1e0c6d36f114b02677eebf5400cf315537b2e037eac6d5cd695d315a23fbd1c0d9caff98064fd31d926cf64f889b332489dcb8a50f79102767918a340aafb0543c7de4b3d60e1a7e3fb16a4d8ae828245ffcd5e41c905f8e650b69edf82846a55fd8914b4f66027482224e9f774b085a7af26b1023491b486a167d37647cc646c9e137687419d598769e01967feb8902e8e1310dd24e8dd060eedaba3c9627959253545d9da52dc2a2bccbcd294d70e08af998bd3947e86e65ecc4555c138b484ed71ae5b39b6cc9f652a19aeda7eecc92aa6d462ef98275769756dc9c2ba43dbe19e9f07dcf846c121d2bf0722c13cb0a265fc2886f43c5b984acbc86992d25d39827d886be68e74ace2311f1460a181dc4b407d366e2e4d7e896edf510d51f1758b29c0050d2db347f4b4069bb8e38bc0ac2d10490c84c6ffebb2fed8fff548495cc829d4c28
def S19 : Nat := 0xe516edb3c72
def N19 : Nat := N20 * S19 + 0x26a381d40970bad8fada8e3296c1d67d8d3ed611377b2a3c49110bd34b3f18664f0d3b3470ee73f947dc4afdbb818724b282da7f753a30b704616c8af79b337de91213e795da8c3793dc0975f06f9a0f44afb3889a2c912b7a5a1d0e5dc00cb795dc407fff780cfb2d652713041259f9e45413036a64503a61bc001b0f67cb074ef0baa9bc9a7e085467470a2d545fd60806b69d43eeb7c9033b88a3f28fed2a64ecbe59b08838073f68fcacf12af8c0c1c5593c69e1879131538edf56c901a3c36dc0f63815102bc24c104d9772c546ef1c0d0bcef40eb5f815ddc6614ac4bea430daea603123cc88a127fd4b4fd63655b61ced0d10150bd87087975c603a00c4647aad8604939ae8279aa98cb244e3873e4196dd2875853a7f08c5fc08e99596a304a52c0b4567cd66f34fe322e99f250887a92a3a7122ec3c95ed6b43f8292669ca46bf0a9b988178c3a46559be1b5995587a854c9b7d085ae1cfb71e846f9dd61cfac9e7d2c89b37c83dc91955e32e88772d879fa83a2c7889380a55d4c446e2f6da37cc7c5ed9143a6865271cbc316389d7c3a83244b82757f29a5cafea07e46912c08ebe5deaa8e8f6982d1c91fd1261f44d635541675a78e8823679fc8a35d794d3b202fa8d68aa8d96dec1
def B19 : Nat := 0x24500b6c2a1b54f8a5e6781e0c0ee6758e61b3b76831cecb92b87116c5bac394f50384d7c15f063e13a59137f333a9ec1f993dc75f2b81584123f5478d13d75d649058f72c427190850582122784da534fee28269b468dc9710b9b58e86cd055ec4dd6d183419b35c78616d29d328baf9b71eb963e56d356024d57b335cea90fda77c9508228c61328548ec9c87b86d6abf5ccec8fae8a2937846cd6ff7bf8f063db6b6fdf941b8c9d80e4de5b841c145d052e0e3db32985de28e9d7eba2e8f2391ba3aca28f012d1d35042e70026a3dcda7a40778740eecde8638515e1dff26534c1c6d7ddc5a09bb262a1e8373ae56e94c05bbf94a7e9a47f1b2ed8227c57e0c1b1faf0c0bd3d9130543d89e1917dacd5df1bfd9ade187b4dc88e60dc425a66981d2406fd3080a7dffe73bb8f022766e0ac752690aa283b9abea8298cf7f7cf3ccc5047227bd4a3fe3619b45379efb1e8ca659614b7a3c827c326eaa0048f0dda9a41bc7d98c3e84700090dbbb475b3c226be20d2582eba5dba9efadc2c01d15c2e45dc34939c75d71137fcc46ebac1851d8e313fc270f7d171066dd7c971c0453cd076f81fa1a2caca73f58c453543c262140c536551e69a921427d9483637c3d1102e68c340240f2e6a03ea3e7f62a8e3a6539ecd612efa648488e79f9aecc276fdec807ad32ff03093b31115a235b0ee7850418caa2104f94a595b3a8d518dc97cee903c5a2359afcb03421a749954d4a7d8afde75bada2dea77ab9050b53a4696d00ce95b67dcb457522b49519bfc3694be0f669e9348011018b14c4586be7c5b5a2755adb715e9d419a738eee1fb08a3579691600c509a64ab9899017eca58bf1a572ef2ed34b54e9570c9adffe08b4905c7b433b3ab4218de15db52e5b6838db31884ab2845add123e303dfb08c00f41d8dae4615b0019376d41618f73759576fd5a73aa93b19eadeb364ebc319bfc74179880cb5e507eefe094b4e9a39d404ab8d4718c6552e080c2c07650d2ac62505f4d717f5f57f1ab38cabf60f8c36802304a0dd034c5aa7abad57d8c267f9ea70090efb597d7067a6c16e257100de35b3df43f11eba4dbdda21bfde81d4af29be0ce16174fd3721a29dd9590305c863b8f1b34f36f3a228c2dd2bd0bbde6160e46aca1e84f3606e569b78e0317ce79604fb077e8168ff76c70f0f6ff913407df898db3c83882516430911c6e9104ea6cbcafeb4f16aa879a3c3eb024f65a8f0093484ad97b6d94ab31639455b5ac32361df97ba14ba5b01ae8e3ce443f8deebde0228af927b8308a2af
def N18 : Nat := N19 * 0x24fc8eee51a65c2fd1 + 0xe892dfb21e8e93a7083807d482dfe28efb45db05e8e0c510071cbc277587e43072a104c30e8a08a682086a644f5d66b5f0255510db0b490d3c0a72104f8026bd7d40513049731435b85ebdf3ae39d8fbcadbf4ee94684f4216f42cedf14213666688a6d39342cfc72151f53baa62f7ab0eb5a1ab68763bcc8acf1cb231aaad83955b0beedff2ae115d0f9f24159260502fa5a9c0f84dfcf57c0058d1ffae98d1f080f35155c609820496a4f1606b2ce9bfaf946e547b070f05512c578d077d54409c1d8813cc50edb49ddcd70679cef8f927adfdffb493fb7819eaf9dada4df261c3ffe43ec3417c75b33d60c2835170f42731d504e83aea50c2f7482e97397b10581b302b6c3a35f8aad95690cbf6751e2224f47a8e04c9cb31f207b9f11662a25f5e716b5803700a912677b5372d78944ec538ccdf2ee21337568f3f8a0e49aa3b5954448f69d72a3e2ddb272486963ca1cb61f20f81b77d881be48aa8dacbfd5adb230b0944473aafd3dc406f7e8813d6b1cf60a243d9938e1958e9fa880978d53093fb6646541d24a3b4c5ac8e8711afe57706ac9867ea9c592dc2f15d692bdc6db0bd4a9b7d55e15666e7b7accc01ab318ba7c4c8171b53829da678a4c30e970c49ed511f095c84e84d4d253590831ef6
def A18 : Nat := 0x6d3789a274121317daa361b821d6366ac4a142ec44b0623df8aa8b5720c845721392482ed73f258731c87ae931b1c6e700ccf6aed2c27361a0883c9ae283eace929f32a1ab9271e2d2251040b686fd83a328092dec210027ca35bfd27f3b71ea10132c6ef92b423e7ea9344a629a7496170de07afcc122a4aad77864a80c64b0e76f321ebe5348e63bb3e2bf792ab2bb7e30b76a9e2ec1d48f20e420375502c18dad2a1b3f5e6786c7cd9b14c023c815a7d4117f3959fadee452feec3abcd99bdbdf86e6a0f96bd9a3a3db9a52392448c66ab893d777c77ab4dfdb9c9b22f2de27d5b710d838d495d250e1ed5d0256d2882d5527ca6caaedc93224c83c58f4cb2caefd9fc3ed5a53b0c948c7574dbcff413e9f94267c92c1c1e271ab829c146725feff9214cbcb00c3bf3f0afec182fbfbd41f0e298b14e7bb46593380747e6eac5b438c151e1d5bf68b3aaf288aef02e3c7011195086be601965e258f5eab14a311cc287169a4cf87a1f11b0f51e1856cf3615d35e149046d32c547e8ff68be03ef3efe1e6487829a9d6a17064edbc994b72a8e77cf1283664eda4302733fb28afa3b12537346c979e51bd8e07558ab6bf238593af2758ee40d2beeb4f7b9ed070ab5b1bcb20a2d45c917306cfc4da2eca7384e4ba808095bf71a10f90e102b5b3c5ba7bb897eb16a5dd2acee65a5fbaeb6bfbf9c2d0405f6fa212c0f83402147146c12e6480c71b952b44ece890126c16367bfb4d0a73ecd7e9b0b9e51e9326a6ed3ab88ddfaad184f8fa798a1b7a88498b786a84db76e08ad5f844a4d767dcda935fc94471858b6926f01267942f3fb23883caa8ba2c9e25058daece4dec5ebc3af239651a39fff76f62922c5f233e0b7512d86f53d5f94702c7d3821995efa4a335cb807484b90356e2b67118c2e72ac0522345cb27b95345cd70f3c6a2e965c48bf0fe1360d5e7e1016cc07dbec6fc3acb6dda81917ee1a93b602a59b07d331db150841993a1add04713c7d4b324c3f164dc43f507e70bb30dcc966a8593d1e31b18ef52551dc8e2791e7ef91320c3dc08525924401dc83b18beea78956a5d24238071d6959823373b593ecda113bfc02e54bdf5e943dbeacd0b2072ff5af9a73f8779cd97b8a61b14f1db7ce388a75aba740fc74d23e104d5f81d2024b694de8e10fb7de819ef6d859b517885592094dd4261e8ebcd71c3050b17565935594c39bc9fc86d4720acbb054a7ddb22b6d3c12c9d27ada48d6c569f6e3ab79121e560ebf79973b4e6655a5e996e522310bf762a4e3121ec874c2aad9be89044e79302674ce
def Y18 : Nat := 0xb6a51d63366f73e46ef6a8f5958142328acea2433e9cd37ce0f0c69721d60fb8e125d0b1e0d62c899555ffd8347ef6e50e0c3962d3d0fbb7592c41f00ddac601b4f7d9ef70feb80b05a4cd5cd5fc4274ffdd33ff2e4e092d4bfa3a6fe6d1bc45e25fb7b0eb414f1173099e721d0f4b3e941a57c4c690211aadf38303a9c5cd5a06a6757e499bce9868dd5364981914f19d7bf271b6beb0b66268d08b86a541bee2db341893316e5b77bcc29ed86905133c315f5959068a2d8529263199282a321633ebe549440ed65966885014fb63af867e11e47c5cc111eb7b59d3d0810f1b63afab6d94caa993abb3da13b14d9e9a4287b582fe220fd4c86981351651119d7b6aeed7b38eb3d2c3b7e433e83313f718ad1cb8375b26b5d62fcda14e8f0f2f76c2a3cb4ccf97024c3f3a2e622691549086490397b5d0f74b4a98a65e6d9f6f6f48590135d170cf510926d8ecc84a13c7d1a00dcdddb1f7cba44f0ea32f8b85822f66a93bae93545c370daab51045ad270e8b8cdeb0b3910805eed1cd8279dc19fc5fd4c541af29f2e6200f2ef0acd1d62fe4a5523c381d9e4607367f3fa1dcb03bd57da1197ece2e7d91e450d734bc8d95e78979eefd136aead8bffebece8dfd65664d072a0acb5ac0189a98851b3614f20914c3fd9fb14e7968e6fbf79c7f475ee2f276fc2d0e0ca6c004787eb686be25441f50f6b6469851e67ef6ed501b5e12e63c51d4f907a070a0d94b25811cd3a0769d44c0902473da5097905a2d0a91878239e1c5dfcd016fe8cc325172c68f42089ee3c9bda306a81c2e47003adb0cd1fdb75d906e51bb57e6444d0e4d25d3ead22714b3915cf36a4b5092597261eb4a9fceba3bdfb6ca35a0cfa0409177dc199a5b484703326251f02ac7d50c34d4e5b581a118446ddc69c0f124c1c78dfca130b61244518187932b95a780fcdebc99ed113565ff01fa6fd1d27efdf53f7e5c55df3c198a9b629e0623edab1195d3c31272ba38ab5119be12c73bd9fcbbe96aa626e6eb936e39e0b0388325674df095e68a7c9181cb6e46dc20411f2f74c1b8462877540c0858e68e3e6c6e9220a5ed93c46ff5b6174ceacb3ce16cce7f4069583bac22c028db0f851f68dfe73f2f53762722d0700e17ee9e808c29b453784aebdb96e4c76594c36a7bec3f894a035d5e469fc3dd5ba3d6a57b6760821a144d698801f7a65895a1c116e68005d9c55ff9a544ecbfb1c5dc1e7b6fd6fc87522192dbfc034a249d41c6f24815d8f8f288b0e777198317ac06275fdd658b3e9edb484252059a893218e78fd39003d2b9108ca52008
def N17 : Nat := N18 * 0x8ae34f72c75 - 0x64ce788f8c2f3b6a5dddabf6c516b1ecd098180d2fcb1bbf273c032705b199540919f0cde20d1c4951c04beb6aedcb440b57929c4dbccb8d03c6327aedbecbef18779e19fcdd1d6a7cf51d66b89a896d8cd91e3e2616d0cd15e1864801544438b607874939392de33b33e60eb569ff594de924067a724c9b41a6785af91cdfe96769637a9f87dba82245a65d4eacc913b8e984efd45f230909d9bb800259e59b525d74e82291bf82d847c44c1efabc4ac8bfe13529a53ecb572c3ce8a69dcaa592b7deddab95383a361a3f8eae625daeff0c26d963f5a0b38f8cbfe722dc6a425d276338ac76a6a42ed792ab0a1f491476f30ceea2b084d64736c567c3d74e088a2903e547ad56afc0e4c8fac3d82fc9086426b47e0fb928947f2b5c75d7848ae09bcee14cae6116c8556dbb65ebf267ee8dccea94d12383aa4d8893622165009cbcf279c56794c4fb5e61847d6a3c0ed6675b6546e63349bd47be53c309d743a722fc6a18ef3a73ad971572bf845b8c87df91a92c062d9390bd14a88943c76a7e02bf4ccae661a39dd82d768c9abcd000e9c674569807d4dc0b2a2a256de12bf6ee09ffbc7a9fb73aea63557448d3d8083f80935fb5718722a8566f48c2d9993981b395d37efa151b7c1044dcf37783b8de6df57a1c
def A17 : Nat := 0x7a63c8c9cb85073c9467bcc91eb77648051f80a92854a755b793154eaeabf9bfb919b807b1ca479f5084bfe83e706eb75d0c2715c8b62365da3fba9668bb6480dc710b0d0365d96f49669b379eb32e171470b635b95938c2125efc8a42a2cce5f9a091ca3663f0561d268ac7d27fa5221670363251f7f78c32f507823bfef9f524ecd9bb2e8d2f66668dabe80d5379f1b4e9d9030c2d9c4c67236b24298680e657d42c7267c25d5469888c8d46e5927b291d0d73882132fa7ea5535fcd3ce046ad1ed200aa4f56fdd6faf4fc9767d2bc246c8d63f0ac9851c4fd8bc4b1073b255132e3f1a77ef80f1583ea0916e8233550c9b51483aca5bb1de0f128953f5f292b43924a448e8ed629eb9a431a9a7038ab972359074723fbfd066d6a260c7167879884d50289315539114fb9d7d1097559b25a2ce75b891adc4585d5e677d4a145bad258eb28fec04dc7d555bca7a165a2750fad3973962eac7f683b465111a146de9fd73df480572e5ccac67ba06337034f881208a97d66a0aa5988b54b3f790c93a4b3081d02bf842130eaea3d3eb01e898821bc155cd06188ae741aa5abfd4e18563c3bec967b78b87a74c60e3608f1d3bf4ddfa1668d0fb95332e8fe469da6232c2cf962ca65e0b2f756522aba26ed347600dbd44e6333ff7bc9fa4725be7f4c5d8ad414653d4474f35b4cc21cff8141ea23972690e1d2d63221b05b8e42f5eba265ba01a9ae8d60c168b45a8afab2c06edc5c9456199e87ce508854e7bc5c6ea94a55f44eb1e4fa48a7701e2f11aa877019ad8c950303fe4864009ea10030588625b4577eb1fac1a5b39ffb04640c51d8d8e019205f5ac7c0e92a635d728477accb59a1702ae7d74e04503000d4b3c111873c73c3d1da8307129306ae93a4da286551f8d56a5c9a0d4fe4871f4b4d8ef600eaeb80e68a86b0ae81d0d5a84ec9b4d9a6a537070a2d15e574b5bf0dbf63074b8b993d8ecdb2f148b3641fe6c5a06bc51928c3eb798f1a7b77f01be49044cca924af3fa0a46eb0c9e96aa2100e6f3827a9d3a1f41c791672e3caf9033d6738a0d9032a40ae6fd5895083746edf7d5a593a2d678af9200614e6931217354908c6df47a7585eee7c1610e5b840f896c5ab1c08ac62f7f8306c1007d9628be0c7af039e79bb55d9195c986c2f02ee85b36f4f783d7923fe0cde114d2b942b4a73432882ee27c19255944ca81fed3234dde919b557cbd1fcd7b7766da23cc179d132fa1128dd152d8fd2b110d67f07d20d2497211de59d528fa1d6fa9d37d4a9dc1df12116546faf13d4248d9cce1a44da52aec5cc5afa0f7d3
def Y17 : Nat := 0x78c6b65b432ceb3ff9b8debb6885f5588ce122fe8874e93542ccf9eb6c31312cb09ac8168ea90c040de246891375dde22e014818724e6235322b7b5f718f185e499773d643b29be4a2f66a686a510a676bcce5bf7e3593b629257b75493668e4f7327e460c8259bb381bbab4ae0957726ca296694ac41118f74c8ff57a6c7d6fb58bb703ec5bc17771d757ce74fb85cd492283c4620e3700c6b0709dd51d88e8b55fbc4687cd976d49860f3c42dcaeba56d1365943cb9c1267c844f8825e010aef7f1a8e158c7451a0dfd340f310aff3dd60b37511a2de6528fc509b5f58e2438cb61b8077ccb8c489c611f47bfbfac3eb8046ce9da532b9a2182700b0fbc95ca99d3a78cece03e8c9609ba14b8da5b7bf6b90fd66df3efc51f957e1c5ca6b95bb3952b592e57529bd154982cae77ade0e26e2e502dac6765a23af231cdcb9e009320ec0128e1ebe01f2d2854277f552db3e74d3bb8567ba4caaae947fdfd6d8f8ec76da597a58ed27d43eaac5d80f6ff31c563f5b796eb0084581fa7dcebba753c946034d0a632378e499c60b9e9dd5abac2ded9e0b278531a2cb603b59f78227ada0466cca8da2a4c1d1f74a726168268aee0d03cd3e3d0887e0c0287f1ebb39946a03708e09f8c66897283bd5c33f29ec9b558f7dd895c2a63017418282234e60466839188f413a86d8e9689e5555484e0968b7d8ac4a8d3db01ce023173f54cb0ce1be4bff12cf6929b1bab460351c534a79d4f09cb6ad02145e99c64566028c7cba0506ba1cf89003f140b602360c024368ae0845fed9ac3a55bd6eb310b43aef909ddb1f31134a1f5aa87a7597f9458be75d7e02dc2113d222156cbee3e7d1b0eb712297ae976a5c8f4f149bdca7e5474fbffbc563f12d9942b6d3dc80037f7eb8ea8a1b8efdc7a6ab06f25de75d95f6939399e34cbb48ed0f0c4e87303da1040556e585023f1627047a066e9f5fb269a6eda67b2bc90b760122602ff25f5eb3d4ba5e199e19e4d4ad9cc2f595d44692187eddf9398cdccc4d1dd756c7c9fb2cf6a3fc717a1c035ab7e8a15c5398d5f1c978ffc370a8e00801ed91e77ec99dce920181d24f2a78e284570367cd6f05e2470c4c67d6f4414556a0cc60aed8754c794c6c29908d86fd452aac86a3e2ed5e4f384cb956cc4cbe2259ea27e2c77b48fcc4ad23ee00a294ef112b699c0f5bf3a31b11e35f243f172cd31e64870d84078cb3ecfb2a1051884bd3e9dd4b6c6a5b7c61b4da6f2631dc564c8f35c3a4637e5939cd90c76c69d8be2687f6eb1febf80ddaf3f8cd279e2c6466f25a56574b59eb3bfcb67b7e0e4f
def S16 : Nat := 0x3b78d2b491746
def N16 : Nat := N17 * S16 - 0x30cdb2c64710cd259e15c445c71e37eb13cfe57f5d39d90df168476cf053f32112c2a6295a7ee3f88482497acc12adb7c79f6363e8033de2993f60147a23ba21ccc07214f5fc4b5361cb7b82662aa40f1a3b443591bcb806c8e6fc6e965ad2a6bd10cba534019a2bf1c526e19788c2dbb871e417e903cfe344b9ed563ebf596de1dcb2d819429feabd540acbb02c14b24c66475f676c341940ea42ce28fed651b8e127407970d9a7862e5722506ff20034076aecde2b08189647f7169dad3cd53a135f2036694daac598ca1cb8aae622dfa5273e79464c55d3263415eb2f7ad7ac9376edaefe6192f109c0b80aaf85b396be2f782dea6bf98b65cf0ba5d82adf288aa4f866f03185fdf9893f9fdeaff6b8b5c6a4121cfbdfadd8508f1283e902bfc0228242175c55e617441cb8817dbf2f82e023c49c5043cfee9b62bf3f52c32a8c6afd2881ea36545fad86a5698cf4770e46d17f303eebe26ed2b4474ee3908ad5e2d3f3a27f9ad3ae2dc6b3112595e5252ec8905d054ece9a5e4f347b77a6280749631f9cd8029c02979d2e284e81b18be8de4823536403a3f55ae654d18668d375d50c49a042ad24b244533b6860775334fc5c279935fa4ae8106e8b4efac42bee096d6b9d3f0c094a1054496546745d95356d06429c9f
def B16 : Nat := 0x7a703cc22f996927fa29448b1b127f378a6a3af8555d5554a215de020e5e832f88efa82bbd536a416bed648957f3354c09cee07b1498a0e07d15da07efec3f9f1d9cb93f9f6de7a683adb8a5b276677a1cb88e3e657ab19d46200d1b0db133061aa2fb7621c91044ea0f7bede42d054bbb1cd8545113af3e4136913632a6d63f213b3055d77e58bab3d52487c5f10c69bc59a52d916fc1f6d20e735d84ec31e86cdcc94e39d88d0d7c60f28c639b44b04b897030152fa53911283a160d69058519d40ca36ee2517e55136be0a742566e8603eb314e031d1ba75c407eb5e97a113d4958271f463aefb6b06002fc7742737d15a0f7874a81f394441a02bb675068b46e01b381796ff4987f56be340dc4c512d03b85bdbc77255ac939fe0f2ca6003152a775457b9d1393bbfb75d7b1bdb95f41a4e05fa42311e76456c88e35207a0e1d0f9cfcdc4f3e8edd991c152093b5b11ee7e91b72b356f11b309932813153858beead846a89568eaf7caf402031600bcc06f05f55cf106e12d0c14eccff31b6f83e23447f3d472a0fc1ab5c2e0ff155eb31a02e1722d5a26bc049a22126076543df71e81733abb7881f7075ebc357b846251607d1296df42572e6a3a780659e5c7b4329d5d14862d53f7b50e3f7b2c8068edf59fb4ec4b239a858a619cc99cb4aa539b4477bea731793453d2b7ef6de906165d93587d56080d6a57920fe89dae878137aad9c023ada4f55a23ba25c85648d7304c149d53aff20d2fe9df568703626834a4943de0fe13d57528bdc454db41b33106e89023dbec4ebe49e3083285701a7c6a413c6b1e55984aeaa1d5e221e9f8d3811110dd35a321644682af7318b591044d7194bcab184b9c2203b6f7fa8ac348e653e00dcd17d74e9a5edb32f805bb06eb01858eb174ff8f5bd2a0299a723acde770db7f72b761021a782d6f21374f827d787f68ffd049ecfbf9f12aa96bff5ba85ab3e156f216cfff17bb23464a1d7cd5aa6e143879a9b405b9b40923d12ce4a34ea827d3a00ce748e0247fac6f5d4f78f15638ba257e02aabab12a6dad01d946aad2a912d597342d751d4f256dc12046fac41d805bd02aecd8ef489c763324c08349dbca77b2c81eddc8cdbd5755344bb1e7af81ca17d32684e1505603338fcef5d828fa8a32c942d18b1ed3d13d25e27cdabcefc54da0b4112dd291e645cc39328fd5e4cb183f63c687dac6c057191b11288eac1c1543a9446aecbee6f9303d7d2ff3205ea59bb558b1522d9daf0adb5796e1f000182073bd2c00c08c5a23fe22b11b4408f6279597f45e314dd5fe76a617a0745511a87e9ebd079e
def S15 : Nat := 0xd156fd3d885bb589e7b
def N15 : Nat := N16 * S15 + 0x27e4407dfa556a6acace7a351db7a50f7741e05c44d680aa59a89e420c85400b10c69e147a0baaa2737109e1737c3e93860c18efc729c3c59f324c62d92eefa83a093c47f07f39121b1e2026f4dd0c11ac556e4c61a6026bc44e468f2eb553aa500860fa4fc009cbfb329b131361d4c2c0b5253f94bda610e18a87cee2fe7ce258f08322b309f8549657fc49252d427ff8a7785bbf7a5d8816cb07f156c9d69405c51ec4f5f0b8a44a90178fbc2a1688ec6616e0bae52a848f002c023cc16ea3bdec2c30f1b19a49f9f93378c56502654ac2df7aaed36ac000b4200ada3532eb313764638c40748e64dac85bb8ac4ec8fe17b186b9ce7a14b0dd7f175928b42d48168be042c8f1e6ad4707d849d6464a4c688fb5029c43fa2fc2294c6c3ae52b377c9a341cf03ade08b316e4cd36aebd0a4995146b0e9230f8ce9b47e6d19289b8b201a1a96c077a4b516b66e9352526be47b5d84c8ffb82c081074cd17d4eef28060e0a5b509b385ce77fc1db37ad96cbaa4acbbef7c5eb760767ecc6a8656d04107940bcc6d156c3339cf325afb1c29793e2d55c0015b4af9263ecf9ce46f1ad4607516f002f55d222dd14a7b63bbec8fd6a95a7faa760d9bd7bd0686fb27b0ea197fbeed4b8458494f0cb755956ad7cd9065a89f2c87e54b2d536e06e
def B15 : Nat := 0x93fce142f5ff991f80243167e8b14adde4d3b2dd57763f45cba18eef852937c7b1d7a6e22e28fe01e1bb277d0b1e5322f0e87a715ce89561d13a01d38510f25078b53c81262419fcd06bc9ef96a9f507407b0b251f2c21dfc7ad3a46a49ac62360ce0f921ca399df80f90da99aa06e54fa0e9953ec4b7db1b7650c6a736a37192e124b160f8b0b11f9c35c202365697cdd5d74398bc4dcda03af8625a7e8c91ff7f05b47b363bf9306cd5c16be20ab2f066ac25bf3c91f3a60e0d118c87341edd20fd92f6af7000df74622c21b38814d22ff9e6e679f8a61287fcf01d0784fc2780afb1d513b39d19a83da8b5bbd4af78e4de01b0c71c4c63c371678e5e8b315b9618adecb1e83681b265e944a37831d6d531efe32323daac247d65ba4b5b0be2eac500cbbbf670bd6b96b8a83be15a0fbdd8231cc0c5ff68b6cea97b70fa5b14d2005fffa4a776c1d645b634edb9278acd3ec735381b38d6a7ec2fa297aacbbd8c6eee94c75b227daedc5b1bc98b4d1560c6aab17f53ade6e7fc72661424a3cd2ea5a7cbda43f99b9e1fe7b40fe5eeb0ff77ec7f638acba698ef183235968f6379da644382938f2d1059c3291f36d33fbb2390606f35f0e70c6a2963d39d34b4f615d1fb1f22741ca4872b14a3d40c917b3150e02a2f94d1ef41521fdc50b57bab92de2d23c580b5941967feddcd08b505929c2e6faf4395ea1cf7b122c63e04f791e7922e7f861b0e7479d8b43f542ecf3d0a6b0c3220b6b51356b0f7b2f955d65023ade30751a78519e0240356c65818dfe8ed7d05cc69681f8977108ae5b386dccbbc58b06ca38446429bc41e1ee281ad139cec26b4e2ab0535eaeecfbb2b36f732350ddf02869598e5c91fb9522d80d7351280c7f7a3d0fff1bb2aecc3c371cd9dcfbfc5f34bb31539429ee41483efa3a79435d0febf645233090e04f4f3b566bbb1ad2428c1d3cba61b036db51c22b84d8fa479d5cedcfa6d66986a6b2965102e96efe4b0805b43099cecb67bddef57def366f03549853c0b6b1a8989b2acbbd61ce8f0b4477949438e494ad601efc6a6a4a7fab3762d090da1b73110b6861e05ff40df0ae5622a59e984f0a9e183fd6812ad5a17dc2bbab9e07939feaf43c08bcde1a9ed8c4b2cb4d2ce678b56b136727cb0fd6fd5071d8bb377e90fa67374dec8d2266ab7c147f0bd5a69b67e40794d39876cfd7bb929a7bede19d7a5267dc5fb348dfbaa077ae07a7e859c6f7835dc0eadd6a09bf29745498b17dc297acdf20683dcd12a8818dea3448153382163128856030c3a71d8e12bebe55643f82edf30b7d74bc234c78876f89db9f949c4dd8a3553bc1fc179e
def S14 : Nat := 0x1270eb578da0a4d0
def N14 : Nat := N15 * S14 - 0x1f56faca7038822f9ab50823e9cb5ea896ce2b2e73cb3a03d02ee3449e0290a75c6d7c2b9c0c6f1440f902b40547a39625e9e0e52bd734df122d91e7295b5b7375dccfe5806ccadcd5995314720dc1b0d3e1f12561f09b413ef274a4b28477eb0c9116dd209a1a97669d453b0ae672c5111c792d928793da146371dd36c17a7b9df781bd095b8e031876ba47fb74ea3463b6ea22ef1fc2f0cd156fedadb2cf8715b4a6ef69390dd453c02adada2d61d9b87cd2dd300d589dec6c5c10787c4c516171707ab0e7e62a1be6abb85cbf21b16533c6f017d3d2f06fb7b20683cc96839802a0135ce541a7b8ba32bd75d55d336bb20caffd60e298121181a092eec8672ed64beb2b2caf691dc04ffb3c764fe5ab02db36493fdc748e5d75cbe7005c41f37620e13c1f75fc9db91e17a9d6998537626112ed5b561934a9439e91c113d1466aea63d0230facb63283fc856842280e0ddf2c81f9539361d1d67098547d83037cad13aeb169f8edd085964242100ee1577df7e94cbc44954bc5d687b42a7dee30a71cd5fe46c7a23ca68cfd1b8b25340fbca1768ab06aa8aea3b0a3ea22706b351e2854bc1ce800289dc918d75bf0b38158aa17f88313ba10c3a474e8a928a21f0fd36581c46e07a650f0bc764cf66c9dd89dab933b84bfdc80bfe16de34e311
def B14 : Nat := 0x2f0bfe94e3f94ee7186964a4853e24309d8869ae9ce409d8b31a4f7c0bd6d6d543a253ee61d21ded33901e563066ce6db915b4654bac14057e68b1d52c65e15d9b09f963d63ea1efb1f1c6dfa4cdacd5e018f7217a445f9db86f5b6862776741e1d06d1d552d19a6b46bb1acf25d2f077c58da94fb2c5537b10e22dab846d56bbc22074252c288dd419fd906246eb2e888d5e0e3a3237b974b63983a483f44910d7521fe9983cda7868cfcbea8367814266eb5087cddac8621bcbc95a708ac3b8ad0cd24192ead09615180e9b64ebb98733360ccd005126b07e90a02d646c8dea00b2b4573ca8d295a9f4166aa469ea65fbfeb58f31887f29f17a6ea9514a5cc9c8dafb6aa9a450bf736873ee0b686914c8944d98bde10e33c6e0cd4030a3e38603dfa98ef3a90fb8c24dd3d3aa2f15137ea1e66f933dc8a8334fda193fb58f8875ac1366b5d529b56d0b157ddf39717a85b6d0bcba363c813244cb30ca80518a601015598f225565a52ac30556fbbe720658e82d100a96a609a61205a73e222cc6e11647953e1bb2631b28963f1e228a0b8aa68b30f2aa66a6de9571a2c24197e8d4f048d6e0ec30255e8665ec1b8d36d06816c1b0679b8a58cac3f7d012ebcc3ae534b0e36bb427194e0b0e25ff6afa34840574a4a0837c1558b37df3bbde3e75db4222f946d86c81e3cac689ac559de621355299ca7ba94bd85cf299324c6d05a45158866c4bedd90c83a1936ed3104d4587ed7418ef847cec29751106d772eb800b3a8928e057afc17ab4a71c2adc14853971d24903d8975133c73f72ccddf1d414adbff0f9610d6eeeaeaa918a5f45830b4d6376a6b9042dba6d26758b012a75e7af119fe7e16666e92d8042a322ec0d708817f4e8ae29fb94c2c0fe749ae6ab716bde1b52bbb82e93a87ba5aa0d0c267413ecab7997a5613e55827dc887413d3159813fa0628b835cc6a943c5699548b376614c0e2593678c78b6b679aebbe74fb854b5de151f54d70cdadb7a3e8cf441c7e5b33341bdecd0899421dbd99851c8000592dd2f6887c7560a605ad2fc53974845372e0f2911c15e4ffa278c75b7c00e911fb5f1729462786d914f93722bce751f0950e0541a5f51c5c8b5673e339aa9250dba8806a4d088ae6179ab89a8ac4e79dd0c8e562c313608798fab0ebdbf1e48e4994f2c2a29450307ef9445be690b5d019f72087539365cb9a707a57898ad9ded9ed5522f1a9e57bb00fd0e0e021203eac4c787259c90b9b523fdc25b14b6ff746f0e1bf913edb0aafb76edc1b7dbcdb67c70d93c8d09fa0a272275de0c4a4e1afe21131dfa94f545ff26a1487b006b547812a0ed993b26d210e2d51
def N13 : Nat := N14 * 0x1795e808b9690 + 0x402433712fe0525fe5124b08cbf0b6e1c160d0f09e24013ee21febf0e4eb742fdf22ae0e6de8beb1415fa573b0058e6b1d0b7ed40c27d0f581da55635dd1ede4397a0515cb0602dcb377270d112697502f9601305890ec20f787633141fc4f2b2bb71b582bc825677615be66f7f56a6553ce537eb3f35cdcba30894cc135e8c1c2b9fa9ba9524b514690de41eea7af56543deb9092809e30998cc3573e060533a2d172f57c0c13801ef695305f6ba88a2b9aefcd34ccaade06072390a5c218d8459fa5c364c163861cc221514ad357123c80139e3aee215ceea7ed385fcfed2f4df9ccf84378fef9c5a598f69503d8acf2d8be9e8d7e4a3a136db8b521f46f9748c8bab2863d3124e920ab74323a329cac278df4d19f23c9b8a6876ebeffea126480011932e4cfbf7df659fd8f3f2b647016a1f89b36e0425c944dce8b429ee715161029dcf070b3b82e301b317f8ec6856b8de1b8f7f8caff59efc1f792e30a7571bd1eb3029e710ff913787f29405558a3522fc63d8e6d5c875454729c1ed9e6f7188f6acc26c341ac2b1b356e654158924662227addf69cb54c1077e4eb31603817888bc16ee0dd5139913794c2d4e93c584f35430105f33d394a76f014f41f0fb5a35a4f7129ee34b5fcf193a92f525cc9bfbf2ec1d32bf02eb84a42232925b757891
def A13 : Nat := 0x2114ec3bb144ec2c0f9eb443623175188fd3f01896115a87700ceca92a73a7da87ec69abc70777c8964a533e4ffc65fe41a75154712bc35aec779f759c678b957d1a06241665510a6dcdd463cb492408b15909173025962d10649a3ac681d131fc7af0930116d87ad2c249fc86dc7cb3344246d282f5a4a4c3443fbe719a49ac4dc6efec62010f155a84c7fe869a53fb195f32b19d674e4525d00e64a270d1386beb98b79ea182e25a49d519bbfe66e6298b531d1050af320245e38bd0cb51acf2f70967004be4581d339d3775f0d519da048c784d4ef09130482194e1e50de0e4354be14d65e56f3d17710a235470d786003535d305ef924332a22f006c0f4eb385cd1429308c15dd791f1de14eddfd29b42c504db2f88f7ccec855823611eedd922298ae42ccfeae884f59d71da1aa82ab76eea9eb7b9722b329092235fcde5c9764f34a660e58477d560ba68dbae091967a5d3a3c3347a9fea948a0aff4fe902b84e6c612f5fb316fa5e835c08e94d6d7c514cf7c7e4188d2d6e2e13b690c8f794a861f221d009c4779d416d1639e8108b7786dfb9edc137464cbfe9cf9a059b3b51e73c566ed320e66e6265eac6ecccbe42a66774316434bfa99cd1dbaf7fa014a71313de3b07dad110e074f2f93d05680ecebd68f576f02153b2234ebbc697d911e6367e947c8b5ca8515c56cecd01310228c8c73bfe2737dea112c53e2377e13703c45d44568e27075e2bfa20a0cd9709a84d06127e3bb68feefac7408e4676eff48595dec20e97f474f78a3431104346e4bc0f217bdd00e55de00024de38682467e66d08c529e85c1cb6b0d141e1cdb30444d075bd9318c0cf2ffbb6bb9f412ac55d7951940f10af804319b30043f1f59c517b1fc840dffd95a6d1dc9f08b7931dad1f19b2446f39e0934cdf93629f29d32eb89c8e7c5b30e0dc418628ad23eb866690ab0352f771f29884fc1e9c1ea57aa9c6e514f92f13732ae219f5f4c27fa9e35742f92d3cb2abff7cb1f9e340ea26dc9b2ff997b7ddeda6c7c8353bb4cdb44ec2e98bd7760d16e3dde7dd2e3d3c186af37f57fe8bf080e2de389cd94ca8a8a6d84f0d554d236f2225bbe4f565734c3132bde042add28ca3eba618c427c4a124b3b063a10a6d20cd44678aa6e75c8256e9e6b636f9bc00d059fc3c2772a0b35b9a4e7454d07b5afbd03bafe9d8e7d6c45fabf3ee0150bb8fe93ba2b0a50dc3060c8f3fab41ddb8702e91629067b9dbbe1f422a0fae9fa8521be767efe70704171a2161fca6f10407bae97c118e256476a8c717aed087d69d77d2de752bc9f8f33a9038dfa8dbec0e8db0484ae15a76e1e93a07cb82b840c918ca1c9848f7ac72b2052e0
def Y13 : Nat := 0x1d8811d78fa6948432d256dc74e10b0e32848eafa5a9a4e7cc0ce568ac6ed28b9b85156a836a218e26d4984d4bad350c56afa53cf62deffb11be6179b5ba20334a155793fcfb1f3b3202eba4f8fe8c26cb4d2f480238f2f0b4bca37891b9592f664759cd5cf4bfa9515896de9434cd1dae4471283f17e39903844456c0bcad5b6626e4d81841e0d59bc0e1b276bb67fa2550cfff6fb87ecad769fca8a43e31117999f45993b8d2b7b874d74efc44e570cf96a7e0fbf707bab07a61d97389d5472d40b3f2786768ea7e337d86d7b3c50c126dede2020b77ae320c9ba44d6c6c5785afb8ac3743d837d12e49b1b325b2497989cb78fb642b276d45acc667e8f6f5544d91cc9370c593a3c802989c0b6d7800dac51cb752ebb15aa39f4fd658def6dad3b58323c968c1d0654e1018ea8c25acc6a5d4992cba2a6c093be569b7ae9d5fcaa84d7de80ddda3d428ef70eb9841688c54f1ad076e6633ef9152a753db74b7adab45b8750e16ca357b5ea9c6213364a2b887bda55436c3149ceb6571fc4560d55e3d2419111d7653eb28635640dce2aab0d5d07438b1fa2142c0abfdb4562b32fd12dc7284dd0c7932876a7b780e050d29eb2c7f3d4731e8ef2fb8459106d56276cc6ab1b2a15953ed90f3032bfa2f2ee0630e28a94415227e4aa577601f00816f7f5fcf04932b1e012b52d8fd47feb04499caeb6911840ce00d012ff345290863b87008e7d290864db2c7550ee8ce85b6f4403093acc7e171af67eeb24b62a2b857ec2a7c08412e493b2715526aa7d38c3e7b48ad2a21b7f8a61dea55dbe4ed7b7f7aa7bf75386134e1754a9d8c1cbb168274d441a768aecf9a81960d23f2c4332c1ed54e2c4768cc5c445212730d57f7306e68a9f9e61820f7b0f1d703caa63f29a031d1f79f49d5376918dcc536b32587093493fbb869461a2baf4dd2a471b277f0301d7aeeeb9589e3578575b3a3eca56ae2bbb1eb0baf1dc6d9064fda19f56ea7b29a6f98b3a8309edd38d9a3fd8d854c2d8cc5a1894321978f8eed10804197b18510032ede4fa49c7c27841c1241405096c5a41420b3158dafd49e4fa72b276cb892da3a32a94685d521a3b9624b6754ca114a558a412fd6d6f3210fb3539929cd598e25efcf57fb99d7e4de7ccfc7f0bca6cc4d967f791318950e60e0ce097f10b92e8cc5036c089dc4489c6265edf8f7727f39ccc80b63cf5e31d5074b5ece8772860523149b89bb2d0b2694be0f2b7d8939c32efcd3550a9a1ca261a3907207e6bf4996520cbc6ddb8647a12dff6f23a8a65aa422d3ba1370629a4c817786e6e31629bf8bf40dbd3200faf6e98d38f962e8eec3992284856c256a57284cc1a87ed20b
def N12 : Nat := N13 * 0x12bf3e0 + 0x6793478025e96a2e2edfb6807271f048d9cd19cb9bc0f6169d9b14c44b952bebe027e72848433b770b275824414e27d6b08925da69697f4591b8a5e014b8867680713b71f57e304c41bfe7b71a46cf1b96008c14f7fbd17a4d0520621f615ee191b585a9b0e31784033ea2b614cd19ea8637c9501b35ad2405be4fac76b19f93a26d48fc5ebdc113e1bd18e3e6b72e3d2cd880fbb63d2db2742c19bebae2a7fae59f16a8348cb2ee126afff96934a49b2350857f8106287710d45c29ae0f5bb7ac1bc4b4183b10ee0ee1b66a12a273c73612fc3be24ae042edf7bca355ef3c61e8020ce5520ce44b245500e3b9327ec620046d3723746c1d5032f6a53ebd0664018cb2ac9eeee30e1ae9b98ad92b6ab9b664d24fdcbdea7657c2320833493b75fcbeeb0326ca501a697a465228628589a26d2d6dab6de04c22bc38336792ac08627cadc2dbaaace160ca3eda2637e34351236b78d2ecdb619aa83a82a8eef5470c69fc274a83bcd4b116480aca15dd15efc87baebe48bcead72692545063465d5df8e20ffaba53f9a7c6e067804faf5ccfb864ece609743bcbb8eb7939f92bdc0a1729930f3fd6efca3602d9a1dd969387426e79f8c10b701f396029d24cf538bf3bc5e943c0f0821a3effb43026058ff788909d3063a1f1522448ab408c72fb90e3e99c3285
def A12 : Nat := 0x3b7fa6e1df55cd29845784742a40d42dffaa7d19e9cdc54643284fae55bfab905b2fb8027c2449d130bce51a3b4caa105bf747ebfac986cb15da6444ef2df450a38a88dfe8b9bf6b90af76f8d53bad55b3645f322244754bb5a190c021ee0fd4728b63a9e40bbfedb6307c310041ea123e069d4bbf2af2eb33d9da60b465d8e51f0cd954c5ab1eed1c4ced018660632671b467a65887f7d2feb5e6ed741bd458af1bdaa99b3872818b4048b1c24b8a9a945a11b11d67d245a121fb5236fe108549f1eb51b188530ad198e7287c161bb0a6cf83eac76da897d0d491226da336c1d702065128e3b96afd7e804d7ebb743124a7123b784e1bd0b3b5349496d56005659471114094342bca803d052fc13f150fe61406821276137e22a2aceb9de7355e8cd87edde5838b4a734826df29f74ade662ae69b1ce08eb0ffd17c1d35b42ee49b755cf9ff53797764d1275af7cc9a4f8e7ae9308a01ce61cba336ad3564b2e2fdcfbf94a0f24e615b0cd97b494de6a88da076b4bd5eb894a310e8cfd70061ff1406c7235ac719932b4c217af8ba9b6585891d37acc78ccd16455254c4a55a9881fc6055f72d998f246cc3209b44de5ac92170933c036d06779d75fd14a27311fe2c48ef34d16308a94700bcb61c2c6a362da0660e87d74b5ec78d59f236affb7d164be3a6a4d09d65d26dcf85e57d4005161ee740ffec2931cfb8787a132798bbb621ee66e2a504cba7ea6548622c3c9f4fcb896661e68974fc63b909647d2273038688bdf5bb248b1053535ecd5f6d966c2f4640cff7a8bae3d1dd1d86af25e0e6a6ff63e1cdb7174f4d26e7ad5cfd7e83dd0640b114645187bf1fd530c0b3acc8427329040425a21451955ff49a79475f3591f95f4100ea257b301edd53321851fdeec1c8928552c358aca2889be17af04ac9d334f4ff76004a0097c21055067029a59046c5f7a1f123de948b84d7533a262c98931acd6a13c3cc4146786ec1255e6e81c686bd2bd1f196828af38a38bfc2c140ca8c3a5ef7954c193ada44f41da489107ade00862b238a6e4fbfa918516cde1f99b243e3ce039b6c01f3e5868cefb4261976f15bc564bc961549b2086e9e8fdbf33d8d38b9d021bc1a9641f049f0ef24e9f2677418f2204d3ec3d35798833ef13b0affc6fc82afce020d69076a3ee1cc4184e69231272c97aa651fb2fb2676be5675711c0e2bfeb00525c91fd5b9b220ed3aa3009fffff06967f4112644f1da0165cebd9200fa730fa1f3e115f86ec50b25733d69fb4a0072d0e0cb0720488a7e96724ae6a18b6a7d6e391457a82212044d5161c52d066230bc191ca45d537f3122b7c7ce7acb17f4a29903d7ba74712a494550d2556
def Y12 : Nat := 0x2ff91606740c8d627c2eb8a2c0a3ab10dfa00054dcc1e583f4689c6284d390f5a8ae72cecbd4750f25db686a3007cb3fd1c30f625f611dcd6aebf74b8c2b9b83a1ae838e4926c9424c2a89c5040fb4d035fc1d6302c80cd7ff2cfce75126bf88c14ca380b17b1a3e40c8d457ae5df64c1e1d8a276d9d0bb89a61a0ba8d35a9ecdd1c3d326362112771c98bbe27298a0aa11b94c3d2a6741fb04a82865f73f067e07a8f09f7c0661cea4437db3398f747e59f9237b60a90520eba056828fde1ef0cf083dc9a0ec04405b8b658bc962cb73213dd74110d57f92257f4b6f8f749e79394a7cb1f7faef8e25d64c2febfba562ce247d7f0a92c6203f43f2aeb443d8e97a9a51bebf16b6a182c45aa719e5d5f3cd6b7634aaa174c64c796e8926cea2fdbad97d17d62c234de3899c1ff365a2b7b8ee6cca92478db2d340b6ed212d3bf6fc763fc6bc420bfea8d1b01cb19a1533be19fb5f2bc5b0408b9607c495ec8aafb5067702541774af702975a248a9bc730eadb8003656e5a0b4883ee047c3adf75d3ae95564ecebead6b799858d062f3ef97c22dd5623a4e6802339ad03bb68b48cec7e2aa4822260f3057616dc31945b90b53eba2aab00a6ee450efd50d349fa259acc88e46c242db0a0e65873162710695e5b8fca6990979d7d4b1c32cb1c1d5ef8216520f84263ee56e525f05440654b57750591aba54fbe30317f6d2d1679396c1bb19121a47d6ac97bd039ac1ed0e8f78dc0b90efec44f50ca257f93c0bf7bc5481992f839f5953d382c8592bee4f91aa381fd04e1e590398bd1192a49f9230ec47f82a1b6f854c764c0a52899a87c0f8345fd254d60bcbe746896495ea26276328467800c3bafae2f8d7d5b8a280f5fc40573177b345d53d8973cc4d326f1720a8bd24d7fc5c345cef7808bcd7d7a8cc56917b9c8315c8e0e4cd23973d3ccbaf10a6dbbec334c99407c3e9f5cfb4cf18b2bea39502f8e432d00e5f1f126bfdcf88e2bbba0621f8818bbbb4c33843201f30061df19bc42cfd039dce456299ac6400829b90655682f105c393441a8a6fbcbb950e0739cf36926b5db2f44903e7f69ab7faa3508982a9b041edf736ecfcafd731f85d535cf79750962e56852a3c7e839003b8ba3a4d472204ff4bdcafa4deea35c4b34a56820e44ad341edd50d97a8e95e383a2daf27c97c267e1ebfb945a45b4d4d62959a5629ddabf247d3b7aca754d227ab646114d800f40b7b637f6393a925e8bd724e680d1ec6715062e7b09bdf1cbd2aec08455bdece7d742c58b500593367b5eb6cb5e00ecf59202746fd3ec56dd01416a71670a31d5b53ac82f4b4bf9611ec61972066b84334a0f8e1dabe8ec1f2637204d1636
def N11 : Nat := N12 * 0xbd26a2 - 0xc652c5850e59ed5bea1c72b72fc4cd060abcc75a748db212bfe4a1c68df8e6925ea93a3ecb48502cc116cf482f627209983f71b21bc00546c296528f25bd05c3b6b6c6dbdd213c40339b9e88f8c1d6d0fe714086b4643fd7e5ea686a97e2d58d72f15214e9e913d85084387ce4b493fb13823f11168096961db752c2330f1aea435c3454739264f074635f1c4de4ff25f60f81cd4b8d7fa4935eb3ccd436386842fdf3139b57704837474d643729230dfa3ac923787e8efd1f253c1c6e9ea8747cb43883a395c981dcf32b710f21966df093dd68380b40c16fa256c151c9cadb6ef4b53042908b609e6bb45bf93cd64f419db30a8ad5686723d1593693dc90dbc63f6a2c5aa57a5ddb0d4eae69f94a41d7721cedea25c5f38934528cf71495ad6e5726d2ec0ed584f9f2f82457dfb4d7c3ed1779f743c0ef9c80baeea38cfd3a7274c89d1e5dbfe1190281677256719c661ab532d16b2accbf30ea90b4db27c5c33aa56e9be0953d0519cfd7da8dd192350068fc0dbfb23be77b43a9704c3a4e879aa99bad56c0ffc265c5ece98b1068d257fbb73168cf6145858c73f6ccb8113d4cf1800f616d1b6de4fa74625f9dd785c7731dbfb1a8ae39691ac409524930d79f43ea00aad4b49427acc5694637416715d6893be521a5cf683c068af785365b66a9c93fb4971
def A11 : Nat := 0xa8b79e6ce98886feb7e17f0020c24921edd33d5507ec4497dc06943dea8fc071d4407e33b48db02f69b90208cc95144200d01ad5c8a3f539df37a775bb3841f5bb00c48653a480ee0e6f6e84f1a55b6711f5e178b52812226cad609aab9cceb02efe6e05930164f506fdcaa7a1199bf3ef9d189ca7694fe081ecac9676a5153aede81384cbe38645e16c10be7ac5ad0abd2479067e97074b52c32ff92d9496d7c9e90d13712ead471868060e24f6863b8205bafca8b06330a9c97c40079debb89c8e53f3a412aa78832f25c3e8cc29d85d358a80f05c57f62bb52831679ffc528b51dfa155f731b54283253a6e0387bde5ab279811d99739cb030c5ead337fef21b3dbcfdffa0b91737e9fc41a402967982e5ca7407b7fb999d317180b4daa97547ee90646aa1e3cc9b730c9bab75f55e892825dc316475ff695db2e7748df28e6b27815761a024088c2401acad5ad027a07f57423bcfc7011efe6396714c0ca0f956168b903229ab8316e1441d5307bd90f28dcbad3ece09d58845bf1fa2cc9916af49860b463b42476ae1f1e52179bdd3789d4ae8b96f0e4798cc1bc5bdd0c87b23cdc009f5589e3015df8b0f7fba9e9d75562e11300cd2d8850adae923f1d50acda38e97900071be4a5637babeca4d7b873666491ab28113d1dddebc750086dafbd755e4afe614705830795f2e3eb6f1b8ae9682bbee20b384ceb4eb5c93f9c7110356d51646cc46a34db2381b6121b3f4445223d1aab1190aeaf6c551c3cc61a7ae367a82076db71edad623d1b518b9f6c80109110e32f71382d9956ac201e8b5731ebb5ad0dd568c11a204dc67d828beae34d0cc1469d63d2a4b9d0fb8d5467e5c06eddd2c9584a65737f80756942aaa9c467a675841b9a57b6bba12159b0409c61407f3da6ae71f47faba1b2d74e39250e94ac4419485e68c7036007b898174476f67566b3a9b485618027d9a7b9aa65d435186c48030add5d4c8bb891ee42ab3f34088af97aea64e6fa95acb9d1095789b3e5150424c1dbf7062c3fd4570209092194cadabb9eb1233717122b5fe15a43415124fbeee10aa9be812e8dcbafda679989fc6e078b79c55ee903def2712f9eb0f6ed0fcd7bee4062be80d228efd4174d146babcaa4e49414cf419d15c50eced206a80b690ff40a1215ee17686fe4cc8b72a3cc7a5b4a0eb541b642d2c79a2629e27d013ec82556c8192727828cfd6c850fab59331ebcc4e5564f4968fc4026f7ad573cf5fd4aadf0fcdfce36c3ec403b8f13977f83698a3c23c25788632218e1795ba358e7d34f74695d3825ea0983f497a0136b4752428eac2e810dff99eb0700da5565598984f43cadeeac0999804645d84696ab67fc05bc0
def Y11 : Nat := 0xbfa7ec70696dd39998f2b9a44120220af1798e2c84b5726424a13c126fafecc06830a131419e8c6636a3fca5b7ef9ef856cca011c2631fd7cf203e80a6dded27097c47656fd91134225feb9e68f90352bf31098d9c58740db5d5bdf50fe0b50437f0ee436805d7b99b042fdf7a8e4d231d45efa3de9506eb5560577d54b61d04aaafa3839abe7f548dec501156ea53f686617144e55c9ddeebf18830c09b7d3d2d5ab8061e8b2e87f102f433696bbebc05ccc29601e2b30733e064af98d3007e53dbd26eb5868f7d0a5ef61a786a9898c437d7371d00d8b2848b8251405a84d4f10c625c7b5893ad4b3534dfac608290c478fc469a4abc648b87d289dd18cebbf120372194df98ec67f09eacff27bdbe38158f842174a728b1c40c08f99df4eec606df529d841af37ef4bfbac87524f8c29f51f673b84a0d636b10a07c413a9b2a7fb74206d999002e95494a2a2af8fd7fad9286ba8cc09d15ce7a9c5ff4f8b70a53d8d05fb24e72c9a43f886ec32b6283eda48d1ca433451736a97868b6436d0540792768baf9d758fb816ba5c4aeb22786cdc69582d878916b30e4b0cbe512cc9e2d8c5e6e88bd809be8a2ed377da00ac31be6b97e5f619ae801a6d37cdc1852facab83ea92cf058764321d4f115459f93c179ad0acf1abf0f754532e595b10a65f3327e58e26cae396907ed4d10e56a6178c4c2fc1652dce7f6de5bf0dd683a184b15f36926a7c94b5b2d0bae8473921403dede7aec0c649ebd83bec69a22559aef0160ed4d6e612c112e860ea8e741b90c3a452bac49a54bbf44b4dac36bd1d240f299492f4de7619283c0a32a8d7b6370a731e18e5184dd422d475c9892a31772299e3e44c74d5a908def9e192e6d9acb9f1bcaa860dd84db7a73de9cfa27d0cc7993a24abc777d7a14b796aebc4b92df0436491b0c79ac8ecd4c8b24f7d2a2d8e965325b880260956fd634a7ecdaaf4a5d9683b83adc183b80c134b6caf383e3dd95623ac7127c37c1eead6f04aaea2b4090a0132d13d1facb3a1272991baa3afd8a47fcdd60cc51de42f611874075244e8c412829c6625f352ccf515acbfad0b562b681cdaa90e2fda4c118bb6ea4c88ab344583d84049774af515ba7edb847c7f25d4ca8f29f3e92227055a7ddd59c62a5797fabc71c5e2128bb6b298e8e36564a3788f7eb1c594d153d6dfe4384b7c779e5691e963372aa397fd8cb837d46d0498a48ffe8e977237c2b5f2b77234e14ee4e3df26818516e7370dff2253887a610836ad7189ed2ccb92cc63712f609bb732f7de82d2c94f758c202ddae21a2266ef5c6df6a54ed8f578e58818fc850e4ebddc86029d5465ab24cab17d9196ff7aec517ed152fdde7ccf8e
def N10 : Nat := N11 * 0x4fa + 0x97b875d074d0b7cd6fefa838f4f01ce682c28867b6b192508185b2ec7836d71ba9729ebabb8282384113777fb7247d67993cc6a6b7e6260b74d6b4f5e67e61184a4603c9f0b978703589846addde188b14c84380dec7f2815e7a5e8031d442cb373e6148ae30d90490f36b6eb388e893beb61ece663a5534ce13b8b977e9072c8358221db72ac43a6679ed8988ac688cc45b2ee6a462f51e9dfd94ec102f27f77ac6ae956cef5f1ed6beca19b496f1a11829a3ee153e05e6dafda854ec7cef14311c3fa02236a2a03f06ca74f4390a47991be7e218cf14e8c4bcdb61fa46a138443a04fb81088fb63761755756398998e2956c565be4955f1456ce1822d563af76b30b4e1cdaf856e83a89bfcf9820596764dda6415c951888f1335b0511c1597721e41b64630c5b55cf00134c3afb20db23b5078a47aa765cd691f0e23882412b6acda10eae46580148051cb528641a3375644b71833fef4644f1fc9ed27c00db6400a5e2383b4b68ca4e637c2c893b9c3e6eebbb7632e5d0867833e6cdc88e9cf817ae75881d507bd4b3e5c599455a534dce6fd01b7898a71eeaede7678017e6c272155caf880eb5a46f72511cb283bb6cc53430fa597ffc462b2f9f732c7faed85aae9e3fb33979238588c446948208330c5e16f51fa372a1595fe1ac7f203b5aba75a55233b
def A10 : Nat := 0x33ce994b32266f8643a13394bc7050728df3a340b57e8ec8085ecc66855820429d3bbff8fa7a4693fe53ff9344d34755f5ee154996080f8e5923e6d2ce21d3e82e4b2fb648e9de3e7e5a97e9d6395ab54970feb291c74ea94d9f958dececa566d6d34b12568f9bd92301d76fd5ad93ca7bf1dc1bf937da2fa04015350c328f7cbee0567cf98bc1486c827d5af58c73c5b1e6e7a3bf075499c337c760072c71a9280522ef392f38542da0948ee54e484431000e00838bbb76ba57d5afd587b50085252fc1a2e6ef69504bd92cd1ade5e00de40a7c213b0226f66eb0ec470a9eeba174954d79872b20b8d57fc9f6da1ca7f84f12dc9d991f8b106d320e948c6bdb85aa92e879539c8c0c7d0c5442894e640bdc690a50aa0ccb9e4beae5dfb373de1efcb0b545cfe92b5d01194d2ea6613083150625cdb0c7df8608d2c698c7995e43bd8a3d624dd2c6ace6c5a874648cb0d034607e0365338e1636e6093e0957f05c0488989d82279596dcaa6a358d09b490a7eeb0e601cdc36f248e3c58a71e5b30a56bc4ec9b1d84958d6e525e5a2d87e9e79e1c47f5c7f68e2f42a0e87cb4020af94b6ba788b89f568edf855d4c96698d4a6d830fbc761454572f68af4b161812382fa9be36be12fba4a06c16ae18db73cd3e565f6b816bea4d3f4fd08b9e2a3f99a62d7f01215593f856b87a0ec8141a3471910fe1ab7741a353975662b50118f977f781c80fcd8eef7a6c91ce5eca7e0a1a91048c98457f61d69f7650363e39202cb80f85b946a262689021216da66221c9a1814867f1622085991beccc0699c692027b81de20477e31cc4131e0798cc6d09f6503882af2fe4fbe4741b0d683c92c1460b2f08b41219289e29e4b136f985506ad406f759c093ff0ba42929f2b933157cb7dce680135eb109d580a9779c0bae8e21a5aaff33f350977a1dd23f7fb4657cc63b8eb90ebbbc251d93e6796e2967a38141d1a16e267684e46d55cb587f811bab17353e9674f289a5ea3a04de1684cf9f7536d75f206181970286830d361a89e7c896d16c65e63670108d13db8989aab1183c3e2417c0036e45c38f4ac288dbc3907272fb1513919319f2ed6af5da46ae222888b62feebe2aeba27b8d756925f9011f12540ffc508a4f8b6a3aaef1bd90acf9735e38290542d997b3e4c65500096f929177dcba531bc3566df1aa9b0f1461ecbbaff08c1059c24b7d449e6832b9b8183a6bec97b1f156167e32c57caddb325b4c1ab5503bca823aaae877a23c7aba78e41c331645d3845652b08c61ac11eb67a3ddef135124f466de36a87423eac5cb332ab74c8108f2c4bdf4f403ad446be42009535cad5edba9e0329f7cc2292c289d019b27a477f7b92
def Y10 : Nat := 0x494d806868c61b1421a8e096abbeb77fbf8f047e47ffab7aea05f6564462f7418682bca6cd121a257ed3d162cb91364e7b4cc10ce46b40dc9a51db197bda8733ba323bd98a615b1dc1ec6da7833298127a7b32661de9283b4d1ff2f4295e58b254c0ced49222365391bef065bc51eabf6ea73249d474890430369b9ddbb79c6922ea84e41ebc73b923ee44e18bfc7bcf3f33c0d5c849e4d65d06a71d9992b4c7fd825a00f0107c94eeeb825d4f03293f98d9a7018bde5ccc95dcfe3ed1de6a5f70952f5256c912756d00f2fd1d33f6eb97c9ef33abf7070c79ccbdd0496f785be744b7cb57659058de154d6574f8ad464f036c24c733bed63ae1dabddf3c72387cf8b7d73aaa060bce3e5169a15be12ea58256c1eb9fd3b7c889f8adb55d527063809515e3489970d460357df47720304a18e04a42faaf512d3817c90ed8e05843efa262b9dba7c7a10cc72bb1e6756ae4bba1439400cce39f545b79ac76e0973ecbf87506f8039e178e9121d3643c489c71651642dc723c2577f4a72d778e6ceac243e321f8b1ce0d24aaebf247d2bd165565124558be66062e4496eec398c6978189a72611b3b55255e121b3766d5e5b1220c25d4ae86b189408ce720d67939fd214e3122ce2de97285fd98dd26fd48e0df3a96aac1a1d600fbfe7e8ccfd18d29abd44f9ff5414c99a1dd71fc215fb6d08cc00c2f6fe07a818f74bd14596ce3ba4153add8733c8852a3c9ed37b5e8bdc2cb86d762209e44c9152b9833282e90afb7186ff04362fe7697e839d58213bdbd298e752087fe8beded4b6ca4d690b9129a2828d26ffec3cb66b7b8ce713aa54e4e82011896159502dc6a02f3b6b479912525c8e4602db8db893622f73a89fd2e48e8f336ffa4f77368e26f423427f3ba3e52e0a1596776063cbe4abfd80c766545018e3d24fb6de517acaacd465f8ddefc5d89b927558a2da1d4315730a541f2fa1dd370307ac32a0c6da304f26fcb1964050241b2a7d8c1982ee5232d1e200367bd16a761ebd409547768a0c9cc840989ec0442cb31157bdc09ec5e95189846806ffbd264c8192ece88682ace764c13aaa7cc93e7e98cb941a2ef92a4c9c0dc29ecbde81601517392c0f625eaa0fa14c710cd2df0d00059a6f306c5238c85959ba444ee4e796ed35e70d5025cc1b505bf679e90466a3eea03b920bf5a902658a8d17c400f7468f3053d75c129cb3b84a85163eb3d73ed51c767ec3ce2cb8039c4eaad0840852e4a588d5a21a649450977e80de662d473e5c6aa7d816636baee201580db94fc466fa8759867926ac4b9fc84cacb43598c36e326b8faa55f7083c5df61eb433b045f62855b9fd5872721b8f5346f17d2d34a025f82e997d04
def S9 : Nat := 0x4d161a62152b
def N9 : Nat := N10 * S9 + 0x1010d21b907f92ecaeae59207bd07d654bc3c6947e381ea3ee5288c04ae1d828b14ee80c36aec24b731fa12ad94fe661940d5c9e48304386189620816cecfb6fc0be7e381c7963b5a24f97cfad48cc6975aa23c91697ae5676095b717bf6f1de5d89b8aca7f14ee1ef274552cd50d69b8b8e1b8ad42fe3bed81733f3f82d9535350608e5174f15d71b7b975f949b7c64cc48ee8831aa02d162429c87acec689b1fcaeb167610267ae78122a4a404f849dda901bfc7a864c7c2c8fa4161842dfc911fecbe40574af95234a8cd43a97bf2260dab2045c93feb8d974fe05fea2ba5ac0185384c608247226bd8ac4bb084cf1f12a06549b07905529f6ee8dc82abb0b8bc8730f5e0b0798a787db08cbab9afd14cea2edb2dcc3e512acd648b6d003e17b060795725a1b8b8e97d7609d8109d5245e6ffdef18108ae04f278c058bfd49241c1d53dae0d2966174c71ddef3767b4a039edf8d48d604c04da86ba58e4a2cebd959d19f7f7c83d6029af14d543029c988d24a13144ca3bae7f1151f205b2da41bd2cf0922031eda5a7a8eb77ef0e7e37183eec6e4e9a1f343d958563ddf1c3ecddcb87b7218455cd20d82803c3e84d54b297b08d2726572dfd1bcc3ba1a46d44fc42fe35d3b87bec45c70c69f76bdec675171bf7bef41658ee9178bc547c1bfa7c2dbbfc05194b45e20
def B9 : Nat := 0x2cf238095f47ba68526b1b5a38d958a4153178b5d0f0405ae08ca1b8fee7f10b07a2cd093c6851130606f51d221d7f0a8829a03f4b68a79e091a4ee8649fd8b89912a4ca6875b93bde56339470e1e87944780a42aa3ab0406eca3293790fa91b50d601312d8feb559dc38cfdd23266ea5c7f257cd4cf9b852394301a4afe6e37edc54b0c27dfeadf913be1712c15a68c25fbf0bac10ef930020613731f9fd1a2794c405e1c66967de47194b0be9aa452b225e5ef94d0ad6b0ce273109acb90b0a6264946fe66b686b3c5fe39b17cc0f3196a8907941394a096946a8fa0b9b8705e44386fedb3fda90c6e8549facdfdd799aef81368aa6c44c99fbcb8b0bbeb264cec534f57870aa5d20cec4669f24c25e217bab1e960a3df1bb788f9530fa61b068e8fe6a35afe43f116764d0379ff9bf362209d6d2390b846373868036960ab4eef1f1bf4585955e131838a44a4460b878e8865c2e216693e324172eebd7084498c490299ee7111d8b0cbdd74275ea78aaa9cf255cbb98c1eb7955b76a8cd9cbfd12bb61b1ebbaeb93d6ff7ae86c799425005c970a3e993f966f5295ada0f37ae235d6b86051975f00752a9fc3d0a1ca8788dbf9dffe1af6f41bc38bb2b7eb0a1347952438629aa5c181711e641b2d51943761275b24239fb507f8ae04e91d543b7dc839c466b25f26ba20c9cfd9bcdddb320641f1ec1e7aa8b675e4f9a2aa023526613a86f6121f1609da53df3deebd3eb80165be60afdc5210620e58b6a338fea5c59cd20e9d79f04ef4b4035082fcc2217ace47c71f686999349de50f6b31ecdd868d90b6da8088f6eb8094d69396e6fd909d06d8ceaf680d6ffa05dafce6cf683c2d2ab22a549d87169d1049906fae36a3b0c6342421d4f7377b42672254b0aa8027b55696b109d236141bb818e19f23bf6b5e26f58377d1b8b226c2612a51052b6410af07be47ec99080d7d136f97c7222c8f0fd59c86820ce336fac7a10194df4d739906aa224bcb14dd41a7cbdebebcbb6c64e52822d6e0da2a05d2764db37a03b26face4a2166f6fc54ba04e6dad7766a30f66d63486d544261ff883ae6a6c657f815aeaa907073dc81e661c172839fd5b2de71ca055dfc17b5d0ba40b0682d4ede5ca729c8b2554dafdae22e6b44fe0e88c0498bf51099e5407963d523318bec8651bee4c51f0e5e422210b894bc95f79afc3d17a06aad52a8b792d4977bd5fd853912981822d057814af39ad517ed33d078dc588a77987a6583399fb3881e2aff40eb899042c2a2957cfff4d9b1ae96658354f4c8dbcba8216611bb4e93e7fa158f18baeaebc914b0fb3de9f4426b00aecaa0508b16fd657e9d002249ec5b6fc137bf6db75cbb9506cc750840dc75b706
def S8 : Nat := 0x50fe7a80060a
def N8 : Nat := N9 * S8 - 0x8a5c9ef89da8544669bbc34f91560588f695bcc5506ee1374499032f8407e151b5466a0e6c84d92f6a695ab7d470860681e3415121deebb856f31abffeb73719e2d619391de4af70d7497a7f3d50371d3cfc80febe4ef55e43133255fd785de55615162e0c2067bd71112521acf1475d0e8a77b32c3c9c2afc3624aa6725ebb2f0a32d1f5de3e6afcce60b00e97f7cda0b6ccb59ae484047499b484944e8bc1919cd7dfb04c5933a4c1fe3c8d26be0aa38a2792695256a5c60879b311ff0d19768ac2374df5886e02e3faa178769272e9cb108d50bf34e9db0316ef67d11f74e27e2d2db242557d76e35ccb6e93037235b71097b8dd8f52cd8395237c88cb757853ece1995cbd23a64ffd3929a320f815307a34bee59700ae10ce44e828101671def794d8b35fdec9304127aa9b9d14c30f24cc4bedd22bf54f7fa0eeda59c347db8751f435c1fb38ca73ac34d0fd2b45655d905d8f561ad5040ff0ad98a06f90bc4ef6970b5f2695370e3846a6df30dbf809c3a01d84559ddb6a0efd2187a27beadcb3e2f4d59936ebf1bc0e262bf6aad18867b7b974db276fa5d65ac0c41576f675fdbd7c3316f822fbb9cd7fcceb855bf56685691fd64744538dba50020578d1d9b3f20b70606f072a80872df8e3b75638bca2a94a0a5e93ed26a2ef9d27727222760f61f5693e4be2b346d53
def B8 : Nat := 0xb7be771e0a1cca3aee599684711b6a8071bf56612cc0a5c042bd86dbecf9e2653fce41b7cca8f31a73972aaca4cd126356d1c76fdc6bdc2e30150cf3ebf3fab3a343626126a5d0c09e84ac497bf6226686c06c40b22a55f1d58f5398e3d16bf1cb077628d9e1b205308d49c48a4e418750673a0f909382c0c58defe444a97b09a4025d45b036e032c54af5921e7458dd9e52d4357ce1bb4536acfc4b5df20296f52c10469ce5b86a0b70f1b09186b022cef20e653eb2b02964a012e00353bac7e6746b9f08ae41318e5bccf8316019694b2c25dab5e1c43ba0c342ff78d84cd1802eb61d41b8c8f27df8db9c9f5224d7ab01525a4ae0d422cbf378a822cede449bf10c430ffe8607ce6ede7302cae57bc7ac817d94ea8ca5227797de7420a2dafb8058845093f14b5c18937b0330436dde371880a36fb110761c1c6d1796f849c92ce3b608dbcfa419761a2c0fb0ac192448d161cc65e56a59e23bf3e6e2c9910d6d7c98822cb19a3cc64a37dbd7edca70778dbb87a00fad3b70a19552d954c158ae339ca96f39f1eba4c7adf8562d8a1f136c40ff8c9eb6186fc66fa11aae9e33c4d52901086239fa89fd9da986326e83b39755ab5eaf3d6d2d8f480694d01073ab7bc3170067349e03a1ae61cee0303ecab1761162c12b3d379dbbb3a8ad48c03d5dd0076a467dee3389f604bf50fa01ca5c31dafa461752a010eec7adf93365af2c60193db76c69edc219d97bf5ee0f7d864b1850f4d4ff77d0173f80be798d5f7b7a2eb4cfb29bfb2594c0f3894453361c55890940faaf902d38055f243e8f78b672e7b58b544125be1b9361b613a2548f2a6d28504a27505b1814ccd21e4640e6bdac52de68bf227f43ba3267aefbdd8d5f365c956a48f9fdb8542e6b86bc5c13386c10c4ba97c88c622d8ff2b2b68f728a28f3ac545d25b1dbe3af295c54cc050bd9528f52b75f9be3676abe8921219dd80ae84dd710e25b5a77845716ef11b76951390346d22a87c310c369796166b5f1ebafb6f6e7fb73196e752372511725c0718e3d201c660e61f16947fa4e7429cd59c201701ae08ce3d172ed7b77ef081fb3e9e7f2e86c899397dabb997612349bdb08385b7732be1ff38dea41b5a22335d53e83e46fe4bbf69d12cc1680daef322808606f9b138569a6f915845dd05cab88e12545a4fa16bba3c7e17aa1370972a40d1c77f5fe39993b32dad7735e67bf704f8184f1802e3ee49807060e2278ebb6d09fb6f85b182c9356556974c392ff87b04ada850775d23a00743999973715e7dd9733089dece38789b05b0e10b30177787ff8406a21bf45028d3dfc00b0c40718f45804ebe1b3a44cb95c7c3853c5706835b7b320d740754e9a5f8f46e011dc1e3a700cb191
def N7 : Nat := N8 * 0x97ad9aa2a746d631 + 0x64d7d60daacccd0c08e7c857dd62d46e32a9a263caffdf55132f0f08ba73a278309377a1da88629326e07db3dafc41859b5904f86783f0ce3d25473525e47a8991bc54e42c33910c04dab9d64812f36a3a5e8f2e90c48a8e5779017586cdcc448486d7846bd06a0e238824bedbf2cfcb2ef248ce77353d264cd0412d90ddadbf1762b25e11e94d900d9e6a3d29cfa5e93971ecd1ce85ecd981fca0535f2f33f3eb160f373afa2092916ff877b4e26a64c9d68086f206727281bd7bf4d1d78f03e33e0984c011718444b67e1d96cebf0b996092583be04d45bfdcccc09c31c89efb54d7b34fec2edd3940b31793e0a42864306a8965c45fef89e0b34da7101781a87729d4a728c0631b1a466415a3ceaf3e500b378d11c8a72c6c389dc7655d2f70fc635051a06c160c590caa66c431ad5d72474c965a911050ccd79eab960905086722855a3747b027aa0141e22ba604f3ff9a65aa76f348d0998d97e93e700653253437535bbd09592bd64767e5db50c670e7873b210d307de2532fcf942bc97257d445e655a1f0ac22b4687016c07d1094bc979917a103b304428b26536dfd63b9e07e2908d8aa2b8a9f3c6595b7729d62628c79317cd399837b0e256175e95b1b64881b0d4bacc0aa919b355a3547308c118f17b666510b2ed11db1c7263aa6ddb8f559633e67bcb344d197b5d43df84a
def A7 : Nat := 0x9c4a2fec1da0db02134007c10d122f9162844ea41a30860efe5d7fa0d1a1c0845dd3e635cff406c5ec966e25b2b3476a081bd30f72272da12bea77ba5ddd0654ad2280ce005fa2c449f789fb765481cc94f80caee391aa859276622ba8ced261df6abcee9d4ca98bab2b884d6fa59eb1c00a792a009051be7c4248976a1f34010c7d1850ce9fac2612705ed50bb4954ffdc4f7726ed13e2b99287ad562bc89ebd1d2a06718d9bea60156198e51aa13c93085b9c5abb8361723dcff70488d80c9b3eeda914bf2ad081fe972f673588474d202d6ba9d7416feb825b9d7aff22c0117cf10a38c60eea6291d1f367e420cc0c718786882f843477f8a07a51de28ae16dfcaeefe917385fcf508466b3e2a5a66888fcaae4dbba494e64950cb09f9ece22a599e7cb12f347ab8e0be770eac09e3f7343e0a16d56025f9589291078978142575497c73900a550c23a2fb8a85bd92476be5b3a2f8de21aba65d29210d0b34b3ab0eb9b0c9968c96797fa289a7cd3e4e5baab6be3954194e46993ecf8fda3010187a922bdda22510eaeb237fbc170f8ac849548f1b541a19529ba6cbc0ab0590a8e65711e8ed93c42cd6e15fbdcac2de727f3b66ba4b9f5080291ededa26b8703f6231ed8b1e4a3e9e646f51a9884df591f002e14cebc2b45d545fc31b3f5b3730f2d6581272f1077ba9f4a56572d7a66a6f12566705a50c0d0c92d4b982a258a4eed3db1f3ec3fc0704010fb41132ad7cf6757e310af66ff8f53212f3fb8c63811f91d81510e3b91c597e35307c1c3b87ba2dbf398431ced48b520c71acb9d5523a4f5e8a12d571889f80c59611f4be4fff00430727d3883c34fb0af07641ef860ef2330b1fdbca52fd373651180eb9f6f9ae44cc84579eb97f895998697f0c59eb460a924e91b8a8b6917337e979b08e0e9d9cb65cfc3341ccc6932fb856f03022765cf65a49bedff147785f3d9cd91b890904527c8e8830ccc356781a7b42c95f348b400066128e4394559a1cc7399efca8d83528d4f6ca6660739d4a2f462ffc7e4ce6719aac3c2a2ee8938e4febe8115bae0b0497df235a044c223bc1f7134d988aaaa70dabfee5fa050d036ecb018e2195b7d76a9b32e3ef4c86f55a084685772b1259d0f80315bbf1c7ad567e664f2528609a837f9ba33180d02b0fdee499ab0f767889c6ae85df68824740f887de59f1984f8c25414acf3958023c54dc4fbb7b6cb85098e2bc37317cdb883347405d99502e3b1008680cbca24f9f8cc9fdb4aa1cd5ad219f18fffffeb30d803b2960d955dec4c31a3393319ccf4751c9a5ed8e1f83aa87b8655275a90976e6a44145d84469e3472087d1c2db1c37db82aa8ea14407251b3949c654802e837894c21866176537fdccac244a03f31085aaa9
def Y7 : Nat := 0x680eea5c30c7e012930de4e161bbe5e14714d59e8181751532210034a3f4ddbe47080e0c8bed0d4870f711e85f690cf26484ff14e1542c17d9f81b479d6203b27f9d822a3fe9677a09b77cbff8ca32256e34de2044188cebae446254da29aa696b1cd3a0aea60ee1a72d7aa2dd1c267653a1e09f611d8863dfd97b614363a11353a8673d8d11fbc1339e83af7332d71c54a457a2964ff9c5ef6230bf1085ef0a0136195d726ee3d796c26b59cf5893241befaf2bc69c26c6fd83549a47d59c3b963f0270a8e70c673dd9b4cc53a92b61d33cf9d97e5abfafc4517697aea5dc47466610d58516077a50ae2399b3e8f5133324d43f92b3cb7ac32f24ab44355b8f0915ecf9e6189ca585c50d9503b91785e2e14d1069d0770e46c06dc73f79e205f19efe57ef8cae65cf7589dc904a1c1345c5902ca09831ccc00c1a9b6ca397e0269d7701796f0f5657286ed5cc740b59ab4b2192efc9aa8fdb7629047e516f6263875fb887620607a92e9b54fe091895d71deba1c48f4878f57656f3c33fbb8838b3fa44d55180f05637de626f3930b9c0ffc923afbf76a6ae45801e6e8b6bdc59cef2e899e7cccc4c48b86db28d7d3b5a17210b30f582a4c8ab3d1041cd9b51c73d98c066b770ac076ecedaa787bfbd5eba68c01996d78bbc0db5177f795cd5c1a21de005df5e74ad4ff4d3e9f1d58812dce292cd027f6e976af50e11fad21897a82cd9bacd2bf488172d6a62c0b0d817ae03d805b2d327afbb0d0191a5f77caad33b080f46708292654d791332dfe1dba846db08c20cba5a55fa334ee320a0b92c5845b6b04ee033be7022dad00de94df542a61bc5a34c1e4dc4cbfe67a9fac005c47365905053acd1640baad99cba06b02a514ba5e4516218bf92d5b1a90ad7ea655eb8cff366639fa8ed70818cb008e8ebb8b74484c5cfc381c5c561d5e9ce20d268683d6cc780312f8109ab7a9124eda40607bda7c75e71d76abcc7f465b8eae43d7ff760e2f71e2e1abc00120234a76288bb7a49bbd4eb9143ab42fe7c94e7327f0b24e7b17c1800787c578e34730b078846e9dc5983b07aa6045ea52351d30e161ba2ff8b3d670981a8788030e88c0b083bde3b9d1ce2b5ebe681d74c71f6f5090d18596b4b9155987689fe2ad589419802f674dbba94c99e180f8e06bc53abd5ef2f31f746734a388a6611e64dcc803b4ceaaf4fd524f6baf75fb20495df3eb7c57256a43abac2b19ed57394bc80b3a423b91ccf0f2d9058798145b57649f1b29423a5f2e6e1f9b095df0590bb5fe49fd30be1ef4b13fcc345f109f72ddfbb38ca18b4cf9c712ac557e065fbec7f77e179821a45eaf62a5cfa6a142a0eda7242f1b69e2369881745b7a7ece6feaaaf25756e3368b66ea8fb0a81ab070756cc3
def S6 : Nat := 0x58029eca1c2
def N6 : Nat := N7 * S6 - 0x4523e69fac341925369d4a974fb2a2472c2ea77fa3deb84085ab455c05eb4228aa104d29403304309162e1aa342a6d872109b56d66e22c71da6d17fba883148f05f374394f54160d6207c4c6639e6a16a824146ad6df3cf1074b38bc99c4b00f7640ffafa5f4da83f8870704c3f3c6c651f99d0eed3a643fa22e02cd5c9c0af47e3ec27bd2bcda2a8f5f6aeefce82f48249d58e0b03ba4364c4e3ce961324b3549dde29c0cc8ea90daac15ed554ca2ade0f0e012157cddc27fb0d652f057511a811133956633066b359ce3d5a9ca829d57d65f6aca7a099495fcbf9d45d438cfa36580b7898871009288350315e470035329ea8396c743c2fb9b0d8d0eec616cffbd56ff8f073975cdd55682625c68c8472170493f13f752934808f6188c850c026c8d0627e140c8d016e49d11cb6d115f430e9482641d6fea446f5f84985afbb7c5c2850a339f74412fcc146a96590bd94595e2cb41b400d1e82b500de39c577e1cc81289ff4fc75aec2494e611ada4cf8771b8a37b26c0801fd921615e0b7ae8f2a3be6c9246c6decd32a5900bbd39d0632949882306d2c03dc8e69e94e47f67dbcfc6378be9ccd96d966d63a3394d80d54c565b997379531527248018a37728091060d11df4495e986346bd3125c0c01c988e3d8edfa39a31cd5e67c904c655bade1e988550b1ff092f7880c16f47ec7896dff
def B6 : Nat := 0x1403b0f90df6d2ea0cb771c3f6071e6cd4ec9fa725d54c3faac0dcf2424efdae177be062549ebc52e0b7baf685e1b7239dbe1388783b4dc8a7640504f4d94767e1e9fd7b668242467b4c8e2f3075061793827afb0c86308fe8bbb5804df944b93d1c6337e7b809cd9eecc070adbd7168b16d5ad8c627b3e5c17c5f3d15085d08b232f6a9beae449d99ded0db73615cdc26eeebf26c53527b4de06714128619c244a691f40facb0f715df373387de15731530edae9a474e74b99ab28125c98f3cdfe759f3e8ec835ce02570566093d31826d10ea76aa64a6754d8e5a0b40d2041203353be6e9ed31d0ec264823cb42330a3bd7e3faea4c65262a9084790e0ff23b88923ce0f16d00e5134de67619b966b938fc98671f73f9468662b39e555490aa23055f7628ed1360c8bacda72229a0b05f746ef5c217a60cdc36427e256009d2480ad448d900a8d189afe404e2a1aca708e6003c5bc1779b3f984fae28bf3eb6b3a4b8dcbe5c58f8e30c05640cbc677e7f3b5054972ebc8aa47ab8138d81d40e3f83996b1ce6336e79531d180734613e57654d86bad8db4822d2c42684dd6024f3499a3d039d8ce1a7c41bb1c17d4d6c02678ff8cbcf41e55fe6e7e3ac204c4bbefbfde6e6d01b883dfd8d36c1fa499632c9478252df282384b893586eaf88c5049931e150b5151718989157c902ea235c56444884491aba566e40ca6a9ff5a71bcb60c9d2cbb4c39feea698f7b597283aa55ebc2d6d44730761751f870d821a5ff447c71628458aa5c0a6ec3e8ebfd461580c1387f7a64458d9bf9ca8593e82aab6ef6d31ee1910e1d8f52446e4a308f1dd1a52103a5756a1f1e69773ea78eacf1d66ff7eac0de0f1f2a6a1db003044217412ce4c9bed0ed9f445d7716c8bc4ff07e8df3e05571de409000355e2aad42b1f855059594d203e170cd5f5280daee4aa4d3ea58049e06f7fda6b6ee43da82e4239294211ddde1ed0a54b2afab7f10340f48d0c4b536dab72a797eacfdba817f85237aa1793f689e98fc3fa74c975fb55bfa83a1cafeaa1b977441ab5665975877466ec6419a72c066778db3b1aa361422daa71f200e7f4010776ab8c0c5a2e73d96a755bcbde6673a5adfae11f1d31e8057936fffdaacde6c17e11721d6a2c91cf72abb171c385c5863d17e17fd9fa40cddfffeb733a24dd9e86df8aba85875daed8b1309d2e6b789ba730f87aa39ff7676603b0af27a98b297c0770f5d0e122f258d0b58e93fbfe369410cae46ec26a4670d593d2b73689a6719091de96a22fe054b4b9e04779f82f2945c20cd4300b91dc2b527767f55048de249bead2fac26babc51cc9c896900c1ff42f7406f3268ae130ffcdc1d60a7d5c5406c1396ed1d50fc96d9238d04f76cc93e220535e57c9f1f6cf39f2c
def N5 : Nat := N6 * 0xf867b4f5195bc + 0x3e64ceb02a9e8f279eb4176133a5108a391c487283e24e19e390cae84450f338a16e339c5868e38d4b7c41f67f170a2a70a1ca0bb84d85e86e64df3feb2decc10156fe9638c1a21e98fa127d9e0a738347217aed49bd4bf7cc3f3e371c9766fc591db32ed206dd0fa80757862355c1a8108046f25b8be97d046477db2a9ab79190a1a84ee78a143d4c43f748b6630167b6a251bc713c337a042560549620328e0606e7eee5aee359d6651defef0be1030461bb413b077a69330040d9f48fe1c31193235b22ba628686b809b41b335cc2e979090206b519f04a0dfb247bf95a8a9bc6eef49b46bd72910b1297a852285135d8f14d69da731af7c2267df42b5ce49dc08e92dd5a37f651dd9578a977b69e1e58a595b11947f5eb61e9cb62a94758633e752e9c8a1c9bd939d2d2688bd4ad6a8736ef11c4726a4b0e41f2a0c0cbf2c781777f3bc3c549cf12ced2b0e29d61aa4560b8d28c5dbca2194fdcbce0cbb9bc4dcdc05f4c307dcbb9f12ac48df4af5de02500f41f879b2b69b2137143ab2ef58303a03d20497f4dcbc61bdb7c24ac028c28a4384a4feac609a7a76268f25d682bbd5750aa12fe0aad9d1f99dc69d5a8b0d8b36fef2ea2987c9dae2c4fa293847970c055b736f7ab7f51e5ef913fd71f3f890bcf416242a0b0aa2c9e72d9606e9d38dfe2cc693393dc292ce81217b88e36027656bf8721
def A5 : Nat := 0x2b516973dff5e70bc16d313708e4f82ab18cb2d4c02670ed077cb2d152b4eab73286e8c94974de05227e5ed76a1356656dec5ec50c8f94a4f6719352a61c5e99fef0f0b355c41f0321fe5cea9343f87d0ac6586e2bc80437348985ca70abade358c8b8f35dded50d4703d3b5c4c4c2b96cba0eea3719850999d53ee3d256ff6acea0be4be04f106f3c5f7e7dfabbc79168787c9c17194455fc5a6a49d9d1db369d1e865ad1de19221db7c803f91b2ff3e38e9e95c0a2874d3c5b91a7f466350d4f6c1e349ce233f3d1e06292ed34dae68532d33dcb8eeacf7bdadb3957e54b4a789fdf791759e910c21965640078b11874d7746f9aef4b13f7228a7afe65112409a886805196bfd68de8bbc70e49a997e7c745f754f41d7fc6198026314444967e0f0fb4df169e426013d5be3f4ada1f10a60133fc4d616bf928011bea7f69ed04f66500dc94f90aaa0968613b5e71a93e2543bddb8ad869442392af2c2fbb2ecd2050deb92783086dde4d34650ecd56ade20fa42ddbac989739b4afe13a8eac00bd7d614745ab2512b47763d6d81e3955ba67faca018e7d462eedfd8e2a1005ecc498fc99ee56ae8a8553bd814d20515637ecd07ba6dbee63a11599b68e9b819c913a185b109115f141b634741637d4fb8ee033528d98d45d1606b6ec5f50100c73eb22af7dcf16376877a2d6c8a8c27757a468a13ddd97aa1b52a309226449117cb557d3051aad0bf0c297a621a2477a891a1e3e70c3f008a85223b470579259039d232d1c075dcec0eea4912d457530da34c412092b3ee77b31dcd7cfd659222aefb681722a2ebc31cfb0bee6c9758f85b347e9754e373946f8a2c551e89060ea813bf23f31606261e632b0a17694ca9e9321b8ffcdd76bbd14d4c1f2180c4a745d28ef3cf731bd6fa5558433114cdfb40b7e0301797a49beb84de73bc14b8fe7c310712fe79a0858ff2491b1367e716aa1ee504212cdc3f88e4e66969b967cd41ef134d5c07109157044f791804a5be3552910f9a88867342433512fae3620b980e26bd9cd209feb45a7b03cb60bcc799ca819107bc97a479aa487ab0b49ee87f6d801f6d58fc63d7de2740ec189fd31d055058f3c5f891cddc60eede67a8e2b36769bbaca68d4c3080109618f810767e1b796f0f3fa9812aaf4fa8a94f1c0c40e2e6de40557932a9cb3309a2c730d2198b41956d960bae87963a34de205c737c0045411a4c77f12c622e626599f61a108326e709001d389c019c04052c65543d3b619cb821407e47ac1a0173b2117c9d9f05f5290668611af9572f8b1b4f5234175a2c6bc9f3406a8786d0e4420db237e433c9f4eeb0ae4adda40fc776228542004f255959bfa58ace515af0a49992090b03f4f0fa942dbb09abefa477e4b446ec6df62cf99658447bdc88bb51
def Y5 : Nat := 0x25b1982b0ebb98a31c6ead6995eca20c789f7702833ad62394c8b94758e869ae46190be5602460714180dd8dd6148484d8d95cf7b1b5f38d6c8901faa6b6d10aa7a4a652e56d32dfe4598beda5cee64edce9e3cceab66e1a89680b0b7c7b0abe1c2f43db14754e98e5dc44862f2334869537f7134ae52371937c6cf60a9f10ce28b2cdb606725f7f610cca1b69197ed6af9002715ef26f095ed61c6db2aacf1787fdad3033bcd677d3b4dabd7c1a1a6b320f5b2e58a71ea163f791d92518c316c526991a17e8d6ea58972d4b0385929cbc0886deafa902ef4375a8e38f05c70ac35224710c4a607e7e93d81e036e24e8e7ff1a785749bc3dbd80f4eae0b0513be6387504d3a4b541b649cbe625613ee0f1edd6d561ffec89cbc8285295b0052afb14ed11c8a284d497e32e2deb626c9f5637888b2913206fa7e8364b70578ab00a095d836f095660d8535562515f8f4b47285374e42899729c9ef8d05b43b35f69fdaa700f64e6dc1353dfe4d01467559306b16a98c01dbe8a39aff64a73b295bcdaff4b91c766efeabe2e543b6a1014e4325e0c30c93bd6c537030c26f05f3783e0942b68f9ced4389ba8d615c8ec623baed5b3f03614e987fff40cebe43918054fa5599b534658e45b9ed3c515deb01dfb3c187a9718ee594ab0962d1abb7a1aa4c77e35b473d4e7299300e9a9ee8aaef9ed7993c5ba03b0a1b087ed8095334dca322fec592ce3d333c57353c836d50332fdbfe8637b49e3eef969d8ee0d8a9cedf2479b75589b29d58e0d2860835a4ea15d935b736b1c3d4f6acd33ab77cea0b9249daa0671a49b21336664b3ff6d40237aef7e8f48fbbac19cd7d485b6a690ab1db21fbc873ad2f651336538d7f848f92719f5310a7bb1792a86f50e88e18a7e10323a509418a36bb16ae6944e6d4e615b242525c1e89bafcdec98fa105d76c933aaf9123a8e616d226a6dccd781c1963841624b8ae454a0cb3c920a67e3618974fd34b04e5adde21587b9fed7fdb5cf52bb4838b10937e6de3aeb3236cec9dc8d5b779d1dd099120dd5865b68f0ceb979befff42f44a3cd397b71e7b01b98f007179bfadcc2c957e06b11d70ed686c0cae59f7469dd1f95b263548ba6efadeb9c28c2f2739dd92ec85db15365e494e8471d9f9ba96ce2015e91abb49427e082340bda3453b4e8ebf7948abf9d3e407fc696dcd37ca9c467d99b30a1621d048eb1e7c505237328d60933a05a7ad1b39e9b7b80e9809f73bae10c639c101779897ae09fb6480ec7842df4670763594744db62c9d665182db7b938f2fe487b16586864e6afaf402394417c2592ca8f6628e8bde4ffdc6abcd1d77f75898d90e01923d2835f7052b60ef68a1869f3b38285e75ccb278a328c80d99d4b3913b77bb4715a80d2e30f9aa57b6087289b0
def N4 : Nat := N5 * 0x9b0d81ed3c46877d + 0x2bfb4e31e787f1e84ed0d4af7bb1000770144cef887a5de74032fedb1b0717dc6af80bf45bef22c801dfe84f3317162516434e8c368adcc4f249ff5ce6c8e56ebc74762018d8247eba26de517a0f42ef3b2e8ef9ecb55d26432048409206ce4cccb5b8accfcab282a8bc47c2229641894083b108330e81d694ea8d51924551233b3dc7bfd29cc2841bc215f383bc0245a87c83a2ef7418e0ffce451bce6e47a2e212d8802d11111d9e65fcbcff810d935cd3ad504c2884fe0351c86dfde9018de83309d78b8f50d9fd9acea6e98e0919428d0b06d5f0cf03c01f450029d4565b27d47fcfd2127c0cb22278b9bb48d0047521f27e64f5f24c467f69b5a0b2f045d8a2868e22b6435db330c3db002cfeb4c9ac645e2bd21cd9051d15f05e59c62df16d82148993cb2563eea274b78f73824875c4c9932de0a8d4902d7d79100a42efe8d9785a29f00b4c49d590b8f347950dfb4e1bfecd4989efac2e57e7e7f45df508a8a1946e5328af4373cb7edb60ca5bd8b8674572991e617bf32809f45405362a4bb90a592480bfbf334f17357889d7d61c6677219d863030324bb5693953b98d83b9d8da7a04f25fcd072ddd778b18eeaac6d7cf2142e8a988f0f343e5b0f82e6a139ee182f646bba616e8eec5f05e5f1398412ef2248fdb2d507092734bcac9a80d4aac4d4320f689cfac5b38f5f54d79ef55157e969fb8f634
def A4 : Nat := 0x199bbde2363a33a60f1c619f68f4437acb70c5f6e4cf6544c14f185ede110ae3666cfc687c3b990e2b82a80defd953013f7228ba0802e33329e291e57332f1bdae6709e5edbbe366fc8fadff9d9efb3752671ea8c8326433a2a0b55033390eadf93d397b5d92e153f73f21d9e8b1a7681d428370f4827025135fbf04b4f42e55e45636533da01524e712553b0f1bd969cdfa6d3cb777375776e0a2ce3956459f353e85fb017adcafb47bec9d8d6a78e24c53603bf5939aa36aa2b457034655359adbf145ba5a84851804a6cb1572f54d72348e65e296500126342debe4756148c98acda776f8f58715a13fef8bdbbd1c6e7d22d1260fc296fe3e1582dd490af43718664269d607e9fd059a1090aa7c5076cfd4606d00709eea2f29b21f8e7409e9919ff341caeef987e8b35ee4cec837cb086ca3c0b94073af6b20d5879b60a55aa24c8bd3506d5d1d360af87447663e9784c130ab65e751a223d9876d32a00f2c37e0133a1681177f165f45b67b8305ce8a39bd1e8b2e75815df20d2df7eb84b38a7dc91882bbbaa502b26b80346e0efb4d321f7949d216f89a7c1b3d54131a53196f9fef7a8b6b2e734e654e7ddf712fa456f04aa6190a2aee16d41ae9dabaa12d2bc34a20efcc67a58f15687e56b0628faa1a00421e6502d2513ccc1193e8803c7b1a7e40eae525c9db3c8ef803b754287b574ecd44c1869c8f5ef779ec4c1b3174561c7fcd0a95f4ccf5dc03e47d63ed289c42b97ad7a322cf821aaf531e150dedfd9c10aa0c2ae135c50f947d82a41e24ed6c02d641836387703edbf0e33b91f004b51e23dda3bec9e9a751dbda22d18c22aa2fee80069ef366f14d0642505dc53dd8b70dc5651dc4437e1fd2e3588f75785fd955904cbbc7d4d6c6f417373cd734d534cf6a85ab5a00854d57adec867d3a8509d283ff0103785eac7405a2900714013d0cadfb078aa71a5ff477af8b2f98b038807dc1fec0ef5a434eaa6cbfdda236a773529f0432228e411eb4af2eb840cc00315d776765e72a58abbf1a28412212febb409da9a917e4986173c14d18f9b08887d26621adb32aff7ef3d2a598102a5b72698e7feea664f27450d2a8643c4346ec6f6b3565bd50e859561578c962f0c3bf839947c328b9b3c2c49b12884926ea6f9a9fc2c920a1117ed148f50c17f2585bd137bb63e138ba7ed84a761252392710bdebdef5137691c0bb0a9be64391ca5ab6e5958552e9141c5fc9e32fd2bef469f461cc09c53e40a13296b0ef0942f77a16769aeb292c9fa3ba464f923d5e70cb9bda158ab5bb94a7c3ef1518d29b26ddff2445d7282e0bb556fa2411d4e9249bb0405a151314bcbf2a3df9121bbbed40087c7915800b15abf9779379f16d023a0b04d3ffb532cc6f70034b4a0c6302a688608f4708d8cd0566cb3a7f1ab7ec557
def Y4 : Nat := 0x2553f8ccba85f05dd72d57e54b203887f00e22ff573d07a6f31daeb1dd5f2f9df30e913c92bd82cd4fecf30769d9723bd90736bcb50e3c6eac3dae38aba2a554560a3d37a015168a188404bfd6fa2785309393f4b0e7884e990f396114747be03bf942d8fd62c3c3866fcee47701f177e1621aa891cbb275800d6ee49b60f2b0d5b3538519f1981de37c7bbf96209316724872bae7ba0038b0b96f1b35831f663244a34ef6c40ff62fb95265ef8d44ddeb56e5c14b0c90c31dbc5a2d00933ece5732bf49b83b50df52e894589ddd304faf1f9e89a4d5e88e1021bc8313b814084935fed8494e825d2dd9f88d7b84cdac927714316d08af9c9a37be27dce850b54562c951fcba55db2bdc4f9c60874e977f0ae93128867a9dae9b8ad491414596f5c818249da3a7ec50bb63cd92acb38963ccf104a47dfcac39b4dc10cd9b779483a245f1a1efe73e95014435bdf14fb8d90a82da2e4707caff24487422a825de8305dc3a2f8e5b03beb253516802956adab15aecd6bd249379d4778ad783c8e93ebb3a0346ff55ffe9f21448e1a064e49bc72987e784e220bbbb6dd52fb91f4f891734dd9d6c22f9b4f099fda42438bc07277a2d30be3b53342c208f0b6c96ee6cc2be502df8d039e15d6f775647432502a997aff519f9b9ba5dc9f1f3ac1124ac946931f9cff78d08aa0b6a4039284a9f027af84d6a919417737d18c2bfbc9747d39c665f2c7415b39b07cc8d89d9463ba57e1ceecd030ea39551d08c24739e31fefcac7867e3086e3224fff5ac50fb8dcdcebc82bccf38411619517571075606912cb28837535335c2415e1f34352af4a83670e22aed483f9e3473e94f2f7ec1ea8f55d9b1181ec2b892664c32889e3e0f91131f0c562796dd77dcb56ab9d65a8b3e650c87b4448dd9f21237024ea0e402753f0380c7f547219be57449987e36e6d3758490defffc6e941f5a606bc5fbd07727272e39ebe716a2a9692bb84cc94b85992eeee767b80a7273383b392a310546aa8af9ed7cd037ed6b5a94b172b04258ac39d9ce102ba4b529c1d814758a93e79f61fed6ce4777d5a6b74d315c1d82a320d82de3909b894c5a3d80e8bfe58c88982166547e3175cf06409888b5c81dc20b5d9b15262ed93a605d024002515b5d27139b6819a0156d7d9e5ff00ec9f63ab0c3c9fcf4ab3d48131e11a6718088b622e4c94533bfc46d1f494d71c2ecf6b9a4ae22703278fc4d133d4973891b7e9b03f6fb81a2d0fb1fff3a4cb840aaef79b6764598aac8000b5fe96e3fbb0bf2cc802b98edc8b25f577c2763c389fb83346225cc946aa3b500a0d3b7f45b83e3bea86773a870b2334c8d2e95602c41cbf719611873a6a9cce2f152a569e6260b2f2ffa60b7f0424213bfca17bd10cd0e089db116d3e79506db7bde0252982ce931a35cb917f
def S3 : Nat := 0xa66dd1b40b1cf
def N3 : Nat := N4 * S3 - 0x34c26c6ecd301e7a2e30d17feff1cb56c1631e05c8f0d162edd02e8a70116aa473e6d4df51a8cc3870d35aa6d10b656b7603d9b5875e99876667f488024efda738644e74438792b66cea67aa9226e9bfe11e45f320fc11d88b396ed187654094726816b6ca980434075c6960598d14d399677908abef25fa3f84ba27bd1374de39ec4d7ae05ed65c57078b69baccad98d31f802f6157954b07f34eee5c4674a0c44fc788997a71ebdd9ad37f6b591f68b733964a73d00afa49be58514eeff12fb0b8d43c025d5386d14cc61c876cf84e4270601c418137f982d8b17816ed57fa4a9b6673c0b13f357f395e349114275e7c73b85dce18d157c3ad1f2ef3bf44c3084563b012396f5c41457e59fa77bc8ab374adf4fc43595e0198132691f958b53a5aa70c8ea297d237ba08e7ff3fef4af2fda9a3ac6dc962fafe6ca43738662c8dcf432cc98eb59c8d15810ffe383d665b61dcd32a28cf3288bb94e580063c92b52be2f23f096c42c9a22ff6368de312791f83dddd57459be53b6d74eb3180011abf42bc9626949b6b16244c05e28455448bbbb363bd095acfaa7e84b5ad3caa37b06f12bed468f5faa462ce74d33e273792ed69d9308cf9d25639b8442713b7a071cc21fb59139686003969f1f55bfa3b2d5610c7a5a08da28dde98a9813970cf3dbfca1d31696722a78a98fe9b5730224fbac9fa1d2c9895a5d076ff058
def B3 : Nat := 0xe2abfc9d68be0dadc1a766a0e68290018e1d91325aea02e432bf9f8f9e8b8824297dd6cfc5d397fcc4c168aab6c7b116f287d1cf01aafff98104e6b24acf8d86ae41eecc9c11a99e6ff59cfeb6cb27fd0d9fc4686bfb56ccd616a1318e2e52fc70bd7ee129feaf007aa2a14edd6b6fa111e813b33741c9b3b18c5e1a7da5ef4a0dfb37ffb47604f36f47ade1446f6dca0a7d62c5b38264e030356febe7de7be6215508a4eae53b9610289c4b6a8060b082ea5422a94158c2d8c07575e221e3e7cb284aec63a2c0b993c7a5c13ddddb035d05bfaf84438cf894caf54274c98cfbbff607231cb02d99fb595a344860dcee3f41c141b5157ef6045fb4d8571de212029a75096f1470a2f35f39cb0080eba1c8f01665c71a1f387b28b7ea474e94257cbe329e2327b08e1499dea1d31955874772eb7773a0cea511c46fd5650ccd02f3ffdfb9d1893c134cb4ba4477ba01481f8de6dc6823e352978d24ab70e291c120f460d5984778263410ef0eb8ac1db2516cb05918186e36b8ef53d38e862f891e8a097674923bb24455af5c22c929706d46b3534684bbd490244aa3268f835cb20dcdec1dc7a81b7bb63763ee091fbd1e636388da5b325033ae7736b34be361c0eee1840a150118a975fef7d9499e868d02277a4729c03d9ed108331847c49476a605e1d218667eda9533869c5284bd7da0bb3fe1b20a90fdd808e0e5e23868ec16a6a82e887284589ec0d39c3d9b906beb312d37dacade05e53d80389b1ed3cbc95d37bb0c62485363057ab6a91dec47271a427cac542350bdce1f681bc90686cf9d1642c15fc4e68f322773d868cdb348bb8d02218580fe904918c39ab1276b9f6b940583e71483c798a820671050dad50af2777d4d205206404be8962755d7245c26a703ee3ed73afa1b3e1ad01810e9e0cac18ce33e2b2366366f415c2824608f391cd8417b7f7b9b5b7966a25e75e2dd67610b49b32bae32fbe2821557b4e1c385b666c045d739d509d3f0290d74af159fe35967d936dae44502e6d03011572751a7fc4de06f47865ce3c9a73f3b851cdd6f3194f20e7ca8d8e892b0a6aaf123ed66642380d5ac22b93e8cd6da6faa9ba15a10d76a6349a66f97cad927d058171722084873333e3278383e0035e7000b54d6291d9bf55981f83c80957f83ed960ac980b20e25fa70767c3cd394ab4f7584cc3658687bf52fb43074ab18925c9b88f63b5e01c0e96abe1a82cb58d53459921e56b914f756fa02635282bc3be11de967d846e565bad56868b941e1ab0b77676918f0866fbfd02e8dc97ed1139209e8f386aee187bad99bd2677b899440f38c79572c43a3f7b6cab22aa604145d6da447b7b79c1e18832d028c4587dd4f8fb0f46c6f091c88c4f4ea0512a3ba804ab64e7a2d7bc12ead84068bc1c3c259d55fd496cb416e4eea8932a
def N2 : Nat := N3 * 0x25622abc14 + 0x1067c7782937d877007eef21b1d1b09bdd4625259e8ce71a6914cc46d5139dda516ce332724df70c729bfe5f93e596fe3e91c01ee75bfe423887803e868ac6e32ec8fd6e77c6746018a93e1d827898729b0200b9f3406555343f41732dd0ef64d8d49f95270fc20c9cc7f145831a4cf0481b6bbc7f619f136af8d7139e29715567e9d78706aff7343c66f2107af85524a2655fb03cce1d3a4307b4a74a7236e84fd742f5e90fc4f0c22da8de6f2539cffec539df4074fea4944ea467c14cfe0d27e2ec58dcb6f47b3c355112997cee9bfbabe58c77c296daadfae61a2eb435d9008c25c9871009bcc9b7c4c4f959f91145857cbd75330a345338aae4932a7b3dbc77fdfd1cf9dfffe3fcb68efa5445a0e3a1fc89ed4ae1142476f6700ab3de1a73d04ab0c50dd97343786738ff7cac43b6a340ce898f87374ee99080b87c2b63076c660e99ecbb2674e6dbc7c659318ab805c4a466d925bfb05c9272d9de7d1e49831d6171f368cd835d0a525677edce1bb0f3dc0284c93986d862f12921c38aa3244997e80af27aab435692b2e0654763df769a88966917bf304bfa27921daabd88b1134b2b2e6fe761a5423ff8b4ba0305f0874cc71c3d4f80ccf4582b2561b657432faff5429dcb186ceb0909e35d80057a7f4b3ebf2c37706d1e29653a0a4a663a7a8aa00990f74eca7942b11d8eb8fe8b129ed3623d1fb37400740547a32f9
def A2 : Nat := 0x39d97a418f2556b60d7a3ba452aa2093b1fd0b8a25368fe1e0278f8c5893a5d7f902a6a5bdced2caeb6d6ea869bbfd022c4e1d160aa3bae7d13864d4b8963624064c6785d1b3b78103f514f7c87278fb57c2a7c0cd9d690db663403fdc17e1c9694aee21ef4be7ee7fdb1505d8f4aacd0a26004508b95afdcd5f0a8c3fb697b0fcf6713e5ab1aa8bdb353e831ced14eccb808b25f5ce9968ef1709fb5ea44f72f3dadc3e4c44ba0d63e6898fcffc42ae116a635d67e5a494abbf13ac347c540fda1cf49ede6b7f988cf14cec61b1a052dfbef500fcd578f114800b97247286d7dcb60e07eaa4494d5f604cea3f8b0e1c2772d2418d9a40809cff299b00546f2ed7dd75c1ce4b7c8ba1d5c56e0d769fbdf0771bb041ea6e0384191cefc440d7a10acc4efe3e255c76a671863efaf3f3dbea30605bada58f78d4faad13eabfd379bdef97d8c2fe011288bf6221530315911471920764336670ad00f95dde12a6b31bd5cbc5eb72849466c56407dfd494345fd46edda1ba1a971e7a281b22371977569f2fd1fbffe2462c2746587eea68e053de3a3909a0fb994afe9e56da14bddbf956d9c0c07193610a1cf5e1788b63e1cf0e5286604ba19a8063124fff08fc866e7e83917e42300321d61e02ba3571ead4553469db065433d903fb3a77dc9f686fd2bd1940b31759f7f57ffa831104233eef9122ecc929be54fa52f3632aae4a2654882ee04f10638cca1014afa56a9d4d285ca3714db733c337e1e0231f549b3d8c59597f58fb52a326965fc308793c5f05d709121eee93009411d6a92e51dd6fdbc843a73b256dfc73e1f64388081c2886fe94958556256aed487e9289f95b4911e7ee6e977f8092ba8b007d866fa681a24386bae75d6f300384e07e8389d4e40b83c4001d7595a5058ee71885e8a2b76dc03d80e6e374bff969b3db8e482c3e5f6f629653c3df86bb384ab358b486d7a2b5e92cdf1c4e17a5dfc44d49087889c3bbc256f1dcf7e1781c0be5e8346bb881a83207b2a6d4fb3dc5a6966ec6b2a1c54ef5602bc6f416e4e0a33591e1f02b84e2232641abb66031b98230d05c4502a9727f1461e87cf7f63f6df9d66163a5f33eb66a5605b8e2ea82ed650993c001093997a17d1f33cbb6855a306f8aefc60fa59924b86d00565197d990bba055b6e884424d7d44e5120fc0d9c73e449eb295c3a5afffca11a02db350ffcbd2e585de2c145feb928a44cdaacb6db60afd1d729d77b8c9b36ff4fe63586d235f45d746350fc84f1bc3e54d4082b3b321c01e54d948bb6251db768f78d391dadd6d14a1e5bd42743c828ecd44b2c5dc37f31178c9e34de66656da12699b7248d9ba2d06a0ba46010fe289d26843fead231087e240ac77ede9492882cca3e4b84238cf664209637e1ea5f8f398dbe0fbd0b1a9158c6578f831684258efa1888a1060e37b0
def Y2 : Nat := 0x244f3008dcfbed94a18d96d298641e1a77c5eb290dbc08463510795cb5e8bf7d10d1daa239d568c4ba56eb22b4215919f0e1cfc0cacce620f2e48dae55ef011c358c7e19bba67b997c0df391e1d7d53ef294efa3c5ca0fec2b5504a8d5d4891e5410a0f9b1895ebee155bec4f3ddc5c34de7aa39ed44e8ed0ddddaf120608d9a823672963e5f2b4c9054fe52d7b8aa5c47d3ac3dcab8180f262bb67cb36a3d5e7211dddb75993bd1e22c0c32e30e312abe18a7e5a5fe6ae414f168a0ec734447e92b60a393a8ffa5164345dcc661f9f0426576bf7a16a324eb361b7c4356c551748612448e0c0102f209c94bd26db22cc8f67d3b4c3fe115364e0ae63dc2da39a2b06b27afe706f9b30a92f2d8b0dfd1cadf5a0275d753f619369144ebbcd9a8dfa79f03f0d0fbdcea2380b61c1ab58b05e56741b05869c680428a75b9d91e86f4679a5b4a422ef289a7dac8a78cd417dbe207df3c9d2debb2094a3d55d0f1bd345479c7832255468c2c84c8338393c191ba8fc5e36e1878481ebf6809a512110269fd494c191ca14d20c0127f393bc9766ced4ce9be79c1ba7c03a952602c4bc0bd00980a633c24fb2ec473463e777e0d0a411908444eb50d286c609210f05bf28d5dbf5cf28caa61fdd90669c539814bf09b993c3deb5d08b9bd70d222a6c98b677a2a83d3efee2df1462624dbf4e47a97b459c8e7de96ca9d5a3c094a3120b407786090639c3474277a390c0ba2df58e67a0448fb8b59905e68941989df70f62b13c82ef62e650684610b368ef297991d3122c8aac376295e60ff5c70e3e7d5674b9db0a296cab9c44db9572ea8dbccf49ef57fa9a7b33847bad0c48e3bf3f97711a980a26d476d4e11403effc89e4ff2914df87d781fb671255052def28796ffa661ce7e664c04bb4782a262a797f3a58d5fac99d1316e301026a09e2b64eac5ffd629737446a3783333ff4d1afe6dc9cf3faf37b9c0fe03ba3af3a1c4285086ad77ca12612477c0ec32fa8f1baf7c5760eac010768e67677620f2916c82194ec29055acd9ea8db87f680909a2449b5ed8abf638091d35e172d0f7124d0e580425ac6c4500fddb40faa58800cc0e89f7c01c02c01af1bd5947e0c2e970ae382ef34553e3067e5f38b58bca54ec3db860f5a565705d59d1af27ced5a55570e982a44ca9f3e17c0e22b891d1e4362703f30f8a93c09b31a33ff1d9994727502308a69b7d788732b491ce38072ca90a2c0ee512df827e137d76cbf5699f83c51ca4f936ade405ca44a33245bdb1717aa6c28d41c9ad6a547c32f954fc16156c63b7f4064137c8a0073ba0661c2437942f7c3852552cb9b5ab28ec1f2f6d5c2c4d07774a61c92728aa18acd7d14e67358586ae858faa10c69fba218a370ad31772b60451517eb2cbd52bd7649529fd77c789c7ec9d6b555bc86a1c5598d6b7a8c307d
def N1 : Nat := N2 * 0x4d3c674f1c + 0x3a57ba62d53b0bb54cbfc4dd40bb18c3921cf3ea7ef27b76bb0f6402003130b3f84584b9e626fc42207e85f69f51803f0af0cc05082ee62c8942482e6bd3a5047adbfe36eaf0ecc4bd0f1e805a20b1151cb12306b2d3ea1369b6e7c318d792d445ea4d2bca76685cc2ce3a237b328ce4ddcc32d3960efa9bdba363e953678d7d324eebe8c8732e82f6202ae2fb9413af526e66dbc65958c48f33ec90de3b8a78e12896ff48268ac6956fa9bf6a6a1d09553b931488ee4b84b7f9c0130e13e33f51c76313d362447f9b1fffcd0fdf91470fa213ae6fde4eb338ffbb59bbb76d98543bdecca2d4dabe1ec2ff22cf469b15c4babe8f13c62068b20b6ba653264c7fdf8f052517ab7fb4b0b6a383f6a2c3a2cc5a1516a993c3a6884fb820695d2c151c74a563871c8810a9303ae416f01de523498ea37c4d8747626b9c5f08c575e73e9fe4dc3b9b388500b735b56d06e00998b85bfaa1d909b883e9888ffb40420d08356a99008f53dac2754898d12012c15ab17b5cf20fd28926401fadbefafc85f8ab10460fb87174f977518919062a5a9da97523de0f8edc3f001784f65437303ce3ec4d9d954af5f5d23255de15bdcc593948dc070958bc41d006c1ea1de1fc1f1181bc4a53184a86464f7a39b27e379c355378c1f8c946a96ba384c07060e22cca13670b88495660edc153ec8a811a2e2b13dfba3f944a1856888843cf6074be795f1
def A1 : Nat := 0xbd6e365818ce90417c281530b3c90f7127ff1d875b6d650f6d50d6617ed622556e0196652f5cb8c093777adc92072051e494c466b777c62942b4e0bc06375fb876c38eeddf5cc1ed9507c6ee677aa01ea1f546ba73f8a8e13a400723241f0338c15a37c2953bbe33ecae3528098b82c81132dc339c79845184f7ec34b18d6d10233e20886c0acb7593a02931e898c7597edb391e93e5203e0fb50356b6f8db2d7ff87595888198b0dd01d0687dfd531e3ce5cac698ae9b413a2cba836377d078ca3c1f68798a87892139d791df37eecacc36080c6c46bc340459b76c1db09d829f7f42a47380937f013f6c39c0e70060b683473f05a55708f75fc449002485bbfca328ea3e86f632d5007216ec1a95119f4961602ab52752b193a976b44dd058f53ffbc942480269cf0cafbd58b96b79c9b5464decd37af418182d72f99f6c507b97e972d0608751e0e9bb18e0f9dfa93a8ccdfcf831df732b3b17727898f0acf0362cba4d736dcef3c9da914f287e295b5225ef6b1690ef2402fd80f7774eee54e4eb63bcd9048024d4386d333e65f0b96c7e5f8e0613dae9b9183483a3058e8d95f928ac79883068789700c5f2d3f3f8ab2c31853b402e4d272d58a2753e1930cc997cf4ff489a4c7349a07ed18cac3b3fd4e0cc4e9ed3275b14f09e33f493ad564a7bd144f1b20b36603edfadf1dec1e63c7d8c68d2bf1355875bb3eb0ea0cc6f5001570530e6417ab507b8a95b5d73a1581d237960293794b9a8e2de35ddd96333b701f03bdfbc85eeba4bd0e733262b7d0a2b102608201ccbeb17791dcaa23ec59c5110c9d091bc78ca21b5a4a8f42f62b1fbdde7b731cec1dcb877433271da644baee1ff658b6b04ac75e1df6455e72f0c986db0ce7f40205556501d7e98ea8d4b55c7f974c059a15082b6be70efddc0802172f23272de302fabeb25c7c61044ed492a7d0befda816082d22d38fbd0acbc5b2924c7502d553ebe58d3e943a82dc671ed785af04b58d376c8671628169e06b1dd935d2f89c45dc23d0b2b69cd1e147aab7458dac335720e97fe4fdc4ab37a7b146cd938d9c405d8b38cbeff57b6440f9b27d03e91dc615011b51299f5674960d06f18426ac949ca53ba6e298d5d1b6048ed103d6ba9103bf0b06c37a11cf78fd2b575b07ba498a72029c94ba18d4f61eac3939f5e1a2ebc8c3da2cf23140d93c3b4873a7dd3f2151a1886bdcb2a5303f13aa19c754e7fcf07325205b5fd0693307347d03487e5ca484cba4b1d34cca69cb4177a42592f4caa7b32d39be616818d20179b0ca9333db8fa5a43b885d198233f88a22869100cf43234b0b8a4d3572c4368206a35d957f4aae581116e90a9d8b68deef9d0c1deb82e27658fa89040bf9b247e2a0de1f5c70443fbac98a217d95afb9b711a10e83ddfe2d6dcbf21a59346ed1c2eb91ead9afead29cccfb6bd668d
def Y1 : Nat := 0x95056e8a0bf5067daacdeb95199ecce639a7bd3edbbb73589eaccd0bf9d4f263eeacbaa1332eadcf26620c109193dfb8311732a3b89200a45382d1dba4fdd50f3173b0d3c420f480c8ef24447550f0ff82fdc089ae7ca8699ad43de213cb5f4c4d8ba14a90933ec87d129cdfe0c272aaff5f9a6614e4ba5faca812ed4b8f2e8658687a413a99273f035f6ad6662114ee2e117f86e1a0f26d403253cf382dceb56ea2c34b98e9dfb559e99d6064f8855c6dc286496910c37d2c3a2a03b0389431ffc0efc388aa564d26d2d68c02f97da65a4f863dd3700725176377b64daab606a7ae87dfc69d9fa5ca2f54c494f089f50540baf6dfec1dfbdc3f39a6fc9d7fcdfaef7099c7746be58f6db292790a0537415e1768f1ff343b2fe6593a29467e1b9918d9a5330eeb74e00834489aacdbbbbab2d1f1e2fc0ee9313dce15144a8b2032582a2a81f4403f0c63437484ccf42190dc7f80127b908e07c78d9d3f1712456b037902e5c3a150cbb6d92bdafb35be867cfa543a6553e1f3d57f3379c06823282d0c9767552145a50f29505a8dbc3bd8c35dffedc6afcb6d97fc40c330cb9506cff0c5a6dc31d78deb5251063aefb6858dbe6ecc487f0ff0eb480c1da2162da8b292d902e5a3041907631f5b733997c2a300cab96c4a5d46b8fccf04260d821d9dbeaaf36433a3cef0b69e40fd58531efa132ed91514b7d8f31f0855fca47b70331f9d4b2190eae0e8216d85098d7631be9d962a9816525b40e923c09818c2a796215fae1cc4d283924d953a42d68609f7a4a271d3373ea6c3ce43026261bd88c6e9d360b00a6bac2d50e93f2cf6124edbe14ad84a29880ff453a6d94914b6da69596b32d7af54be2ea7764311b9f1a1c64967a055dbce821d39cb7732e8efe1aea5b60d119e4cb23efeefa51200b1e2f2459cd62cb1c822e90d5a43b2fdf3eb8864c2830f281e10077d3ffcb53b533d5db1eebbc716f5be264f286bebb340fef013938b5e0831c77979d4f7a526fffd35ae9811eb638e6cd412d4df7eb8ff4006a467723f84eb0d96978cefe2c74ce8c8c02a2a90bbe0e725cc0c3d7775af7acd884fc54044925ca5ec45c9f6771dd0cdeeb3da7d6442859a9c2f75d6384738d4a6fe3e7b419c8d59f49ed5ebd94616941070fd3c9f08b2d9d8c327003a0667bdbfeb01d4de559b02499b5e9b31e72512689fdf9ca387840b074347a215d1d467074046ef8368dcf84fb011be33f18e50f2c3a3fc7d893d3e25c55d7118b74d71f6476271413aae1e8d0eecf55e622bb9caf9acccb0b20b3d6ecd46b73722b32239fb115b15859baffab09a59767f1a613119571cf74b53690c07496639ee187ff34ffbf14e53fd4b8e772ba134be2fbede618f285a0abe2526372a1780995951dde10c3d8bf9e67d794d54832f650e5545c49513fa613bbc79d27bc1856fdda6b213463dbd
def N0 : Nat := N1 * 0x1cfbf92c6759243b5b1 - 0xf29672191e1f286eb2256263859bddb3a5aff1759f1472d22a2297b07e39509f4aa6b4d6fdb57fad7de64f30cd19dc13bac12d54f48c2c94ecb5ae599c9b106009d04737852dfb62965c517db10445239625b695a4e7cb365220415f95e0919dc4165d05d4edb4b463b338a43e8a3bf9537a2cf112ad4966b1224b7b307272b88c34184c7f85ec7003e571406e0d4add3bfb6abae895359a3accdc106402b73c04711f9335c957a6d6bb259961bff11462a19c5e54a062ef5eca74f30cc134c3d6a6484b1356fb6127e1c129e1051f38c7743981f2e5ff335789c793e0ace5503ad461539cec3b5523bcd828f7ec35bb7c662ff65676f885f62fb8d1593b9a1559f9b77f290c7166bf11cdc17cb93e8d2eafe9f6d17a4f565494713282dd62a9e1634a8386efc9175a3f935272596bd403da5486a1ab3719bdfbeedbcead429e810c222ee76e0ff15edd673016d660738b22a674e94bffaf73d7c3f974cd022000461f892019001dcec8507744186f169990c3a26b71925b3784284df1c761787cc05966472e64b34e4b965c033df0bb80a88aa7ae1143616695f3ee69c896d645341ae1baff49c55a1020130b3895402072ab85606bbc91bb6e9e74c57394774728fa36dee6c59a685191f5424dfa00b032d60483e61f39abb720c3a644237adeab407f4c44d8a70b45110a065190404b2d47efb7b6a6ad57212176c385d9af9280b400c9621d20
def A0 : Nat := 0x1f242dbafa6690ff5f977c1728ebed596e12a1418ecfcae697f3355ceb42e4677c8625e09b1124ece6fc3fcf9e615748d4a04b1670a4920429b9582de31621d55f5786a4b45936d9c13765a52bcc32de43cf4185a0a7483321ed6cb6c6ea41967f6b69c50810918a074940807055f8ec0a54a402db55e707861028131551e495ace82f03b405f11f8163a60fe54e4826fd33b38896524e305328343d5e15abe76067eae35b11bcf4aa5886f58e6190e7b7bd1ab834a40d0a73e2375c60903a5b5d3000e7b6c84ab1277893ac02812377bd7aabdfaf3c48e82497011cb840604050f75535fa65b8b068a613b7ae8fcccc268dd177a3636a267054d91675be6a8bbe0bee1aa249dcca11e52c5b1561986694114e81ce3bc19fc0f1c9112246a02ecf18a87fa91edd24b80f19416ad1d68dfbf59aeefefcaa2e2d23e5f3e6bdc56718a8503fc633d6d7a55091f9f2c3d0af443c6bdbc8abe7c9297b077fc672e7f9e33ae806d7a0935c3cfc368c51e782a56da19d10bec5a854e2937f849a70dc5b532edf1da6e4e5c2ecf78e69166e13360164ef8e5cebfff3c95e92b1ea0f805ee8fbf47aebca7e0b62c99954809605b57c2ff5cac0f50d99de66f791579658d51c50deb4a740d3b1328f8ef4afafbc3697f7e8ba4d973ed90d3e09b7b15356739d409de1c21207a1da71d3eb1f7478e724b4a1926bc66f1e08cd1a383bd1451965c05691726d44dcbaa62719864936906b6aed6403832ae92be58029074c0c89ca07198e635a6514089a4d980d4445bdbbaa425c6ccda0ac41840fb02861d8f5fa11165a63ca96cedbaec2a3a8671d6927c15dfd935a045dab5aca77b924e057420cf5be0fd4eb55f4290618c419fa55509e243713849ca7e17c17add96aa3398742b889d07e41541d12ef394edd92a12f8be1b8102980d0ded99b2eec8eb280800aec101e2447832074c3fa365803cec2a681e82a2deab2608f767e1d68119bd8f9eb04a6046b33a81acd4ed04c1906544fba21ecd1c3c899c2b45c55bc9593dabd8384ed1be443a9e20c323d07a0986d64e5147b939df1d17290f87f0d62a0003f283dfa098ac0f0cfa411a4f4acd7dd330144db2d56e6b55bd62c4db7f5ce37b45ea05e5075d6cc977713fb3cf424699c4315516dc814466818a9ce525697e96df23c626275ad6414313992bcc8dfb650d33d33327368046c374d2e26304b737e1dbffc8723f045edaa07e278a04bf89da47e13d8ff3e9952c461e4c6c15e954bb94ac57ebbdf188982f1d92c62e2272ec9ee566a6abd82fff736ea345e4962a9f270f743bf4e376e7dec6026e70b9c2d7a7940840a03fed7047eb2e26f9697909c699aeffd7975184a739a426114e82df967948207df430d67e0a254457713381a35c1dd50c26d85ff8f082c0f6633bec08c79fafa68c61a9aeafecce97e01f100a6039b9a0b453c05ed6ac751bf4
def Y0 : Nat := 0x1f032b60dc32e46bbe125144a8c56b94aedfdabafa069b20c03f25be372b294136080e0274ccaa78ac985d9ddf657e10afcb74b0f6e0d4b628e9eacc32818c2c816df8cb1b8d339453c5db41d5f14aa1f5dda31c1f756365d66e434a44e23ba9742db4f295103b14b0f9272d2bdfe69eac0d46604a73b3216f542a9a28af7304c440a9db67bd02c6d663aa406c466b70f880650e43f2459b93b322ef1abf663d22a93f19855ee3833cdc43f9e8929f4e22f0512763e2c98d2ec1958dca1024ac9647326045e95913c244d991e96192f646c57bd84e387c27f44bb05a294c582bed31c4735e53d5e30ac15429c903e6b4a3fa73ab247fe1736df8c187d58547d7a8ad331eb5be9cda7c2dbd3aac8301ad83eb6da53399226c9546f517ba3e45c1685c8dda1b8dfb1d5d44fb579c5fcf71abc7a50ffb9e87e9206d3e9e7400f2c68ddfe7fae40ae77c6e141cb9eb31252d49badd5fa46f112df59993ac31bac20e5acbf2e19af83274ab2a7eccca6bb5e1ae0e9c7b84a70cf71dba05373267a3ab0b7dad0731bdce1c593299ed85a4b1ad21f78b7b46221956134768cd1a3d9c5a2155fe7011a12313b0251a22c026283f08cf8f56ef946c3b08bbef4dcf674c19d1e9e226fddbcb00d1bcaed4cd3b5ebd0d32474c5ca3201a8c1bc2e3fef2a424d81a1703d2db406551454655e385f4c074e042ea2fec30a3a82497fcd60f31a3a174e9159bb7483ecb26896a5bee66ed40c245800cb790ecd274b924f4746b5d75ce46c4247178ffbffedcb35590c266ddfaffe7c0a90bab0f21ab9e375304bb488d853b48200a1df59eb726e7ad676cad765a9990685d98a804ba1fbc593799bd118d0e617b99c54d59befc5312640f9b5173032d1bfba810eb34f66e3c5f4639a3ded2a930ab8f5bc20f67c7d9af77e5d0f8f8eda4043491f976fb9737cde2a8914d61e9879ad849eb9505696c34b202c041ddce4ee48a3d976cccc59f30e61b1bdb9d81904d95582585a859f2e588c0f21e16565c522a6de42ce913ea67c5b8c3c9d43f380f034331f18a8f00dd9366640e460b12e0d435b753293e4b2005d636f14f207959c760c84a872dc30928e03954878fecd0430e963867fa55531d2a31ee81532cb410cee9b05f55e32d6349a651ec24b06a7475749a298fc998f86db5a636cac5261c3eccfc501db98f2f09a99553b43083570e3d06edba710ef6a9e63a0c48b9ba1da12e41ffa126aa8433050e3b77c3482566996f6b741a655b9bc96f3167ff551a908ebbd0bf8933346b5d9a78bd38ee2b1f8e9eb7cf223fcf52427031272fea42d116c381b1bab7aea6850480cbed9862e797433ddaca58cd7edae8b0456e14e775272b7e97e1cec5f33eec4cc7d844044c6f67bea00ca18ccfd48d41593a1f8d87fe234ca0ac95a9a4c1a09a7d92f4e099c1502f513abba5acc792d79d58060605bc5336d1f1b411f
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_0 : packedCheck N0 A0 1 Y0 N1 = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_1 : packedCheck N1 A1 1 Y1 N2 = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_2 : packedCheck N2 A2 2 Y2 N3 = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_3 : smallBaseCheck N3 1 B3 1 S3 N4 = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_4 : packedCheck N4 A4 2 Y4 N5 = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_5 : packedCheck N5 A5 1 Y5 N6 = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_6 : smallBaseCheck N6 1 B6 2 S6 N7 = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_7 : packedCheck N7 A7 2 Y7 N8 = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_8 : smallBaseCheck N8 1 B8 1 S8 N9 = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_9 : smallBaseCheck N9 3 B9 1 S9 N10 = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_10 : packedCheck N10 A10 1 Y10 N11 = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_11 : packedCheck N11 A11 1 Y11 N12 = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_12 : packedCheck N12 A12 2 Y12 N13 = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_13 : packedCheck N13 A13 1 Y13 N14 = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_14 : smallBaseCheck N14 3 B14 4 S14 N15 = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_15 : smallBaseCheck N15 2 B15 1 S15 N16 = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_16 : smallBaseCheck N16 17 B16 1 S16 N17 = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_17 : packedCheck N17 A17 1 Y17 N18 = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_18 : packedCheck N18 A18 1 Y18 N19 = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_19 : smallBaseCheck N19 1 B19 1 S19 N20 = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_20 : packedCheck N20 A20 2 Y20 N21 = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_21 : packedCheck N21 A21 1 Y21 N22 = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_22 : smallBaseCheck N22 2 B22 5 S22 N23 = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_23 : smallBaseCheck N23 1 B23 2 S23 N24 = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_24 : smallBaseCheck N24 3 B24 1 S24 N25 = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_25 : smallBaseCheck N25 1 B25 2 S25 N26 = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_26 : smallBaseCheck N26 1 B26 1 S26 N27 = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_27 : packedCheck N27 A27 11 Y27 N28 = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_28 : smallBaseCheck N28 2 B28 3 S28 N29 = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_29 : smallBaseCheck N29 1 B29 3 S29 N30 = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_30 : packedCheck N30 A30 1 Y30 N31 = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_31 : smallBaseCheck N31 2 B31 3 S31 N32 = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_32 : smallBaseCheck N32 3 B32 1 S32 N33 = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_33 : smallBaseCheck N33 3 B33 4 S33 N34 = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_34 : smallBaseCheck N34 7 B34 1 S34 N35 = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_35 : smallBaseCheck N35 2 B35 1 S35 N36 = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_36 : smallBaseCheck N36 2 B36 4 S36 N37 = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_37 : smallBaseCheck N37 1 B37 1 S37 N38 = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_38 : smallBaseCheck N38 3 B38 2 S38 N39 = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_39 : packedCheck N39 A39 3 Y39 N40 = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_40 : smallBaseCheck N40 2 B40 1 S40 N41 = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_41 : smallBaseCheck N41 7 B41 1 S41 N42 = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_42 : packedCheck N42 A42 11 Y42 N43 = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_43 : smallBaseCheck N43 1 B43 2 S43 N44 = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_44 : smallBaseCheck N44 3 B44 1 S44 N45 = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_45 : packedCheck N45 A45 7 Y45 N46 = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_46 : smallBaseCheck N46 3 B46 6 S46 N47 = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_47 : smallBaseCheck N47 4 B47 15 S47 N48 = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_48 : smallBaseCheck N48 1 B48 2 S48 N49 = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_49 : smallBaseCheck N49 1 B49 6 S49 N50 = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_50 : packedCheck N50 A50 1 Y50 N51 = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_51 : packedCheck N51 A51 5 Y51 N52 = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_52 : smallBaseCheck N52 1 B52 1 S52 N53 = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_53 : smallBaseCheck N53 1 B53 1 S53 N54 = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_54 : smallBaseCheck N54 1 B54 9 S54 N55 = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_55 : smallBaseCheck N55 1 B55 1 S55 N56 = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_56 : smallBaseCheck N56 2 B56 1 S56 N57 = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_57 : smallBaseCheck N57 8 B57 3 S57 N58 = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_58 : smallBaseCheck N58 1 B58 3 S58 N59 = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_59 : smallBaseCheck N59 2 B59 2 S59 N60 = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_60 : smallBaseCheck N60 2 B60 2 S60 N61 = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_61 : smallBaseCheck N61 3 B61 1 S61 N62 = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_62 : smallBaseCheck N62 5 B62 11 S62 N63 = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_63 : smallBaseCheck N63 3 B63 2 S63 N64 = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_64 : smallBaseCheck N64 4 B64 4 S64 N65 = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_65 : smallBaseCheck N65 2 B65 1 S65 N66 = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_66 : smallBaseCheck N66 3 B66 1 S66 N67 = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_67 : packedCheck N67 A67 1 Y67 N68 = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_68 : packedCheck N68 A68 1 Y68 N69 = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_69 : smallBaseCheck N69 4 B69 6 S69 N70 = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_70 : smallBaseCheck N70 1 B70 2 S70 N71 = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_71 : smallBaseCheck N71 1 B71 2 S71 N72 = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_72 : packedCheck N72 A72 11 Y72 N73 = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_73 : smallBaseCheck N73 2 B73 2 S73 N74 = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_74 : packedCheck N74 A74 3 Y74 N75 = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_75 : smallBaseCheck N75 8 B75 7 S75 N76 = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_76 : smallBaseCheck N76 1 B76 1 S76 N77 = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_77 : smallBaseCheck N77 5 B77 8 S77 N78 = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_78 : packedCheck N78 A78 3 Y78 N79 = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_79 : smallBaseCheck N79 1 B79 5 S79 N80 = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_80 : smallBaseCheck N80 1 B80 1 S80 N81 = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_81 : smallBaseCheck N81 1 B81 1 S81 N82 = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_82 : packedCheck N82 0 1 Y82 N83 = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_83 : smallBaseCheck N83 3 B83 2 S83 N84 = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_84 : packedCheck N84 A84 13 Y84 N85 = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_85 : smallBaseCheck N85 2 B85 4 S85 N86 = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_86 : smallBaseCheck N86 5 B86 5 S86 N87 = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_87 : packedCheck N87 A87 3 Y87 N88 = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_88 : smallBaseCheck N88 1 B88 2 S88 N89 = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_89 : packedCheck N89 0 1 Y89 N90 = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_90 : smallBaseCheck N90 1 B90 2 S90 N91 = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_91 : smallBaseCheck N91 2 B91 2 S91 N92 = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_92 : smallBaseCheck N92 1 B92 1 S92 N93 = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_93 : smallBaseCheck N93 4 B93 4 S93 N94 = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_94 : smallBaseCheck N94 3 B94 1 S94 N95 = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_95 : smallBaseCheck N95 3 B95 1 S95 N96 = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_96 : packedCheck N96 A96 1 Y96 N97 = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_97 : packedCheck N97 A97 1 Y97 N98 = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_98 : smallBaseCheck N98 2 B98 1 S98 N99 = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_99 : smallBaseCheck N99 1 B99 2 S99 N100 = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_100 : packedCheck N100 A100 3 Y100 N101 = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_101 : smallBaseCheck N101 2 B101 1 S101 N102 = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_102 : packedCheck N102 A102 1 Y102 N103 = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_103 : smallBaseCheck N103 2 B103 1 S103 N104 = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_104 : smallBaseCheck N104 2 B104 1 S104 N105 = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_105 : smallBaseCheck N105 2 B105 5 S105 N106 = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_106 : smallBaseCheck N106 1 B106 1 S106 N107 = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_107 : smallBaseCheck N107 1 B107 1 S107 N108 = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_108 : smallBaseCheck N108 5 B108 1 S108 N109 = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_109 : smallBaseCheck N109 1 B109 2 S109 N110 = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_110 : packedCheck N110 A110 3 Y110 N111 = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_111 : smallBaseCheck N111 3 B111 2 S111 N112 = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_112 : smallBaseCheck N112 4 B112 2 S112 N113 = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_113 : smallBaseCheck N113 1 B113 3 S113 N114 = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_114 : smallBaseCheck N114 1 B114 1 S114 N115 = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_115 : smallBaseCheck N115 3 B115 2 S115 N116 = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_116 : smallBaseCheck N116 2 B116 1 S116 N117 = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_117 : smallBaseCheck N117 2 B117 6 S117 N118 = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_118 : smallBaseCheck N118 1 B118 2 S118 N119 = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_119 : smallBaseCheck N119 2 B119 2 S119 N120 = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_120 : smallBaseCheck N120 4 B120 4 S120 N121 = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_121 : packedCheck N121 A121 1 Y121 N122 = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_122 : smallBaseCheck N122 7 B122 1 S122 N123 = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_123 : smallBaseCheck N123 3 B123 4 S123 N124 = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_124 : smallBaseCheck N124 1 B124 2 S124 N125 = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_125 : smallBaseCheck N125 3 B125 1 S125 N126 = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_126 : smallBaseCheck N126 7 B126 3 S126 N127 = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_127 : smallBaseCheck N127 2 B127 1 S127 N128 = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_128 : smallBaseCheck N128 2 B128 4 S128 N129 = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_129 : packedCheck N129 A129 3 Y129 N130 = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_130 : packedCheck N130 A130 7 Y130 N131 = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_131 : smallBaseCheck N131 1 B131 2 S131 N132 = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_132 : packedCheck N132 A132 3 Y132 N133 = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_133 : packedCheck N133 A133 5 Y133 N134 = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_134 : packedCheck N134 A134 1 Y134 N135 = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_135 : smallBaseCheck N135 8 B135 2 S135 N136 = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_136 : smallBaseCheck N136 13 B136 3 S136 N137 = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_137 : packedCheck N137 A137 1 Y137 N138 = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_138 : smallBaseCheck N138 1 B138 6 S138 N139 = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_139 : smallBaseCheck N139 1 B139 3 S139 N140 = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_140 : packedCheck N140 A140 5 Y140 N141 = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_141 : smallBaseCheck N141 2 B141 4 S141 N142 = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_142 : packedCheck N142 A142 3 Y142 N143 = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_143 : smallBaseCheck N143 1 B143 1 S143 N144 = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_144 : packedCheck N144 A144 3 Y144 N145 = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_145 : smallBaseCheck N145 3 B145 2 S145 N146 = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_146 : smallBaseCheck N146 5 B146 1 S146 N147 = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_147 : smallBaseCheck N147 3 B147 2 S147 N148 = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_148 : smallBaseCheck N148 4 B148 15 S148 N149 = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_149 : smallBaseCheck N149 3 B149 1 S149 N150 = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_150 : packedCheck N150 A150 1 Y150 N151 = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_151 : smallBaseCheck N151 1 B151 1 S151 N152 = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_152 : packedCheck N152 A152 11 Y152 N153 = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_153 : smallBaseCheck N153 2 B153 2 S153 N154 = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_154 : packedCheck N154 A154 7 Y154 N155 = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_155 : smallBaseCheck N155 4 B155 7 S155 N156 = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_156 : smallBaseCheck N156 1 B156 2 S156 N157 = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_157 : smallBaseCheck N157 1 B157 3 S157 N158 = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_158 : smallBaseCheck N158 1 B158 1 S158 N159 = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_159 : packedCheck N159 A159 11 Y159 N160 = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_160 : smallBaseCheck N160 1 B160 4 S160 N161 = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_161 : smallBaseCheck N161 3 B161 1 S161 N162 = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_162 : packedCheck N162 A162 5 Y162 N163 = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_163 : smallBaseCheck N163 5 B163 1 S163 N164 = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_164 : packedCheck N164 A164 1 Y164 N165 = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_165 : packedCheck N165 0 1 Y165 N166 = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_166 : smallBaseCheck N166 1 B166 2 S166 N167 = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_167 : smallBaseCheck N167 1 B167 5 S167 N168 = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_168 : packedCheck N168 A168 1 Y168 N169 = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_169 : smallBaseCheck N169 1 B169 3 S169 N170 = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_170 : packedCheck N170 A170 13 Y170 N171 = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_171 : smallBaseCheck N171 3 B171 4 S171 N172 = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_172 : smallBaseCheck N172 1 B172 2 S172 N173 = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_173 : smallBaseCheck N173 2 B173 1 S173 N174 = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_174 : smallBaseCheck N174 1 B174 1 S174 N175 = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_175 : smallBaseCheck N175 3 B175 2 S175 N176 = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_176 : packedCheck N176 A176 29 Y176 N177 = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_177 : smallBaseCheck N177 1 B177 2 S177 N178 = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_178 : smallBaseCheck N178 2 B178 12 S178 N179 = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_179 : smallBaseCheck N179 1 B179 1 S179 N180 = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_180 : packedCheck N180 0 1 Y180 N181 = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_181 : smallBaseCheck N181 2 B181 1 S181 N182 = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_182 : packedCheck N182 A182 1 Y182 N183 = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_183 : packedCheck N183 A183 7 Y183 N184 = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_184 : smallBaseCheck N184 2 B184 1 S184 N185 = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_185 : packedCheck N185 A185 3 Y185 N186 = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_186 : packedCheck N186 0 1 Y186 N187 = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_187 : smallBaseCheck N187 3 B187 1 S187 N188 = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_188 : packedCheck N188 A188 3 Y188 N189 = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_189 : smallBaseCheck N189 4 B189 1 S189 N190 = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_190 : smallBaseCheck N190 1 B190 4 S190 N191 = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_191 : smallBaseCheck N191 2 B191 1 S191 N192 = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_192 : packedCheck N192 A192 3 Y192 N193 = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_193 : smallBaseCheck N193 2 B193 5 S193 N194 = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_194 : smallBaseCheck N194 2 B194 8 S194 N195 = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_195 : smallBaseCheck N195 1 B195 1 S195 N196 = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_196 : smallBaseCheck N196 3 B196 4 S196 N197 = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_197 : packedCheck N197 A197 1 Y197 N198 = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_198 : smallBaseCheck N198 5 B198 4 S198 N199 = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_199 : smallBaseCheck N199 4 B199 1 S199 N200 = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_200 : smallBaseCheck N200 2 B200 2 S200 N201 = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_201 : packedCheck N201 0 1 Y201 N202 = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_202 : packedCheck N202 0 1 Y202 N203 = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_203 : smallBaseCheck N203 2 B203 2 S203 N204 = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_204 : packedCheck N204 A204 13 Y204 N205 = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_205 : smallBaseCheck N205 3 B205 1 S205 N206 = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_206 : packedCheck N206 0 1 Y206 N207 = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_207 : packedCheck N207 A207 1 Y207 N208 = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_208 : smallBaseCheck N208 2 B208 2 S208 N209 = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_209 : smallBaseCheck N209 7 B209 1 S209 N210 = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_210 : smallBaseCheck N210 3 B210 3 S210 N211 = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_211 : smallBaseCheck N211 2 B211 2 S211 N212 = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_212 : smallBaseCheck N212 2 B212 1 S212 N213 = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_213 : smallBaseCheck N213 1 B213 2 S213 N214 = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_214 : smallBaseCheck N214 1 B214 2 S214 N215 = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_215 : packedCheck N215 A215 1 Y215 N216 = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_216 : smallBaseCheck N216 2 B216 1 S216 N217 = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_217 : smallBaseCheck N217 2 B217 2 S217 N218 = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_218 : smallBaseCheck N218 2 B218 2 S218 N219 = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_219 : smallBaseCheck N219 2 B219 1 S219 N220 = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_220 : packedCheck N220 0 7 Y220 N221 = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_221 : smallBaseCheck N221 1 B221 4 S221 N222 = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_222 : packedCheck N222 0 5 Y222 N223 = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_223 : packedCheck N223 0 1 Y223 N224 = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_224 : smallBaseCheck N224 4 B224 1 S224 N225 = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_225 : packedCheck N225 A225 1 Y225 N226 = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_226 : smallBaseCheck N226 2 B226 7 S226 N227 = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_227 : smallBaseCheck N227 4 B227 13 S227 N228 = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_228 : smallBaseCheck N228 4 B228 4 S228 N229 = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_229 : packedCheck N229 0 3 Y229 N230 = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_230 : smallBaseCheck N230 2 B230 2 S230 N231 = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_231 : packedCheck N231 0 1 Y231 N232 = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_232 : smallBaseCheck N232 6 B232 5 S232 N233 = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_233 : smallBaseCheck N233 1 B233 1 S233 N234 = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_234 : packedCheck N234 0 1 Y234 N235 = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_235 : smallBaseCheck N235 2 B235 7 S235 N236 = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_236 : smallBaseCheck N236 1 B236 1 S236 N237 = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_237 : packedCheck N237 0 2 Y237 N238 = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_238 : smallBaseCheck N238 1 B238 1 S238 N239 = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_239 : packedCheck N239 A239 1 Y239 N240 = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_240 : smallBaseCheck N240 2 B240 7 S240 N241 = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_241 : packedCheck N241 A241 1 Y241 N242 = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_242 : packedCheck N242 0 3 Y242 N243 = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_243 : packedCheck N243 0 3 Y243 N244 = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_244 : packedCheck N244 0 5 Y244 N245 = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_245 : packedCheck N245 0 2 Y245 N246 = true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem terminal_2 : Nat.Prime 2 := by norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem terminal_3 : Nat.Prime 3 := by norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem terminal_2707 : Nat.Prime 2707 := by norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem terminal_5849 : Nat.Prime 5849 := by norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem terminal_5 : Nat.Prime 5 := by norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem terminal_4289 : Nat.Prime 4289 := by norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem terminal_85781 : Nat.Prime 85781 := by
  apply pratt 85781 2 [(2, 2), (5, 1), (4289, 1)] (by decide +kernel) (by decide)
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rintro qk (h | h | h) <;> subst qk
  · exact terminal_2
  · exact terminal_5
  · exact terminal_4289

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem terminal_1715621 : Nat.Prime 1715621 := by
  apply pratt 1715621 2 [(2, 2), (5, 1), (85781, 1)] (by decide +kernel) (by decide)
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rintro qk (h | h | h) <;> subst qk
  · exact terminal_2
  · exact terminal_5
  · exact terminal_85781

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem terminal_977898390800509 : Nat.Prime 977898390800509 := by
  apply pratt 977898390800509 2 [(2, 2), (3, 2), (2707, 1), (5849, 1), (1715621, 1)] (by decide +kernel) (by decide)
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rintro qk (h | h | h | h | h) <;> subst qk
  · exact terminal_2
  · exact terminal_3
  · exact terminal_2707
  · exact terminal_5849
  · exact terminal_1715621

theorem link_245 : Nat.Prime N245 :=
  packedSound N245 0 2 Y245 N246 terminal_977898390800509 cert_245

theorem link_244 : Nat.Prime N244 :=
  packedSound N244 0 5 Y244 N245 link_245 cert_244

theorem link_243 : Nat.Prime N243 :=
  packedSound N243 0 3 Y243 N244 link_244 cert_243

theorem link_242 : Nat.Prime N242 :=
  packedSound N242 0 3 Y242 N243 link_243 cert_242

theorem link_241 : Nat.Prime N241 :=
  packedSound N241 A241 1 Y241 N242 link_242 cert_241

theorem link_240 : Nat.Prime N240 :=
  smallBaseSound N240 2 B240 7 S240 N241 link_241 cert_240

theorem link_239 : Nat.Prime N239 :=
  packedSound N239 A239 1 Y239 N240 link_240 cert_239

theorem link_238 : Nat.Prime N238 :=
  smallBaseSound N238 1 B238 1 S238 N239 link_239 cert_238

theorem link_237 : Nat.Prime N237 :=
  packedSound N237 0 2 Y237 N238 link_238 cert_237

theorem link_236 : Nat.Prime N236 :=
  smallBaseSound N236 1 B236 1 S236 N237 link_237 cert_236

theorem link_235 : Nat.Prime N235 :=
  smallBaseSound N235 2 B235 7 S235 N236 link_236 cert_235

theorem link_234 : Nat.Prime N234 :=
  packedSound N234 0 1 Y234 N235 link_235 cert_234

theorem link_233 : Nat.Prime N233 :=
  smallBaseSound N233 1 B233 1 S233 N234 link_234 cert_233

theorem link_232 : Nat.Prime N232 :=
  smallBaseSound N232 6 B232 5 S232 N233 link_233 cert_232

theorem link_231 : Nat.Prime N231 :=
  packedSound N231 0 1 Y231 N232 link_232 cert_231

theorem link_230 : Nat.Prime N230 :=
  smallBaseSound N230 2 B230 2 S230 N231 link_231 cert_230

theorem link_229 : Nat.Prime N229 :=
  packedSound N229 0 3 Y229 N230 link_230 cert_229

theorem link_228 : Nat.Prime N228 :=
  smallBaseSound N228 4 B228 4 S228 N229 link_229 cert_228

theorem link_227 : Nat.Prime N227 :=
  smallBaseSound N227 4 B227 13 S227 N228 link_228 cert_227

theorem link_226 : Nat.Prime N226 :=
  smallBaseSound N226 2 B226 7 S226 N227 link_227 cert_226

theorem link_225 : Nat.Prime N225 :=
  packedSound N225 A225 1 Y225 N226 link_226 cert_225

theorem link_224 : Nat.Prime N224 :=
  smallBaseSound N224 4 B224 1 S224 N225 link_225 cert_224

theorem link_223 : Nat.Prime N223 :=
  packedSound N223 0 1 Y223 N224 link_224 cert_223

theorem link_222 : Nat.Prime N222 :=
  packedSound N222 0 5 Y222 N223 link_223 cert_222

theorem link_221 : Nat.Prime N221 :=
  smallBaseSound N221 1 B221 4 S221 N222 link_222 cert_221

theorem link_220 : Nat.Prime N220 :=
  packedSound N220 0 7 Y220 N221 link_221 cert_220

theorem link_219 : Nat.Prime N219 :=
  smallBaseSound N219 2 B219 1 S219 N220 link_220 cert_219

theorem link_218 : Nat.Prime N218 :=
  smallBaseSound N218 2 B218 2 S218 N219 link_219 cert_218

theorem link_217 : Nat.Prime N217 :=
  smallBaseSound N217 2 B217 2 S217 N218 link_218 cert_217

theorem link_216 : Nat.Prime N216 :=
  smallBaseSound N216 2 B216 1 S216 N217 link_217 cert_216

theorem link_215 : Nat.Prime N215 :=
  packedSound N215 A215 1 Y215 N216 link_216 cert_215

theorem link_214 : Nat.Prime N214 :=
  smallBaseSound N214 1 B214 2 S214 N215 link_215 cert_214

theorem link_213 : Nat.Prime N213 :=
  smallBaseSound N213 1 B213 2 S213 N214 link_214 cert_213

theorem link_212 : Nat.Prime N212 :=
  smallBaseSound N212 2 B212 1 S212 N213 link_213 cert_212

theorem link_211 : Nat.Prime N211 :=
  smallBaseSound N211 2 B211 2 S211 N212 link_212 cert_211

theorem link_210 : Nat.Prime N210 :=
  smallBaseSound N210 3 B210 3 S210 N211 link_211 cert_210

theorem link_209 : Nat.Prime N209 :=
  smallBaseSound N209 7 B209 1 S209 N210 link_210 cert_209

theorem link_208 : Nat.Prime N208 :=
  smallBaseSound N208 2 B208 2 S208 N209 link_209 cert_208

theorem link_207 : Nat.Prime N207 :=
  packedSound N207 A207 1 Y207 N208 link_208 cert_207

theorem link_206 : Nat.Prime N206 :=
  packedSound N206 0 1 Y206 N207 link_207 cert_206

theorem link_205 : Nat.Prime N205 :=
  smallBaseSound N205 3 B205 1 S205 N206 link_206 cert_205

theorem link_204 : Nat.Prime N204 :=
  packedSound N204 A204 13 Y204 N205 link_205 cert_204

theorem link_203 : Nat.Prime N203 :=
  smallBaseSound N203 2 B203 2 S203 N204 link_204 cert_203

theorem link_202 : Nat.Prime N202 :=
  packedSound N202 0 1 Y202 N203 link_203 cert_202

theorem link_201 : Nat.Prime N201 :=
  packedSound N201 0 1 Y201 N202 link_202 cert_201

theorem link_200 : Nat.Prime N200 :=
  smallBaseSound N200 2 B200 2 S200 N201 link_201 cert_200

theorem link_199 : Nat.Prime N199 :=
  smallBaseSound N199 4 B199 1 S199 N200 link_200 cert_199

theorem link_198 : Nat.Prime N198 :=
  smallBaseSound N198 5 B198 4 S198 N199 link_199 cert_198

theorem link_197 : Nat.Prime N197 :=
  packedSound N197 A197 1 Y197 N198 link_198 cert_197

theorem link_196 : Nat.Prime N196 :=
  smallBaseSound N196 3 B196 4 S196 N197 link_197 cert_196

theorem link_195 : Nat.Prime N195 :=
  smallBaseSound N195 1 B195 1 S195 N196 link_196 cert_195

theorem link_194 : Nat.Prime N194 :=
  smallBaseSound N194 2 B194 8 S194 N195 link_195 cert_194

theorem link_193 : Nat.Prime N193 :=
  smallBaseSound N193 2 B193 5 S193 N194 link_194 cert_193

theorem link_192 : Nat.Prime N192 :=
  packedSound N192 A192 3 Y192 N193 link_193 cert_192

theorem link_191 : Nat.Prime N191 :=
  smallBaseSound N191 2 B191 1 S191 N192 link_192 cert_191

theorem link_190 : Nat.Prime N190 :=
  smallBaseSound N190 1 B190 4 S190 N191 link_191 cert_190

theorem link_189 : Nat.Prime N189 :=
  smallBaseSound N189 4 B189 1 S189 N190 link_190 cert_189

theorem link_188 : Nat.Prime N188 :=
  packedSound N188 A188 3 Y188 N189 link_189 cert_188

theorem link_187 : Nat.Prime N187 :=
  smallBaseSound N187 3 B187 1 S187 N188 link_188 cert_187

theorem link_186 : Nat.Prime N186 :=
  packedSound N186 0 1 Y186 N187 link_187 cert_186

theorem link_185 : Nat.Prime N185 :=
  packedSound N185 A185 3 Y185 N186 link_186 cert_185

theorem link_184 : Nat.Prime N184 :=
  smallBaseSound N184 2 B184 1 S184 N185 link_185 cert_184

theorem link_183 : Nat.Prime N183 :=
  packedSound N183 A183 7 Y183 N184 link_184 cert_183

theorem link_182 : Nat.Prime N182 :=
  packedSound N182 A182 1 Y182 N183 link_183 cert_182

theorem link_181 : Nat.Prime N181 :=
  smallBaseSound N181 2 B181 1 S181 N182 link_182 cert_181

theorem link_180 : Nat.Prime N180 :=
  packedSound N180 0 1 Y180 N181 link_181 cert_180

theorem link_179 : Nat.Prime N179 :=
  smallBaseSound N179 1 B179 1 S179 N180 link_180 cert_179

theorem link_178 : Nat.Prime N178 :=
  smallBaseSound N178 2 B178 12 S178 N179 link_179 cert_178

theorem link_177 : Nat.Prime N177 :=
  smallBaseSound N177 1 B177 2 S177 N178 link_178 cert_177

theorem link_176 : Nat.Prime N176 :=
  packedSound N176 A176 29 Y176 N177 link_177 cert_176

theorem link_175 : Nat.Prime N175 :=
  smallBaseSound N175 3 B175 2 S175 N176 link_176 cert_175

theorem link_174 : Nat.Prime N174 :=
  smallBaseSound N174 1 B174 1 S174 N175 link_175 cert_174

theorem link_173 : Nat.Prime N173 :=
  smallBaseSound N173 2 B173 1 S173 N174 link_174 cert_173

theorem link_172 : Nat.Prime N172 :=
  smallBaseSound N172 1 B172 2 S172 N173 link_173 cert_172

theorem link_171 : Nat.Prime N171 :=
  smallBaseSound N171 3 B171 4 S171 N172 link_172 cert_171

theorem link_170 : Nat.Prime N170 :=
  packedSound N170 A170 13 Y170 N171 link_171 cert_170

theorem link_169 : Nat.Prime N169 :=
  smallBaseSound N169 1 B169 3 S169 N170 link_170 cert_169

theorem link_168 : Nat.Prime N168 :=
  packedSound N168 A168 1 Y168 N169 link_169 cert_168

theorem link_167 : Nat.Prime N167 :=
  smallBaseSound N167 1 B167 5 S167 N168 link_168 cert_167

theorem link_166 : Nat.Prime N166 :=
  smallBaseSound N166 1 B166 2 S166 N167 link_167 cert_166

theorem link_165 : Nat.Prime N165 :=
  packedSound N165 0 1 Y165 N166 link_166 cert_165

theorem link_164 : Nat.Prime N164 :=
  packedSound N164 A164 1 Y164 N165 link_165 cert_164

theorem link_163 : Nat.Prime N163 :=
  smallBaseSound N163 5 B163 1 S163 N164 link_164 cert_163

theorem link_162 : Nat.Prime N162 :=
  packedSound N162 A162 5 Y162 N163 link_163 cert_162

theorem link_161 : Nat.Prime N161 :=
  smallBaseSound N161 3 B161 1 S161 N162 link_162 cert_161

theorem link_160 : Nat.Prime N160 :=
  smallBaseSound N160 1 B160 4 S160 N161 link_161 cert_160

theorem link_159 : Nat.Prime N159 :=
  packedSound N159 A159 11 Y159 N160 link_160 cert_159

theorem link_158 : Nat.Prime N158 :=
  smallBaseSound N158 1 B158 1 S158 N159 link_159 cert_158

theorem link_157 : Nat.Prime N157 :=
  smallBaseSound N157 1 B157 3 S157 N158 link_158 cert_157

theorem link_156 : Nat.Prime N156 :=
  smallBaseSound N156 1 B156 2 S156 N157 link_157 cert_156

theorem link_155 : Nat.Prime N155 :=
  smallBaseSound N155 4 B155 7 S155 N156 link_156 cert_155

theorem link_154 : Nat.Prime N154 :=
  packedSound N154 A154 7 Y154 N155 link_155 cert_154

theorem link_153 : Nat.Prime N153 :=
  smallBaseSound N153 2 B153 2 S153 N154 link_154 cert_153

theorem link_152 : Nat.Prime N152 :=
  packedSound N152 A152 11 Y152 N153 link_153 cert_152

theorem link_151 : Nat.Prime N151 :=
  smallBaseSound N151 1 B151 1 S151 N152 link_152 cert_151

theorem link_150 : Nat.Prime N150 :=
  packedSound N150 A150 1 Y150 N151 link_151 cert_150

theorem link_149 : Nat.Prime N149 :=
  smallBaseSound N149 3 B149 1 S149 N150 link_150 cert_149

theorem link_148 : Nat.Prime N148 :=
  smallBaseSound N148 4 B148 15 S148 N149 link_149 cert_148

theorem link_147 : Nat.Prime N147 :=
  smallBaseSound N147 3 B147 2 S147 N148 link_148 cert_147

theorem link_146 : Nat.Prime N146 :=
  smallBaseSound N146 5 B146 1 S146 N147 link_147 cert_146

theorem link_145 : Nat.Prime N145 :=
  smallBaseSound N145 3 B145 2 S145 N146 link_146 cert_145

theorem link_144 : Nat.Prime N144 :=
  packedSound N144 A144 3 Y144 N145 link_145 cert_144

theorem link_143 : Nat.Prime N143 :=
  smallBaseSound N143 1 B143 1 S143 N144 link_144 cert_143

theorem link_142 : Nat.Prime N142 :=
  packedSound N142 A142 3 Y142 N143 link_143 cert_142

theorem link_141 : Nat.Prime N141 :=
  smallBaseSound N141 2 B141 4 S141 N142 link_142 cert_141

theorem link_140 : Nat.Prime N140 :=
  packedSound N140 A140 5 Y140 N141 link_141 cert_140

theorem link_139 : Nat.Prime N139 :=
  smallBaseSound N139 1 B139 3 S139 N140 link_140 cert_139

theorem link_138 : Nat.Prime N138 :=
  smallBaseSound N138 1 B138 6 S138 N139 link_139 cert_138

theorem link_137 : Nat.Prime N137 :=
  packedSound N137 A137 1 Y137 N138 link_138 cert_137

theorem link_136 : Nat.Prime N136 :=
  smallBaseSound N136 13 B136 3 S136 N137 link_137 cert_136

theorem link_135 : Nat.Prime N135 :=
  smallBaseSound N135 8 B135 2 S135 N136 link_136 cert_135

theorem link_134 : Nat.Prime N134 :=
  packedSound N134 A134 1 Y134 N135 link_135 cert_134

theorem link_133 : Nat.Prime N133 :=
  packedSound N133 A133 5 Y133 N134 link_134 cert_133

theorem link_132 : Nat.Prime N132 :=
  packedSound N132 A132 3 Y132 N133 link_133 cert_132

theorem link_131 : Nat.Prime N131 :=
  smallBaseSound N131 1 B131 2 S131 N132 link_132 cert_131

theorem link_130 : Nat.Prime N130 :=
  packedSound N130 A130 7 Y130 N131 link_131 cert_130

theorem link_129 : Nat.Prime N129 :=
  packedSound N129 A129 3 Y129 N130 link_130 cert_129

theorem link_128 : Nat.Prime N128 :=
  smallBaseSound N128 2 B128 4 S128 N129 link_129 cert_128

theorem link_127 : Nat.Prime N127 :=
  smallBaseSound N127 2 B127 1 S127 N128 link_128 cert_127

theorem link_126 : Nat.Prime N126 :=
  smallBaseSound N126 7 B126 3 S126 N127 link_127 cert_126

theorem link_125 : Nat.Prime N125 :=
  smallBaseSound N125 3 B125 1 S125 N126 link_126 cert_125

theorem link_124 : Nat.Prime N124 :=
  smallBaseSound N124 1 B124 2 S124 N125 link_125 cert_124

theorem link_123 : Nat.Prime N123 :=
  smallBaseSound N123 3 B123 4 S123 N124 link_124 cert_123

theorem link_122 : Nat.Prime N122 :=
  smallBaseSound N122 7 B122 1 S122 N123 link_123 cert_122

theorem link_121 : Nat.Prime N121 :=
  packedSound N121 A121 1 Y121 N122 link_122 cert_121

theorem link_120 : Nat.Prime N120 :=
  smallBaseSound N120 4 B120 4 S120 N121 link_121 cert_120

theorem link_119 : Nat.Prime N119 :=
  smallBaseSound N119 2 B119 2 S119 N120 link_120 cert_119

theorem link_118 : Nat.Prime N118 :=
  smallBaseSound N118 1 B118 2 S118 N119 link_119 cert_118

theorem link_117 : Nat.Prime N117 :=
  smallBaseSound N117 2 B117 6 S117 N118 link_118 cert_117

theorem link_116 : Nat.Prime N116 :=
  smallBaseSound N116 2 B116 1 S116 N117 link_117 cert_116

theorem link_115 : Nat.Prime N115 :=
  smallBaseSound N115 3 B115 2 S115 N116 link_116 cert_115

theorem link_114 : Nat.Prime N114 :=
  smallBaseSound N114 1 B114 1 S114 N115 link_115 cert_114

theorem link_113 : Nat.Prime N113 :=
  smallBaseSound N113 1 B113 3 S113 N114 link_114 cert_113

theorem link_112 : Nat.Prime N112 :=
  smallBaseSound N112 4 B112 2 S112 N113 link_113 cert_112

theorem link_111 : Nat.Prime N111 :=
  smallBaseSound N111 3 B111 2 S111 N112 link_112 cert_111

theorem link_110 : Nat.Prime N110 :=
  packedSound N110 A110 3 Y110 N111 link_111 cert_110

theorem link_109 : Nat.Prime N109 :=
  smallBaseSound N109 1 B109 2 S109 N110 link_110 cert_109

theorem link_108 : Nat.Prime N108 :=
  smallBaseSound N108 5 B108 1 S108 N109 link_109 cert_108

theorem link_107 : Nat.Prime N107 :=
  smallBaseSound N107 1 B107 1 S107 N108 link_108 cert_107

theorem link_106 : Nat.Prime N106 :=
  smallBaseSound N106 1 B106 1 S106 N107 link_107 cert_106

theorem link_105 : Nat.Prime N105 :=
  smallBaseSound N105 2 B105 5 S105 N106 link_106 cert_105

theorem link_104 : Nat.Prime N104 :=
  smallBaseSound N104 2 B104 1 S104 N105 link_105 cert_104

theorem link_103 : Nat.Prime N103 :=
  smallBaseSound N103 2 B103 1 S103 N104 link_104 cert_103

theorem link_102 : Nat.Prime N102 :=
  packedSound N102 A102 1 Y102 N103 link_103 cert_102

theorem link_101 : Nat.Prime N101 :=
  smallBaseSound N101 2 B101 1 S101 N102 link_102 cert_101

theorem link_100 : Nat.Prime N100 :=
  packedSound N100 A100 3 Y100 N101 link_101 cert_100

theorem link_99 : Nat.Prime N99 :=
  smallBaseSound N99 1 B99 2 S99 N100 link_100 cert_99

theorem link_98 : Nat.Prime N98 :=
  smallBaseSound N98 2 B98 1 S98 N99 link_99 cert_98

theorem link_97 : Nat.Prime N97 :=
  packedSound N97 A97 1 Y97 N98 link_98 cert_97

theorem link_96 : Nat.Prime N96 :=
  packedSound N96 A96 1 Y96 N97 link_97 cert_96

theorem link_95 : Nat.Prime N95 :=
  smallBaseSound N95 3 B95 1 S95 N96 link_96 cert_95

theorem link_94 : Nat.Prime N94 :=
  smallBaseSound N94 3 B94 1 S94 N95 link_95 cert_94

theorem link_93 : Nat.Prime N93 :=
  smallBaseSound N93 4 B93 4 S93 N94 link_94 cert_93

theorem link_92 : Nat.Prime N92 :=
  smallBaseSound N92 1 B92 1 S92 N93 link_93 cert_92

theorem link_91 : Nat.Prime N91 :=
  smallBaseSound N91 2 B91 2 S91 N92 link_92 cert_91

theorem link_90 : Nat.Prime N90 :=
  smallBaseSound N90 1 B90 2 S90 N91 link_91 cert_90

theorem link_89 : Nat.Prime N89 :=
  packedSound N89 0 1 Y89 N90 link_90 cert_89

theorem link_88 : Nat.Prime N88 :=
  smallBaseSound N88 1 B88 2 S88 N89 link_89 cert_88

theorem link_87 : Nat.Prime N87 :=
  packedSound N87 A87 3 Y87 N88 link_88 cert_87

theorem link_86 : Nat.Prime N86 :=
  smallBaseSound N86 5 B86 5 S86 N87 link_87 cert_86

theorem link_85 : Nat.Prime N85 :=
  smallBaseSound N85 2 B85 4 S85 N86 link_86 cert_85

theorem link_84 : Nat.Prime N84 :=
  packedSound N84 A84 13 Y84 N85 link_85 cert_84

theorem link_83 : Nat.Prime N83 :=
  smallBaseSound N83 3 B83 2 S83 N84 link_84 cert_83

theorem link_82 : Nat.Prime N82 :=
  packedSound N82 0 1 Y82 N83 link_83 cert_82

theorem link_81 : Nat.Prime N81 :=
  smallBaseSound N81 1 B81 1 S81 N82 link_82 cert_81

theorem link_80 : Nat.Prime N80 :=
  smallBaseSound N80 1 B80 1 S80 N81 link_81 cert_80

theorem link_79 : Nat.Prime N79 :=
  smallBaseSound N79 1 B79 5 S79 N80 link_80 cert_79

theorem link_78 : Nat.Prime N78 :=
  packedSound N78 A78 3 Y78 N79 link_79 cert_78

theorem link_77 : Nat.Prime N77 :=
  smallBaseSound N77 5 B77 8 S77 N78 link_78 cert_77

theorem link_76 : Nat.Prime N76 :=
  smallBaseSound N76 1 B76 1 S76 N77 link_77 cert_76

theorem link_75 : Nat.Prime N75 :=
  smallBaseSound N75 8 B75 7 S75 N76 link_76 cert_75

theorem link_74 : Nat.Prime N74 :=
  packedSound N74 A74 3 Y74 N75 link_75 cert_74

theorem link_73 : Nat.Prime N73 :=
  smallBaseSound N73 2 B73 2 S73 N74 link_74 cert_73

theorem link_72 : Nat.Prime N72 :=
  packedSound N72 A72 11 Y72 N73 link_73 cert_72

theorem link_71 : Nat.Prime N71 :=
  smallBaseSound N71 1 B71 2 S71 N72 link_72 cert_71

theorem link_70 : Nat.Prime N70 :=
  smallBaseSound N70 1 B70 2 S70 N71 link_71 cert_70

theorem link_69 : Nat.Prime N69 :=
  smallBaseSound N69 4 B69 6 S69 N70 link_70 cert_69

theorem link_68 : Nat.Prime N68 :=
  packedSound N68 A68 1 Y68 N69 link_69 cert_68

theorem link_67 : Nat.Prime N67 :=
  packedSound N67 A67 1 Y67 N68 link_68 cert_67

theorem link_66 : Nat.Prime N66 :=
  smallBaseSound N66 3 B66 1 S66 N67 link_67 cert_66

theorem link_65 : Nat.Prime N65 :=
  smallBaseSound N65 2 B65 1 S65 N66 link_66 cert_65

theorem link_64 : Nat.Prime N64 :=
  smallBaseSound N64 4 B64 4 S64 N65 link_65 cert_64

theorem link_63 : Nat.Prime N63 :=
  smallBaseSound N63 3 B63 2 S63 N64 link_64 cert_63

theorem link_62 : Nat.Prime N62 :=
  smallBaseSound N62 5 B62 11 S62 N63 link_63 cert_62

theorem link_61 : Nat.Prime N61 :=
  smallBaseSound N61 3 B61 1 S61 N62 link_62 cert_61

theorem link_60 : Nat.Prime N60 :=
  smallBaseSound N60 2 B60 2 S60 N61 link_61 cert_60

theorem link_59 : Nat.Prime N59 :=
  smallBaseSound N59 2 B59 2 S59 N60 link_60 cert_59

theorem link_58 : Nat.Prime N58 :=
  smallBaseSound N58 1 B58 3 S58 N59 link_59 cert_58

theorem link_57 : Nat.Prime N57 :=
  smallBaseSound N57 8 B57 3 S57 N58 link_58 cert_57

theorem link_56 : Nat.Prime N56 :=
  smallBaseSound N56 2 B56 1 S56 N57 link_57 cert_56

theorem link_55 : Nat.Prime N55 :=
  smallBaseSound N55 1 B55 1 S55 N56 link_56 cert_55

theorem link_54 : Nat.Prime N54 :=
  smallBaseSound N54 1 B54 9 S54 N55 link_55 cert_54

theorem link_53 : Nat.Prime N53 :=
  smallBaseSound N53 1 B53 1 S53 N54 link_54 cert_53

theorem link_52 : Nat.Prime N52 :=
  smallBaseSound N52 1 B52 1 S52 N53 link_53 cert_52

theorem link_51 : Nat.Prime N51 :=
  packedSound N51 A51 5 Y51 N52 link_52 cert_51

theorem link_50 : Nat.Prime N50 :=
  packedSound N50 A50 1 Y50 N51 link_51 cert_50

theorem link_49 : Nat.Prime N49 :=
  smallBaseSound N49 1 B49 6 S49 N50 link_50 cert_49

theorem link_48 : Nat.Prime N48 :=
  smallBaseSound N48 1 B48 2 S48 N49 link_49 cert_48

theorem link_47 : Nat.Prime N47 :=
  smallBaseSound N47 4 B47 15 S47 N48 link_48 cert_47

theorem link_46 : Nat.Prime N46 :=
  smallBaseSound N46 3 B46 6 S46 N47 link_47 cert_46

theorem link_45 : Nat.Prime N45 :=
  packedSound N45 A45 7 Y45 N46 link_46 cert_45

theorem link_44 : Nat.Prime N44 :=
  smallBaseSound N44 3 B44 1 S44 N45 link_45 cert_44

theorem link_43 : Nat.Prime N43 :=
  smallBaseSound N43 1 B43 2 S43 N44 link_44 cert_43

theorem link_42 : Nat.Prime N42 :=
  packedSound N42 A42 11 Y42 N43 link_43 cert_42

theorem link_41 : Nat.Prime N41 :=
  smallBaseSound N41 7 B41 1 S41 N42 link_42 cert_41

theorem link_40 : Nat.Prime N40 :=
  smallBaseSound N40 2 B40 1 S40 N41 link_41 cert_40

theorem link_39 : Nat.Prime N39 :=
  packedSound N39 A39 3 Y39 N40 link_40 cert_39

theorem link_38 : Nat.Prime N38 :=
  smallBaseSound N38 3 B38 2 S38 N39 link_39 cert_38

theorem link_37 : Nat.Prime N37 :=
  smallBaseSound N37 1 B37 1 S37 N38 link_38 cert_37

theorem link_36 : Nat.Prime N36 :=
  smallBaseSound N36 2 B36 4 S36 N37 link_37 cert_36

theorem link_35 : Nat.Prime N35 :=
  smallBaseSound N35 2 B35 1 S35 N36 link_36 cert_35

theorem link_34 : Nat.Prime N34 :=
  smallBaseSound N34 7 B34 1 S34 N35 link_35 cert_34

theorem link_33 : Nat.Prime N33 :=
  smallBaseSound N33 3 B33 4 S33 N34 link_34 cert_33

theorem link_32 : Nat.Prime N32 :=
  smallBaseSound N32 3 B32 1 S32 N33 link_33 cert_32

theorem link_31 : Nat.Prime N31 :=
  smallBaseSound N31 2 B31 3 S31 N32 link_32 cert_31

theorem link_30 : Nat.Prime N30 :=
  packedSound N30 A30 1 Y30 N31 link_31 cert_30

theorem link_29 : Nat.Prime N29 :=
  smallBaseSound N29 1 B29 3 S29 N30 link_30 cert_29

theorem link_28 : Nat.Prime N28 :=
  smallBaseSound N28 2 B28 3 S28 N29 link_29 cert_28

theorem link_27 : Nat.Prime N27 :=
  packedSound N27 A27 11 Y27 N28 link_28 cert_27

theorem link_26 : Nat.Prime N26 :=
  smallBaseSound N26 1 B26 1 S26 N27 link_27 cert_26

theorem link_25 : Nat.Prime N25 :=
  smallBaseSound N25 1 B25 2 S25 N26 link_26 cert_25

theorem link_24 : Nat.Prime N24 :=
  smallBaseSound N24 3 B24 1 S24 N25 link_25 cert_24

theorem link_23 : Nat.Prime N23 :=
  smallBaseSound N23 1 B23 2 S23 N24 link_24 cert_23

theorem link_22 : Nat.Prime N22 :=
  smallBaseSound N22 2 B22 5 S22 N23 link_23 cert_22

theorem link_21 : Nat.Prime N21 :=
  packedSound N21 A21 1 Y21 N22 link_22 cert_21

theorem link_20 : Nat.Prime N20 :=
  packedSound N20 A20 2 Y20 N21 link_21 cert_20

theorem link_19 : Nat.Prime N19 :=
  smallBaseSound N19 1 B19 1 S19 N20 link_20 cert_19

theorem link_18 : Nat.Prime N18 :=
  packedSound N18 A18 1 Y18 N19 link_19 cert_18

theorem link_17 : Nat.Prime N17 :=
  packedSound N17 A17 1 Y17 N18 link_18 cert_17

theorem link_16 : Nat.Prime N16 :=
  smallBaseSound N16 17 B16 1 S16 N17 link_17 cert_16

theorem link_15 : Nat.Prime N15 :=
  smallBaseSound N15 2 B15 1 S15 N16 link_16 cert_15

theorem link_14 : Nat.Prime N14 :=
  smallBaseSound N14 3 B14 4 S14 N15 link_15 cert_14

theorem link_13 : Nat.Prime N13 :=
  packedSound N13 A13 1 Y13 N14 link_14 cert_13

theorem link_12 : Nat.Prime N12 :=
  packedSound N12 A12 2 Y12 N13 link_13 cert_12

theorem link_11 : Nat.Prime N11 :=
  packedSound N11 A11 1 Y11 N12 link_12 cert_11

theorem link_10 : Nat.Prime N10 :=
  packedSound N10 A10 1 Y10 N11 link_11 cert_10

theorem link_9 : Nat.Prime N9 :=
  smallBaseSound N9 3 B9 1 S9 N10 link_10 cert_9

theorem link_8 : Nat.Prime N8 :=
  smallBaseSound N8 1 B8 1 S8 N9 link_9 cert_8

theorem link_7 : Nat.Prime N7 :=
  packedSound N7 A7 2 Y7 N8 link_8 cert_7

theorem link_6 : Nat.Prime N6 :=
  smallBaseSound N6 1 B6 2 S6 N7 link_7 cert_6

theorem link_5 : Nat.Prime N5 :=
  packedSound N5 A5 1 Y5 N6 link_6 cert_5

theorem link_4 : Nat.Prime N4 :=
  packedSound N4 A4 2 Y4 N5 link_5 cert_4

theorem link_3 : Nat.Prime N3 :=
  smallBaseSound N3 1 B3 1 S3 N4 link_4 cert_3

theorem link_2 : Nat.Prime N2 :=
  packedSound N2 A2 2 Y2 N3 link_3 cert_2

theorem link_1 : Nat.Prime N1 :=
  packedSound N1 A1 1 Y1 N2 link_2 cert_1

theorem link_0 : Nat.Prime N0 :=
  packedSound N0 A0 1 Y0 N1 link_1 cert_0

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem witnessPrime : Nat.Prime N0 := link_0

end A113889Index62

-- The prime-rank calculation follows @Interne52105110, PR #211385
-- at d19802cfc0bb4ff10cf894d84878c4123c8753dd (Apache-2.0).
namespace Prime62Witness

open OMA.S_oeis_a113889 in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem rank : prime 62 = 293 := by
  have h : Nat.count Nat.Prime 293 = 61 := by decide +kernel
  simpa only [prime, h] using
    (Nat.nth_count (p := Nat.Prime) (by decide +kernel : Nat.Prime 293))

def witness : ℕ := A113889Index62.N0

open OMA.S_oeis_a113889 in
set_option maxRecDepth 20000 in
theorem witness_eq : prefixed 2502 293 = witness := by decide +kernel

open OMA.S_oeis_a113889 in
theorem has_prime (h : witness.Prime) : HasPrime 62 := by
  exact ⟨2502, by decide, by rwa [rank, witness_eq]⟩

end Prime62Witness

theorem OMA.solution : OMA.R_oeis_a113889_R1_H1_R1.H3 :=
  Prime62Witness.has_prime A113889Index62.witnessPrime
