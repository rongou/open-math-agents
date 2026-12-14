import Mathlib.RingTheory.Congruence.Basic

/-!
# Quotient of a ring by a central idempotent ideal is isomorphic to the complementary corner ring

Source: https://mathoverflow.net/questions/331332 (comment 1 on the question).
Credit: @yhay81

The comment states that for a central projection $p$ in a von Neumann algebra $M$, the
quotient $M / pM$ is isomorphic to $(1 - p)M$. Here we state this algebraic isomorphism for
any unital ring $R$ and central idempotent $p \in R$ ($p^2 = p$, $pr = rp$ for all $r \in R$):
$e = 1 - p$ is a central idempotent, the corner $(1 - p)R = \{x \in R \mid (1 - p)x = x\}$
forms a unital ring with identity $1 - p$, and the quotient of $R$ by the two-sided ideal
$pR$ (via the ring congruence `x - y ∈ pR`) is ring-isomorphic to $(1 - p)R$.

Not stated here: the von Neumann algebra, weak* topology, and Clifford algebra aspects of the
question.
-/

namespace OMA.S_mo_331332

def idealCon {R : Type} [Ring R] (p : R) (hcomm : ∀ r : R, p * r = r * p) : RingCon R where
  r x y := ∃ r : R, x - y = p * r
  iseqv :=
    { refl := fun x => ⟨0, by rw [sub_self, mul_zero]⟩
      symm := fun ⟨r, hr⟩ => ⟨-r, by rw [← neg_sub, hr, mul_neg]⟩
      trans := fun ⟨r₁, h₁⟩ ⟨r₂, h₂⟩ =>
        ⟨r₁ + r₂, by rw [mul_add, ← h₁, ← h₂, sub_add_sub_cancel]⟩ }
  add' := fun ⟨r₁, h₁⟩ ⟨r₂, h₂⟩ =>
    ⟨r₁ + r₂, by rw [mul_add, ← h₁, ← h₂, add_sub_add_comm]⟩
  mul' := fun {a₁ b₁ a₂ b₂} ⟨r₁, h₁⟩ ⟨r₂, h₂⟩ =>
    ⟨r₁ * a₂ + b₁ * r₂, by
      calc a₁ * a₂ - b₁ * b₂
          = (a₁ - b₁) * a₂ + b₁ * (a₂ - b₂) := by rw [sub_mul, mul_sub, sub_add_sub_cancel]
        _ = (p * r₁) * a₂ + b₁ * (p * r₂) := by rw [h₁, h₂]
        _ = p * (r₁ * a₂) + (b₁ * p) * r₂ := by rw [mul_assoc, mul_assoc]
        _ = p * (r₁ * a₂) + (p * b₁) * r₂ := by rw [← hcomm b₁]
        _ = p * (r₁ * a₂ + b₁ * r₂) := by rw [mul_add, mul_assoc]⟩

abbrev Corner (R : Type) [Ring R] (e : R) : Type :=
  {x : R // e * x = x}

abbrev cornerRing {R : Type} [Ring R] (e : R) (he : e * e = e) (hcomm : ∀ r : R, e * r = r * e) :
    Ring (Corner R e) where
  zero := ⟨0, mul_zero e⟩
  one := ⟨e, he⟩
  add x y := ⟨x.1 + y.1, by rw [mul_add, x.2, y.2]⟩
  neg x := ⟨-x.1, by rw [mul_neg, x.2]⟩
  sub x y := ⟨x.1 - y.1, by rw [mul_sub, x.2, y.2]⟩
  mul x y := ⟨x.1 * y.1, by rw [← mul_assoc, x.2]⟩
  add_assoc a b c := Subtype.ext (add_assoc a.1 b.1 c.1)
  zero_add a := Subtype.ext (zero_add a.1)
  add_zero a := Subtype.ext (add_zero a.1)
  nsmul n x := ⟨n • x.1, by rw [mul_smul_comm, x.2]⟩
  nsmul_zero x := Subtype.ext (zero_nsmul x.1)
  nsmul_succ n x := Subtype.ext (succ_nsmul x.1 n)
  zsmul n x := ⟨n • x.1, by rw [mul_smul_comm, x.2]⟩
  zsmul_zero' x := Subtype.ext (zero_zsmul x.1)
  zsmul_succ' n x := Subtype.ext (by
    change ((n.succ : ℕ) : ℤ) • x.1 = (n : ℤ) • x.1 + x.1
    rw [Nat.cast_succ, add_zsmul, one_zsmul])
  zsmul_neg' n x := Subtype.ext (by
    change (Int.negSucc n) • x.1 = -(((n.succ : ℕ) : ℤ) • x.1)
    rw [negSucc_zsmul, natCast_zsmul])
  neg_add_cancel a := Subtype.ext (neg_add_cancel a.1)
  add_comm a b := Subtype.ext (add_comm a.1 b.1)
  sub_eq_add_neg a b := Subtype.ext (sub_eq_add_neg a.1 b.1)
  left_distrib a b c := Subtype.ext (left_distrib a.1 b.1 c.1)
  right_distrib a b c := Subtype.ext (right_distrib a.1 b.1 c.1)
  zero_mul a := Subtype.ext (zero_mul a.1)
  mul_zero a := Subtype.ext (mul_zero a.1)
  mul_assoc a b c := Subtype.ext (mul_assoc a.1 b.1 c.1)
  one_mul a := Subtype.ext a.2
  mul_one a := Subtype.ext (by change a.1 * e = a.1; rw [← hcomm a.1, a.2])

theorem main :
    ∀ (R : Type) [Ring R] (p : R) (hp : p * p = p) (hcomm : ∀ r : R, p * r = r * p),
      ∃ (he : (1 - p) * (1 - p) = 1 - p) (he_comm : ∀ r : R, (1 - p) * r = r * (1 - p)),
        letI : Ring (Corner R (1 - p)) := cornerRing (1 - p) he he_comm
        Nonempty ((idealCon p hcomm).Quotient ≃+* Corner R (1 - p)) := by
  sorry

end OMA.S_mo_331332
