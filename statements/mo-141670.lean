import Mathlib

/-!
# Noncommutative local rings of orders 64 and 128
https://mathoverflow.net/questions/141670

An orbit parametrization. For each additive group of the prescribed order,
choose a point and a subset of its additive endomorphisms. Compute the
simultaneous commutant by linear equations. Keep the data if evaluation at
the point is bijective, two operators fail to commute, and every operator
or its complement permutes the group. Identify commutants by additive
change of coordinates carrying the marked points to one another.
The input operators need not satisfy any multiplication table.
-/

namespace OMA.S_mo_141670

structure Data (n : ℕ) where
  A : Type
  [group : AddCommGroup A]
  size : Nat.card A = n
  point : A
  ops : Set (AddMonoid.End A)

instance {n : ℕ} (d : Data n) : AddCommGroup d.A := d.group

variable {n : ℕ}

abbrev C (d : Data n) := Subring.centralizer d.ops

def ev (d : Data n) : C d →+ d.A where
  toFun f := f.val d.point
  map_zero' := rfl
  map_add' _ _ := rfl

def Good (d : Data n) : Prop :=
  Function.Bijective (ev d) ∧
  (∃ f g : C d, ∃ x : d.A, f.val (g.val x) ≠ g.val (f.val x)) ∧
  ∀ f : C d, Function.Bijective f.val ∨ Function.Bijective (fun x => x - f.val x)

def Conjugate (d e : Data n) : Prop :=
  ∃ u : d.A ≃+ e.A, u d.point = e.point ∧
    ∀ f : C d, ∃ g : C e, ∀ x, u (f.val x) = g.val (u x)

def Target (n : ℕ) (R : Type) [Ring R] : Prop :=
  Nat.card R = n ∧ IsLocalRing R ∧ ∃ a b : R, a * b ≠ b * a

theorem main : ∀ n : ℕ, n = 64 ∨ n = 128 →
    (∀ (R : Type) [Ring R], Target n R ↔
      ∃ d : Data n, Good d ∧ Nonempty (R ≃+* C d)) ∧
    (∀ d e : Data n, Good d → Good e →
      (Nonempty (C d ≃+* C e) ↔ Conjugate d e)) := by sorry

end OMA.S_mo_141670
