import Mathlib

/-! Source: https://mathoverflow.net/questions/40022 -/

namespace OMA.S_mo_40022

structure Tables (n : ℕ) where
  add : Fin n × Fin n → Fin n
  mul : Fin n × Fin n → Fin n
  zero : Fin n
  one : Fin n

def IsDioid {n : ℕ} (t : Tables n) : Prop :=
  (∀ x y z, t.add (t.add (x, y), z) = t.add (x, t.add (y, z))) ∧
  (∀ x y, t.add (x, y) = t.add (y, x)) ∧
  (∀ x, t.add (t.zero, x) = x ∧ t.add (x, x) = x) ∧
  (∀ x y z, t.mul (t.mul (x, y), z) = t.mul (x, t.mul (y, z))) ∧
  (∀ x, t.mul (t.one, x) = x ∧ t.mul (x, t.one) = x ∧
        t.mul (t.zero, x) = t.zero ∧ t.mul (x, t.zero) = t.zero) ∧
  (∀ x y z, t.mul (x, t.add (y, z)) = t.add (t.mul (x, y), t.mul (x, z)) ∧
        t.mul (t.add (x, y), z) = t.add (t.mul (x, z), t.mul (y, z)))

def IsMaxAddition {n : ℕ} (t : Tables n) : Prop :=
  ∃ e : Equiv.Perm (Fin n), ∀ x y, t.add (x, y) = e (max (e.symm x) (e.symm y))

/-- Upper bounds on finite labeled idempotent semirings and on those whose addition is maximum in a total order. -/
theorem main : ∀ n : ℕ,
    Nat.card {t : Tables n // IsDioid t} ≤
      (n ^ (n * n)) ^ 2 * n ∧
    Nat.card {t : Tables n // IsDioid t ∧ IsMaxAddition t} ≤
      n.factorial * (n ^ (n * n)) * n := by sorry

end OMA.S_mo_40022
