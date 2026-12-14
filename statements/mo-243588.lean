import Mathlib

/-! # Is there a natural way to generalize the so-called Bhargava-Shankar height for counting binary forms?
https://mathoverflow.net/questions/243588

A general weighted invariant height is obtained from any nontrivial finite system of
homogeneous invariants.  The quartic system consisting of I and J/2 recovers the
Bhargava--Shankar height (with weights 2 and 3). -/
namespace OMA.S_mo_243588

abbrev Form (n : ℕ) := Fin (n+1) → ℝ

def value {n} (a : Form n) (x y : ℝ) := ∑ i : Fin (n+1), a i * x^i.val * y^(n-i.val)

def Related {n} (a b : Form n) := ∃ p q r s : ℝ, (p*s-q*r = 1 ∨ p*s-q*r = -1) ∧ ∀ x y, value b x y = value a (p*x+q*y) (r*x+s*y)

def system {n} {ι : Type} (f : ι → Form n → ℝ) (d : ι → ℕ) :=
  (∀ i a b, Related a b → f i b = f i a) ∧ (∀ i (t : ℝ) a, f i (fun j => t*a j) = t^(d i)*f i a)

noncomputable def height {n} {ι : Type} [Fintype ι] [Nonempty ι] (f : ι → Form n → ℝ) (e : ι → ℕ) (a : Form n) := Finset.univ.sup' Finset.univ_nonempty (fun i => |f i a|^(e i))

def I (a : Form 4) := 12*a 4*a 0 - 3*a 3*a 1 + a 2^2

def J (a : Form 4) := 72*a 4*a 2*a 0 + 9*a 3*a 2*a 1 - 27*a 4*a 1^2 - 27*a 0*a 3^2 - 2*a 2^3

noncomputable def quartic : Bool → Form 4 → ℝ | false => I | true => fun a => J a / 2

theorem main :
    (∀ {n : ℕ} {ι : Type} [Fintype ι] [Nonempty ι] (f : ι → Form n → ℝ) (d e : ι → ℕ) (D : ℕ),
      system f d → (∀ i, 0 < d i ∧ 0 < e i ∧ d i * e i = D) →
      (∃ i a, f i a ≠ 0) →
      (∀ a b, Related a b → height f e b = height f e a) ∧
      (∀ (t : ℝ) a, height f e (fun j => t*a j) = |t|^D * height f e a) ∧
      (∀ a (T : ℝ), 0 ≤ T → (height f e a ≤ T^D ↔ ∀ i, |f i a| ≤ T^(d i)))) ∧
    system quartic (fun i => if i then 3 else 2) ∧
    (∀ a, height quartic (fun i => if i then 2 else 3) a = max (|I a|^3) (J a^2/4)) := by sorry
end OMA.S_mo_243588
