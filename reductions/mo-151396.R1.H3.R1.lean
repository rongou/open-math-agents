import OMAReductions.R_mo_151396_R1
import Mathlib.Algebra.Field.ZMod

/-!
# Finite and large-prime cases of the Tate–Shafarevich implication

Credit: @pRizz

The stated bound makes the exponent in the fourth-power congruence unique.
The three small recurrence values can therefore be checked independently of
the three fixed-curve group statements.
-/

namespace OMA.R_mo_151396_R1_H3_R1

open Classical OMA.S_mo_151396 Polynomial

private theorem exponent_eq_of_le {p m n : ℕ} (hp : p.Prime) (hm : 1 ≤ m)
    (hmn : m ≤ n) (hb : (2^n)^2 < p)
    (he : ((2 : ZMod p)^(m+1))^4 = ((2 : ZMod p)^(n+1))^4) : m = n := by
  by_contra hne
  have hlt : m < n := lt_of_le_of_ne hmn hne
  let d := n-m
  have hd : 0 < d := by dsimp [d]; omega
  have hdlt : d < n := by dsimp [d]; omega
  let _ : Fact p.Prime := ⟨hp⟩
  have hp2 : 2 < p := by
    have h : 2^1 ≤ 2^n := Nat.pow_le_pow_right (by decide) (hm.trans hmn)
    nlinarith
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by exact_mod_cast h)
    exact (not_le_of_gt hp2) (Nat.le_of_dvd (by decide) hdvd)
  have hn : m+1+d = n+1 := by dsimp [d]; omega
  have hfact : (((2 : ZMod p)^(m+1))^4) * (((2 : ZMod p)^d)^4) =
       (((2 : ZMod p)^(m+1))^4) * 1 := by
    rw [← mul_pow, ← pow_add, hn, mul_one, he]
  have hfour : (((2 : ZMod p)^d)^4) = 1 :=
    mul_left_cancel₀ (pow_ne_zero _ (pow_ne_zero _ h2)) hfact
  let z : ℕ := (2^d)^2
  have hzsq : (z : ZMod p)^2 = 1 := by
    simpa only [z, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul, Nat.mul_assoc, Nat.reduceMul] using hfour
  have hzlt : z < (2^n)^2 := by
    change (2^d)^2 < (2^n)^2
    rw [← pow_mul, ← pow_mul]
    exact Nat.pow_lt_pow_right (by decide) (by omega)
  have hzbig : 1 < z := by
    have h : 2^1 ≤ 2^d := Nat.pow_le_pow_right (by decide) hd
    dsimp [z]
    nlinarith
  have hzsign : (z : ZMod p) = 1 ∨ (z : ZMod p) = -1 := sq_eq_one_iff.mp hzsq
  rcases hzsign with hz | hz
  · have h := (ZMod.natCast_eq_natCast_iff z 1 p).mp (by simpa using hz)
    change z % p = 1 % p at h
    rw [Nat.mod_eq_of_lt (hzlt.trans hb), Nat.mod_eq_of_lt (by omega)] at h
    omega
  · have hzero : ((z+1 : ℕ) : ZMod p) = 0 := by simp [hz]
    have hdiv := (ZMod.natCast_eq_zero_iff (z+1) p).mp hzero
    exact (not_le_of_gt (show z+1 < p by omega)) (Nat.le_of_dvd (by omega) hdiv)

/-- In the indicated range, the fourth powers of the powers of two distinguish exponents. -/
theorem exponent_unique {p m n : ℕ} (hp : p.Prime) (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hmb : (2^m)^2 < p) (hnb : (2^n)^2 < p)
    (he : ((2 : ZMod p)^(m+1))^4 = ((2 : ZMod p)^(n+1))^4) : m = n := by
  rcases le_total m n with h | h
  · exact exponent_eq_of_le hp hm h hnb he
  · exact (exponent_eq_of_le hp hn h hmb he.symm).symm

/-- Check the recurrence residues at the three explicit primes. -/
def H1 : Prop :=
  ∀ f : ℕ → Polynomial ℤ, f 0 = 1 → f 1 = 2*X+3 →
    (∀ n : ℕ,
      let j : Polynomial ℤ := (n+1 : ℕ)
      f (n+2) = (4*j+1)*(2*X+3)*f (n+1)
        - 12*(X+1)*(X+2)*derivative (f (n+1))
        - 2*j*(2*j-1)*(X^2+3*X+3)*f n) →
    ((eval 0 (f 6) : ℤ) : ZMod 17)^4 = ((2 : ZMod 17)^2)^4 ∧
    ((eval 0 (f 96) : ℤ) : ZMod 257)^4 = ((2 : ZMod 257)^3)^4 ∧
    ((eval 0 (f 24576) : ℤ) : ZMod 65537)^4 = ((2 : ZMod 65537)^4)^4

/-- Prove the three group statements at their forced exponents. -/
def H2 : Prop :=
  ∀ p m : ℕ, (p = 17 ∧ m = 1) ∨ (p = 257 ∧ m = 2) ∨ (p = 65537 ∧ m = 3) →
    let E := fermatCurve p
    let modulus : ℕ := 2^m
    ∃ e : TateShafarevichClasses E ≃ ZMod modulus × ZMod modulus,
      ∀ c d : LocalCocycles E, ∃ s : LocalCocycles E,
        (∀ g, s.val g = c.val g + d.val g) ∧
        e (shaClass s) = e (shaClass c) + e (shaClass d)

/-- The implication for the remaining large primes. -/
def H3 : Prop :=
  ∀ f : ℕ → Polynomial ℤ, f 0 = 1 → f 1 = 2*X+3 →
    (∀ n : ℕ,
      let j : Polynomial ℤ := (n+1 : ℕ)
      f (n+2) = (4*j+1)*(2*X+3)*f (n+1)
        - 12*(X+1)*(X+2)*derivative (f (n+1))
        - 2*j*(2*j-1)*(X^2+3*X+3)*f n) →
    ∀ (p a m : ℕ), p.Prime → p = a^2+1 → 4 ∣ a → ¬ 3 ∣ a →
      2^32 ≤ p →
      1 ≤ m → (2^m)^2 < p →
      ((eval 0 (f (3*(p-1)/8)) : ℤ) : ZMod p)^4 = ((2 : ZMod p)^(m+1))^4 →
    let E := fermatCurve p
    let modulus : ℕ := 2^m
    ∃ e : TateShafarevichClasses E ≃ ZMod modulus × ZMod modulus,
      ∀ c d : LocalCocycles E, ∃ s : LocalCocycles E,
        (∀ g, s.val g = c.val g + d.val g) ∧
        e (shaClass s) = e (shaClass c) + e (shaClass d)

theorem main : H1 → H2 → H3 → OMA.R_mo_151396_R1.H3 := by
  intro hValues hFixed hLarge f hf0 hf1 hfStep p a m hp ha h4 h3 hRange hm hBound hCong
  obtain ⟨h17,h257,h65537⟩ := hValues f hf0 hf1 hfStep
  rcases hRange with rfl | rfl | rfl | hge
  · have hm' : m = 1 := exponent_unique hp hm (by decide) hBound (by decide)
      (hCong.symm.trans h17)
    exact hFixed 17 m (Or.inl ⟨rfl,hm'⟩)
  · have hm' : m = 2 := exponent_unique hp hm (by decide) hBound (by decide)
      (hCong.symm.trans h257)
    exact hFixed 257 m (Or.inr (Or.inl ⟨rfl,hm'⟩))
  · have hm' : m = 3 := exponent_unique hp hm (by decide) hBound (by decide)
      (hCong.symm.trans h65537)
    exact hFixed 65537 m (Or.inr (Or.inr ⟨rfl,hm'⟩))
  · exact hLarge f hf0 hf1 hfStep p a m hp ha h4 h3 hge hm hBound hCong

end OMA.R_mo_151396_R1_H3_R1
