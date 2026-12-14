import OMAReductions.R_mo_262802_R2
import Mathlib

/-!
# Common factors enlarge the gap between powers

For a nonprimitive solution write d = gcd(b,c), q = c/d and A = p^v
for the exact power of a shared prime in x. The valuation identity in
R2 (by @UlteriorAI, adapting @masmt555's R1) gives A^(c-b) ≥ 2^b.
Both d-th roots of z^c and x^(b+c) are multiples of A^q. Their gap
therefore forces (x+z)^b ≥ A^q z^(c-q). If q ≤ c-b this is at least
(2z)^b, impossible. In particular c ≥ 2b forces coprime exponents.

H1 is this uniform restriction. H2 retains the unresolved cases.
Source: https://mathoverflow.net/questions/262802
-/

namespace OMA.R_mo_262802_R2_H3_R1

/-- A necessary exponent bound for every nonprimitive solution. -/
def H1 : Prop := ∀ x z b c : ℕ, 0 < x → x < z → 0 < b → b < c → ¬x.Coprime z →
    x^(b+c)+(x+z)^b=z^c → c-b < c / Nat.gcd b c

/-- The nonprimitive branch subject to the gap bound. -/
def H2 : Prop := ∀ x z b c : ℕ, 0<x → x<z → 0<b → b<c → ¬x.Coprime z →
    c-b < c / Nat.gcd b c →
    ¬3∣Nat.gcd b c → ¬4∣Nat.gcd b c → (b=1 → ¬x∣z) → (b=2 → Odd c) →
    (∀ p : ℕ, p.Prime → p∣x → p∣z →
      padicValNat p x=padicValNat p z ∧ b*padicValNat p (x+z)=c*padicValNat p x) →
    x^(b+c)+(x+z)^b≠z^c

theorem main : H1 → H2 → OMA.R_mo_262802_R2.H3 := by
  intro gap rest x z b c hx xz hb bc nc h3 h4 h1 h2 vals eq
  exact rest x z b c hx xz hb bc nc (gap x z b c hx xz hb bc nc eq) h3 h4 h1 h2 vals eq

end OMA.R_mo_262802_R2_H3_R1
