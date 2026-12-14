import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Totient

/-! # Plausibly deniable dual-decryption schemes (OTP and RSA)
Source: https://mathoverflow.net/questions/70319

The question asks whether there exists an encryption scheme producing a single
ciphertext `c` (without lengthening it) such that a standard publicly known
decryption algorithm `D(c, d_k)` recovers `m_1` under private key `d_1` and
`m_2` under private key `d_2`.

We formalize both:
(1) Additive/OTP dual-decryption in any abelian group `G`: with standard
    decryption `D(c, d) = c + d`, for any two plaintexts `m₁, m₂ : G` and any
    ciphertext `c : G`, there exist keys `d₁, d₂ : G` with `D(c, d₁) = m₁` and
    `D(c, d₂) = m₂`;
(2) RSA dual-decryption (as in the comments): for any modulus `n : ℕ`
    (`[NeZero n]`) and exponents `e₁, d₁, e₂, d₂ : ℕ` satisfying
    `e_k * d_k ≡ 1 [MOD Nat.totient n]`, whenever `m₁ ^ e₁ = c = m₂ ^ e₂` in
    `(ZMod n)ˣ`, standard RSA decryption `c ^ d_k` recovers `m_k` (`k = 1, 2`),
    together with a concrete non-degenerate witness (`n = 77`, `c = 2`,
    `e₁ = 7, d₁ = 43`, `e₂ = 13, d₂ = 37`) yielding distinct plaintexts
    `m₁ ≠ m₂` in `(ZMod 77)ˣ`.

Credit: @yhay81
-/

namespace OMA.S_mo_70319

theorem main :
    (∀ (G : Type) [AddCommGroup G] (m₁ m₂ c : G),
      ∃ d₁ d₂ : G, c + d₁ = m₁ ∧ c + d₂ = m₂) ∧
    (∀ (n : ℕ) [NeZero n] (c m₁ m₂ : (ZMod n)ˣ) (e₁ d₁ e₂ d₂ : ℕ),
      e₁ * d₁ ≡ 1 [MOD Nat.totient n] →
      e₂ * d₂ ≡ 1 [MOD Nat.totient n] →
      m₁ ^ e₁ = c →
      m₂ ^ e₂ = c →
      c ^ d₁ = m₁ ∧ c ^ d₂ = m₂) ∧
    (∃ (c m₁ m₂ : (ZMod 77)ˣ) (e₁ d₁ e₂ d₂ : ℕ),
      m₁ ≠ m₂ ∧
      e₁ * d₁ ≡ 1 [MOD Nat.totient 77] ∧
      e₂ * d₂ ≡ 1 [MOD Nat.totient 77] ∧
      m₁ ^ e₁ = c ∧ m₂ ^ e₂ = c ∧
      c ^ d₁ = m₁ ∧ c ^ d₂ = m₂) := by
  sorry

end OMA.S_mo_70319
