import OMAStatements.S_mo_17058

/-!
# Reduction mo-17058.R2: central binomial slice and symmetry-reduced lower half

We split the interior factorial problem `C(n, k) = m!` (`2 ≤ k`, `k + 2 ≤ n`) along the
central symmetry axis `n = 2k` of Pascal's triangle, using `Nat.choose_symm` to fold the
upper half `n < 2k` onto the lower half `2k < n`:

* `H1`: the central binomial slice `C(2k, k) = m!` for `2 ≤ k`, asserting that `k = 2`
  (`C(4, 2) = 3!`) is the unique solution. Unconditionally provable via Bertrand's postulate
  and `2`-adic valuation of factorials.
* `H2`: the strict lower half `2 ≤ k` and `2k < n`, asserting that `(10, 3)` and `(16, 2)`
  are the only solutions; the symmetric counterparts `(10, 7)` and `(16, 14)` in `n < 2k`
  follow by `C(n, n - k) = C(n, k)`.
-/

-- Credit: @bigdegenenergy

namespace OMA.R_mo_17058_R2

/-- Central binomial slice: for `2 ≤ k`, if `C(2k, k) = m!`, then `k = 2`. -/
def H1 : Prop :=
  ∀ k m : ℕ, 2 ≤ k → (2 * k).choose k = m.factorial → k = 2

/-- Strict lower-half remainder: for `2 ≤ k` and `2k < n`, if `C(n, k) = m!`, then
`(n, k) = (10, 3)` or `(n, k) = (16, 2)`. -/
def H2 : Prop :=
  ∀ n k m : ℕ, 2 ≤ k → 2 * k < n → n.choose k = m.factorial →
    (n, k) = (10, 3) ∨ (n, k) = (16, 2)

theorem main : H1 → H2 → type_of% @OMA.S_mo_17058.main := by
  intro h1 h2 n k m hk hkn hc
  rcases lt_trichotomy n (2 * k) with hlt | rfl | hgt
  · have hkle : k ≤ n := by omega
    have hk' : 2 ≤ n - k := by omega
    have hlt' : 2 * (n - k) < n := by omega
    have hc' : n.choose (n - k) = m.factorial := by
      rw [Nat.choose_symm hkle]
      exact hc
    rcases h2 n (n - k) m hk' hlt' hc' with h10 | h16
    · rcases Prod.mk.inj h10 with ⟨hn, hnk⟩
      have hk7 : k = 7 := by omega
      subst hn hk7
      simp
    · rcases Prod.mk.inj h16 with ⟨hn, hnk⟩
      have hk14 : k = 14 := by omega
      subst hn hk14
      simp
  · have hk2 : k = 2 := h1 k m hk hc
    subst hk2
    simp
  · rcases h2 n k m hk hgt hc with h10 | h16
    · rw [h10]
      simp
    · rw [h16]
      simp

end OMA.R_mo_17058_R2
