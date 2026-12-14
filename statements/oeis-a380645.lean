import Mathlib

/-!
# Hankel determinants of a self-referential Stieltjes fraction

Source: https://oeis.org/A380645

The initial coefficient 1 is followed by repeated prefixes of the
positive-index moments of lengths 1, 2, 4, and so on, matching the
source's explicit continued-fraction weights. Downward steps in
the weighted Dyck paths use these coefficients. The two Hankel
determinants are the usual products of consecutive Stieltjes weights.
-/

namespace OMA.S_oeis_a380645

def weight (a : ℕ → ℕ) (h : ℕ) : ℕ :=
  if h = 0 then 1 else a (1 + (h - 2 ^ h.log2))

abbrev Heights (n : ℕ) := Fin (2 * n + 1) → Fin (n + 1)

def IsDyck {n : ℕ} (p : Heights n) : Prop :=
  p 0 = 0 ∧ p (Fin.last (2 * n)) = 0 ∧
  ∀ i : Fin (2 * n),
    (p i.succ).val = (p i.castSucc).val + 1 ∨
    (p i.castSucc).val = (p i.succ).val + 1

noncomputable def moment (a : ℕ → ℕ) (n : ℕ) : ℕ := by
  classical
  exact ∑ p : Heights n, (if IsDyck p then
    ∏ i : Fin (2 * n), (if (p i.succ).val < (p i.castSucc).val
      then weight a (p i.succ).val else 1)
    else 0)

def hankel (a : ℕ → ℕ) (offset n : ℕ) : ℤ :=
  Matrix.det (fun i j : Fin n => (a (offset + i.val + j.val) : ℤ))

theorem main :
    ∃ a : ℕ → ℕ, (∀ n, a n = moment a n) ∧
      a 0 = 1 ∧ a 1 = 1 ∧ a 2 = 2 ∧ a 3 = 5 ∧ a 4 = 15 ∧ a 5 = 52 ∧
      ∀ n : ℕ,
        hankel a 0 n = ∏ i ∈ Finset.range (n - 1),
          (((weight a (2 * i) * weight a (2 * i + 1) : ℕ) : ℤ) ^ (n - 1 - i)) ∧
        hankel a 1 n = (weight a 0 : ℤ) ^ n * (∏ i ∈ Finset.range (n - 1),
          (((weight a (2 * i + 1) * weight a (2 * i + 2) : ℕ) : ℤ) ^ (n - 1 - i))) ∧
        0 < hankel a 0 n ∧ 0 < hankel a 1 n := by
  sorry

end OMA.S_oeis_a380645
