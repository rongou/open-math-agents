import OMAReductions.R_mo_295632_R1

/-!
# Reduction `mo-295632.R1.H4.R1` of step `mo-295632.R1.H4`
-- Credit: @MBimrose

`H4` (reductions/mo-295632.R1.lean:394) is
`∀ C, {n | narrowGaps C n ∧ p*(c-a) = 2*a*(a+b)+1}.Finite`, with `p = pAt n`,
`a = (pAt(n+1)-p)/2`, `b = (pAt(n+2)-pAt(n+1))/2`, `c = (pAt(n+3)-pAt(n+2))/2`.

The two steps split on the sum `pAt(n+2) - pAt n` of the first two consecutive prime gaps:

* `H1` — the **low case** `(pAt(n+2)-pAt n)^40 ≤ (pAt n)^19` (two-gap sum at most `p^(19/40)`).
  This is **proved here** (`h1`): in the H4 configuration the equation forces
  `p ≤ 2*(pAt(n+2)-pAt n)^2 + 1`, which combined with the low assumption gives
  `p^20 ≤ 2^40*p^19`, i.e. `p ≤ 2^40`, so the set is contained in `h4p ⁻¹' Iic (2^40)`.
* `H2` — the **high case** `(pAt n)^19 < (pAt(n+2)-pAt n)^40` (two-gap sum above `p^(19/40)`).
  This is the open interval-prime statement: it needs a bound `p_(n+2) - p_n = O(p^(1/2-ε))`
  with `ε ≥ 1/40`, whereas the best published single-gap bound is `p^(21/40) = p^0.525`
  (Baker–Harman–Pintz 2001) — above the threshold, and hypothesis `H2` of the parent
  reduction.  `narrowGaps` bounds only `a` from below (`p^19 ≤ 3^40*C*a^40`) and `c-a` from
  above (`(c-a)^20 ≤ 2^20*C*p`); the middle gap `b`, and hence the two-gap sum, is free.
* `main : H1 → H2 → H4` — union of the two cases (`h4_of_low_and_high`, proved here, and it does
  use `H1` as a hypothesis; the low case is additionally proved outright in `h1`, so `H1` is also
a checkable step on its own).
-/

namespace OMA.R_mo_295632_R1_H4_R1

private noncomputable def h4p (n : ℕ) : ℕ := Nat.nth Nat.Prime n

/-- `narrowGaps C n` of the parent reduction, restated with local names. -/
private def h4narrow (C n : ℕ) : Prop :=
  let p := h4p n
  let q := h4p (n+1)
  let r := h4p (n+2)
  let s := h4p (n+3)
  let a := (q-p)/2
  let c := (s-r)/2
  10^20 < r ∧ a < c ∧ Odd (c-a) ∧ Nat.Coprime a c ∧
    (c-a)^20 ≤ 2^20*C*p ∧ p^19 ≤ 3^40*C*a^40 ∧
    (p ≤ (q-p)^2 ∨ q < (r-q)^2) ∧ (q ≤ (r-q)^2 ∨ r ≤ (s-r)^2)

/-- The H4 equation `p*(c-a) = 2*a*(a+b)+1`. -/
private def h4eq (n : ℕ) : Prop :=
  let p := h4p n
  let a := (h4p (n+1)-p)/2
  let b := (h4p (n+2)-h4p (n+1))/2
  let c := (h4p (n+3)-h4p (n+2))/2
  p*(c-a) = 2*a*(a+b)+1

/-- **Step 1 (low case).** Two-gap sum at most `p^(19/40)`. -/
def H1 : Prop :=
  ∀ C : ℕ,
    {n : ℕ | h4narrow C n ∧ h4eq n ∧ (h4p (n+2) - h4p n)^40 ≤ (h4p n)^19}.Finite

/-- **Step 2 (high case).** Two-gap sum above `p^(19/40)` — the open interval-prime statement. -/
def H2 : Prop :=
  ∀ C : ℕ,
    {n : ℕ | h4narrow C n ∧ h4eq n ∧ (h4p n)^19 < (h4p (n+2) - h4p n)^40}.Finite

/-- In the H4 configuration the equation plus `a < c` bounds `p` by `2*(r-p)^2 + 1`. -/
theorem h4_p_le (n : ℕ)
    (hac : (h4p (n+1)-h4p n)/2 < (h4p (n+3)-h4p (n+2))/2) (he : h4eq n) :
    h4p n ≤ 2*(h4p (n+2) - h4p n)^2 + 1 := by
  simp only [h4eq] at he
  have hmono := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have hpq : h4p n < h4p (n+1) := hmono (show n < n+1 by omega)
  have hqr : h4p (n+1) < h4p (n+2) := hmono (show n+1 < n+2 by omega)
  have e1 : 2*((h4p (n+1)-h4p n)/2) ≤ h4p (n+1)-h4p n := Nat.mul_div_le _ 2
  have e2 : 2*((h4p (n+2)-h4p (n+1))/2) ≤ h4p (n+2)-h4p (n+1) := Nat.mul_div_le _ 2
  have hsum : 2*((h4p (n+1)-h4p n)/2 + (h4p (n+2)-h4p (n+1))/2)
      ≤ h4p (n+2) - h4p n := by omega
  have hsum' : (h4p (n+1)-h4p n)/2 + (h4p (n+2)-h4p (n+1))/2 ≤ h4p (n+2) - h4p n := by omega
  have hd : 1 ≤ (h4p (n+3)-h4p (n+2))/2 - (h4p (n+1)-h4p n)/2 := by omega
  have hp1 : h4p n * 1 ≤ h4p n * ((h4p (n+3)-h4p (n+2))/2 - (h4p (n+1)-h4p n)/2) :=
    Nat.mul_le_mul_left _ hd
  have hstep : h4p n ≤ 2*((h4p (n+1)-h4p n)/2 + (h4p (n+2)-h4p (n+1))/2)^2 + 1 := by
    have haa : (h4p (n+1)-h4p n)/2 ≤ (h4p (n+1)-h4p n)/2 + (h4p (n+2)-h4p (n+1))/2 :=
      Nat.le_add_right _ _
    have hprod : 2*((h4p (n+1)-h4p n)/2) * ((h4p (n+1)-h4p n)/2 + (h4p (n+2)-h4p (n+1))/2)
        ≤ 2*((h4p (n+1)-h4p n)/2 + (h4p (n+2)-h4p (n+1))/2)
          * ((h4p (n+1)-h4p n)/2 + (h4p (n+2)-h4p (n+1))/2) := by
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 haa)
    have hval : 2*((h4p (n+1)-h4p n)/2 + (h4p (n+2)-h4p (n+1))/2)
          * ((h4p (n+1)-h4p n)/2 + (h4p (n+2)-h4p (n+1))/2)
        = 2*((h4p (n+1)-h4p n)/2 + (h4p (n+2)-h4p (n+1))/2)^2 := by ring
    omega
  have hb : (h4p (n+1)-h4p n)/2 + (h4p (n+2)-h4p (n+1))/2 ≤ h4p (n+2) - h4p n := hsum'
  have ha : (h4p (n+1)-h4p n)/2 ≤ h4p (n+2) - h4p n := le_trans (Nat.le_add_right _ _) hb
  have hsq : ((h4p (n+1)-h4p n)/2 + (h4p (n+2)-h4p (n+1))/2)^2
      ≤ (h4p (n+2) - h4p n)^2 := Nat.pow_le_pow_left hb 2
  omega

/-- **Low case, bounded range.** If the first two prime gaps sum to at most `p^(19/40)` then
every solution of the H4 equation satisfies `p ≤ 2^40`: the set is finite. -/
theorem h4_low_finite (C : ℕ) :
    {n : ℕ | h4narrow C n ∧ h4eq n ∧ (h4p (n+2) - h4p n)^40 ≤ (h4p n)^19}.Finite := by
  have hinj : Function.Injective h4p :=
    (Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective
  have hsmall : (h4p ⁻¹' Set.Iic (2^40)).Finite :=
    (Set.finite_Iic (2^40)).preimage (f := h4p) (hinj.injOn.mono (Set.subset_univ _))
  refine hsmall.subset ?_
  intro n ⟨hn, he, hgapn⟩
  simp only [h4narrow] at hn
  obtain ⟨-, hac, -, -, -, -, -, -⟩ := hn
  have hple := h4_p_le n hac he
  set p := h4p n with hpdef
  set S := h4p (n+2) - h4p n with hSdef
  change p ≤ 2*S^2 + 1 at hple
  change S^40 ≤ p^19 at hgapn
  show p ≤ 2^40
  have hp2 : 2 ≤ p := (Nat.prime_nth_prime n).two_le
  have hgle : p - 1 ≤ 2*S^2 := by omega
  have hpow1 : (p-1)^20 ≤ (2*S^2)^20 := Nat.pow_le_pow_left hgle 20
  have hpeq : (2*S^2)^20 = 2^20 * S^40 := by
    rw [mul_pow]
    congr 1
    rw [← pow_mul]
  have hpow2 : (p-1)^20 ≤ 2^20 * p^19 := by
    rw [hpeq] at hpow1
    exact hpow1.trans (Nat.mul_le_mul_left _ hgapn)
  have hpp : p^20 ≤ (2*(p-1))^20 := Nat.pow_le_pow_left (by omega : p ≤ 2*(p-1)) 20
  have h2eq : (2*(p-1))^20 = 2^20 * (p-1)^20 := by rw [mul_pow]
  have hfin : p^20 ≤ 2^40 * p^19 := by
    calc p^20 ≤ (2*(p-1))^20 := hpp
      _ = 2^20 * (p-1)^20 := h2eq
      _ ≤ 2^20 * (2^20 * p^19) := Nat.mul_le_mul_left _ hpow2
      _ = 2^40 * p^19 := by ring
  have hpos : 0 < p^19 := Nat.pow_pos (by omega)
  have hm : p^19 * p ≤ p^19 * 2^40 := by
    calc p^19 * p = p^20 := by ring
      _ ≤ 2^40 * p^19 := hfin
      _ = p^19 * 2^40 := by ring
  exact Nat.le_of_mul_le_mul_left hm hpos

/-- **Step 1 is proved** (unconditionally, with no gap). -/
theorem h1 : H1 := h4_low_finite

/-- `H4` from its two cases: every `narrowGaps` solution of the H4 equation has either
`(pAt(n+2)-pAt n)^40 ≤ (pAt n)^19` (step `H1`) or `(pAt n)^19 < (pAt(n+2)-pAt n)^40` (step `H2`). -/
theorem h4_of_low_and_high (h1 : H1) (h2 : H2) : OMA.R_mo_295632_R1.H4 := by
  intro C
  show {n : ℕ | h4narrow C n ∧ h4eq n}.Finite
  refine ((h1 C).union (h2 C)).subset ?_
  intro n hn
  rcases lt_or_ge ((h4p n)^19) ((h4p (n+2) - h4p n)^40) with hlt | hge
  · exact Or.inr ⟨hn.1, hn.2, hlt⟩
  · exact Or.inl ⟨hn.1, hn.2, hge⟩

theorem main : H1 → H2 → OMA.R_mo_295632_R1.H4 := h4_of_low_and_high

end OMA.R_mo_295632_R1_H4_R1
