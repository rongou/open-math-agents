import OMAReductions.R_Gilbreath_gilbreath_conjecture_R1

-- Reduction Gilbreath.gilbreath_conjecture.R1.H2.R2 of step Gilbreath.gilbreath_conjecture.R1.H2
-- Credit: @Eloitor

namespace OMA.R_Gilbreath_gilbreath_conjecture_R1_H2_R2

/-
On scale m, take m² + 2 blocks of m differences each. Away from column
zero the entries are even. Their upper bound therefore drops by two per
block unless a whole interval takes just the values zero and the bound.
Compare the two-valued obstructions of Chase, Hunter and Tao (arXiv:2607.08712).
Here only one prescribed height at each sampled row needs to be excluded.
-/

/-- A uniform prime gap estimate on cubic ranges of indices. -/
def H1 : Prop :=
  ∀ m : ℕ, 0 < m → ∀ i : ℕ, 0 < i → i ≤ (m + 1) * ((m + 1)^2 + 2) →
    Nat.nth Nat.Prime (i + 1) ≤ Nat.nth Nat.Prime i + 2 * (m^2 + 3)

/-- On a sampled row, a block confined to zero and the scheduled height
must be constant. The gap row is excluded since its entries are positive. -/
def H2 : Prop :=
  ∀ m : ℕ, 0 < m → ∀ t : ℕ, 0 < t → t < m^2 + 2 → ∀ i : ℕ, 0 < i →
    i + m * (t + 1) ≤ (m + 1) * ((m + 1)^2 + 2) →
    (∀ j ≤ m, Gilbreath.d (1 + m * t) (i + j) = 0 ∨
      Gilbreath.d (1 + m * t) (i + j) = 2 * (m^2 + 3 - t)) →
    ∀ j ≤ m, Gilbreath.d (1 + m * t) (i + j) = Gilbreath.d (1 + m * t) i

open Gilbreath

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/reductions/Gilbreath.gilbreath_conjecture.R1.H2.R1.lean#L19-L47 (via LTS Wiki)
private theorem d_succ (r n : ℕ) :
    Gilbreath.d (r + 1) n =
      Int.natAbs ((Gilbreath.d r (n + 1) : ℤ) - Gilbreath.d r n) := rfl

private theorem odd_nth_prime {n : ℕ} (hn : 0 < n) :
    Odd (Nat.nth Nat.Prime n) := by
  have hp := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime n
  apply hp.odd_of_ne_two
  have hlt := Nat.nth_strictMono Nat.infinite_setOfPred_prime hn
  rw [Nat.nth_prime_zero_eq_two] at hlt
  omega

private theorem even_d_succ (r : ℕ) : ∀ n : ℕ, 0 < n → Even (Gilbreath.d (r + 1) n) := by
  induction r with
  | zero =>
    intro n hn
    rw [d_succ, Int.natAbs_even]
    change Even ((Nat.nth Nat.Prime (n + 1) : ℤ) - Nat.nth Nat.Prime n)
    obtain ⟨a, ha⟩ := odd_nth_prime (n := n + 1) (by omega)
    obtain ⟨b, hb⟩ := odd_nth_prime hn
    refine ⟨(a : ℤ) - b, ?_⟩
    omega
  | succ r ih =>
    intro n hn
    rw [d_succ, Int.natAbs_even]
    obtain ⟨a, ha⟩ := ih (n + 1) (by omega)
    obtain ⟨b, hb⟩ := ih n hn
    refine ⟨(a : ℤ) - b, ?_⟩
    omega

/-- Bounds pass up the whole triangle of a finite interval. -/
lemma cone_bound (r i L M : ℕ) (h : ∀ j ≤ L, d r (i+j) ≤ M) :
    d (r+L) i ≤ M := by
  induction L generalizing r with
  | zero => exact h 0 le_rfl
  | succ L ih =>
    rw [show r + (L + 1) = r + 1 + L by omega]
    apply ih
    intro j hj
    have h₀ := h j (by omega)
    have h₁ := h (j+1) (by omega)
    rw [← Nat.add_assoc] at h₁
    rw [d_succ]
    omega

/-- Attainment of a bound forces every entry of the base to be an endpoint.
A difference equal to M pins a pair of parents. Along the base, differences
zero or M propagate endpoint membership in both directions. -/
lemma extremal_block (r i L M : ℕ) (h : ∀ j ≤ L, d r (i+j) ≤ M)
    (he : d (r+L) i = M) :
    (∀ j ≤ L, d r (i+j) = 0 ∨ d r (i+j) = M) ∧ ∃ j ≤ L, d r (i+j) = M := by
  induction L generalizing r with
  | zero =>
    refine ⟨?_, 0, le_rfl, he⟩
    intro j hj
    obtain rfl : j = 0 := by omega
    exact Or.inr he
  | succ L ih =>
    rw [show r + (L + 1) = r + 1 + L by omega] at he
    have hb (j : ℕ) (hj : j ≤ L) : d (r+1) (i+j) ≤ M := by
      have ha := h j (by omega)
      have hc := h (j+1) (by omega)
      rw [← Nat.add_assoc] at hc
      rw [d_succ]
      omega
    obtain ⟨hd, k, hk, hmax⟩ := ih (r+1) hb he
    have chain (j : ℕ) (hj : j ≤ L+1) :
        (d r i = 0 ∨ d r i = M) ↔ (d r (i+j) = 0 ∨ d r (i+j) = M) := by
      induction j with
      | zero => exact Iff.rfl
      | succ j step =>
        refine (step (by omega)).trans ?_
        have ha := h j (by omega)
        have hc := h (j+1) hj
        have hx := hd j (by omega)
        rw [d_succ] at hx
        rw [← Nat.add_assoc] at hc ⊢
        omega
    have ha := h k (by omega)
    have hc := h (k+1) (by omega)
    rw [← Nat.add_assoc] at hc
    rw [d_succ] at hmax
    have hi := (chain k (by omega)).mpr (by omega)
    refine ⟨fun j hj => (chain j hj).mp hi, ?_⟩
    by_cases hkm : d r (i+k) = M
    · exact ⟨k, by omega, hkm⟩
    · refine ⟨k+1, by omega, ?_⟩
      rw [← Nat.add_assoc]
      omega

lemma gap_pos (i : ℕ) : 0 < d 1 i := by
  have hl : Nat.nth Nat.Prime i < Nat.nth Nat.Prime (i + 1) :=
    Nat.nth_strictMono Nat.infinite_setOfPred_prime (Nat.lt_succ_self i)
  change 0 < Int.natAbs ((Nat.nth Nat.Prime (i + 1) : ℤ) - Nat.nth Nat.Prime i)
  omega

lemma constant_block (r i m : ℕ) (hm : 0 < m)
    (hc : ∀ j ≤ m, d r (i+j) = d r i) : d (r+m) i = 0 := by
  have hz (j : ℕ) (hj : j ≤ m-1) : d (r+1) (i+j) ≤ 0 := by
    have he := hc (j+1) (by omega)
    rw [← Nat.add_assoc] at he
    rw [d_succ, he, hc j (by omega)]
    simp
  rw [show r + m = r + 1 + (m - 1) by omega]
  exact Nat.eq_zero_of_le_zero (cone_bound _ _ _ _ hz)

/-- After t blocks, the bound on the positive columns has dropped by 2t. -/
lemma scheduled_bound (hg : H1) (hb : H2) (m : ℕ) (hm : 0 < m)
    (t : ℕ) (ht : t ≤ m^2 + 2) (i : ℕ) (hi : 0 < i)
    (hs : i + m * t ≤ (m + 1) * ((m + 1)^2 + 2)) :
    d (1 + m * t) i ≤ 2 * (m^2 + 3 - t) := by
  induction t generalizing i with
  | zero =>
    simp only [Nat.mul_zero, Nat.add_zero, Nat.sub_zero] at hs ⊢
    have hu := hg m hm i hi hs
    have hl : Nat.nth Nat.Prime i < Nat.nth Nat.Prime (i + 1) :=
      Nat.nth_strictMono Nat.infinite_setOfPred_prime (Nat.lt_succ_self i)
    change Int.natAbs ((Nat.nth Nat.Prime (i + 1) : ℤ) - Nat.nth Nat.Prime i) ≤ _
    omega
  | succ t ih =>
    have base (j : ℕ) (hj : j ≤ m) :
        d (1 + m * t) (i+j) ≤ 2 * (m^2 + 3 - t) := by
      apply ih (by omega) (i+j) (by omega)
      rw [Nat.mul_succ] at hs
      omega
    have hu := cone_bound _ _ _ _ base
    have hne : d (1 + m * t + m) i ≠ 2 * (m^2 + 3 - t) := by
      intro he
      have hedge := (extremal_block _ _ _ _ base he).1
      have hc : ∀ j ≤ m, d (1 + m * t) (i+j) = d (1 + m * t) i := by
        rcases Nat.eq_zero_or_pos t with hzero | hpos
        · subst t
          simp only [Nat.mul_zero, Nat.add_zero] at hedge ⊢
          intro j hj
          exact ((hedge j hj).resolve_left (gap_pos (i+j)).ne').trans
            ((hedge 0 hm.le).resolve_left (gap_pos i).ne').symm
        · exact hb m hm t hpos (by omega) i hi hs hedge
      have hz := constant_block _ _ _ hm hc
      omega
    have hev : Even (d (1 + m * t + m) i) := by
      rw [show 1 + m * t + m = (m * t + m) + 1 by omega]
      exact even_d_succ _ _ hi
    obtain ⟨a, ha⟩ := hev
    rw [Nat.mul_succ, ← Nat.add_assoc]
    omega

/-- Consecutive scales cover all rows starting with row four. -/
lemma scale (r : ℕ) (hr : 4 ≤ r) :
    ∃ m : ℕ, 0 < m ∧ 1 + m * (m^2 + 2) ≤ r ∧ r ≤ (m+1) * ((m+1)^2 + 2) := by
  induction r, hr using Nat.le_induction with
  | base => exact ⟨1, by decide, by decide, by decide⟩
  | succ r _ ih =>
    obtain ⟨m, hm, hl, hu⟩ := ih
    by_cases h : r < (m+1) * ((m+1)^2 + 2)
    · exact ⟨m, hm, by omega, h⟩
    · refine ⟨m+1, by omega, by omega, ?_⟩
      have hmono : (m+1) * ((m+1)^2 + 2) < (m+1+1) * ((m+1+1)^2 + 2) := by
        gcongr <;> omega
      omega

/-- The gap and block hypotheses force the entire second column into {0,2}. -/
lemma second_bound (hg : H1) (hb : H2) (r : ℕ) (hr : 0 < r) : d r 1 ≤ 2 := by
  by_cases h : 4 ≤ r
  · obtain ⟨m, hm, hl, hu⟩ := scale r h
    let L := r - (1 + m * (m^2 + 2))
    have hend : 1 + m * (m^2 + 2) + L = r := Nat.add_sub_of_le hl
    have hbase (j : ℕ) (hj : j ≤ L) : d (1 + m * (m^2 + 2)) (1+j) ≤ 2 := by
      have hx := scheduled_bound hg hb m hm (m^2 + 2) le_rfl (1+j) (by omega) (by omega)
      omega
    exact hend ▸ cone_bound _ _ _ _ hbase
  · interval_cases r <;> norm_num [Gilbreath.d]

lemma first_column (hg : H1) (hb : H2) (r : ℕ) : d (r+1) 0 = 1 := by
  induction r with
  | zero => norm_num [Gilbreath.d]
  | succ r ih =>
    have hu := second_bound hg hb (r+1) (by omega)
    obtain ⟨a, ha⟩ := even_d_succ r 1 (by decide)
    rw [d_succ, ih]
    change Int.natAbs ((d (r+1) 1 : ℤ) - 1) = 1
    omega

theorem main : H1 → H2 → OMA.R_Gilbreath_gilbreath_conjecture_R1.H2 := by
  intro hg hb k hk
  rw [← Nat.sub_add_cancel (show 1 ≤ (k : ℕ) by omega)]
  exact first_column hg hb _

end OMA.R_Gilbreath_gilbreath_conjecture_R1_H2_R2
