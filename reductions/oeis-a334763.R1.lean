import OMAStatements.S_oeis_a334763
import Mathlib

-- Reduction oeis-a334763.R1 of A334763: Ceiling of circumradius of triangle whose sides are consecutive Ulam numbers (A002858).
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Acute triangles from consecutive Ulam numbers: a finite range plus a growth bound

The conjecture says `u(n+2)^2 < u(n)^2 + u(n+1)^2` for every `n >= 1` except `n = 1, 2, 3, 4, 5, 9`.

`main` proves that a ratio bound between consecutive Ulam numbers is enough beyond a finite range.
If `4 y <= 5 x`, `4 z <= 5 y` and `x > 0`, then `3 y < 4 x`, so
`16 z^2 <= 25 y^2 = 16 y^2 + 9 y^2 < 16 y^2 + 16 x^2` (`acute_of_ratio`; any ratio `r` with
`r^4 - r^2 < 1` would do, and `5/4` is the round value used). Positivity `n <= u n` comes from the
definition (`ulam_ge`, through `u (k+3) = next (terms k)` and `h < next (h :: s :: r) <= h + s`).

* `H1`: the acuteness pattern for `1 <= n <= 20`, a finite computation (the Ulam numbers up to
  `u 22 = 77`).
* `H2`: `4 u(n+1) <= 5 u(n)` for every `n > 20`. Numerically this ratio bound fails only for
  `n = 1, 2, 3, 4, 5, 6, 10, 12` among all Ulam numbers below `10^5` (7585 terms), and the non-acute
  `n` there are exactly `1, 2, 3, 4, 5, 9`. No growth bound of this strength is known: the definition
  only gives `u(n+1) <= u(n) + u(n-1)`, and even positive density of the Ulam numbers is open.
-/

namespace OMA.R_oeis_a334763_R1
open OMA.S_oeis_a334763

/-- The acuteness pattern on a checked range (exceptions at `n = 1, 2, 3, 4, 5, 9`). -/
def H1 : Prop := ∀ n : ℕ, 1 ≤ n → n ≤ 20 →
    ((ulam (n + 2)) ^ 2 < (ulam n) ^ 2 + (ulam (n + 1)) ^ 2 ↔
      n ∉ ({1, 2, 3, 4, 5, 9} : Finset ℕ))

/-- Consecutive Ulam numbers beyond the checked range have ratio at most `5/4`. -/
def H2 : Prop := ∀ n : ℕ, 20 < n → 4 * ulam (n + 1) ≤ 5 * ulam n

/-- The candidate `h + s` lies in the defining set of `next (h :: s :: r)`. -/
theorem cand_mem (h s : ℕ) (r : List ℕ) (hl : (h :: s :: r).Pairwise (· > ·)) (hs : 0 < s) :
    (h + s) ∈ {m | (h :: s :: r).getD 0 0 < m ∧
      (((h :: s :: r).toFinset ×ˢ (h :: s :: r).toFinset).filter
        fun p => p.1 < p.2 ∧ p.1 + p.2 = m).card = 1} := by
  have hhs : s < h := List.rel_of_pairwise_cons hl (List.mem_cons_self)
  have key : ∀ z ∈ h :: s :: r, z = h ∨ z ≤ s := by
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact Or.inl rfl
    · right
      rcases List.mem_cons.mp hz with rfl | hz
      · exact le_rfl
      · exact le_of_lt (List.rel_of_pairwise_cons (List.pairwise_cons.mp hl).2 hz)
  refine ⟨by simp; omega, ?_⟩
  rw [Finset.card_eq_one]
  refine ⟨(s, h), ?_⟩
  ext ⟨x, y⟩
  simp only [Finset.mem_filter, Finset.mem_product, List.mem_toFinset, Finset.mem_singleton,
    Prod.mk.injEq]
  constructor
  · rintro ⟨⟨hx, hy⟩, hxy, hsum⟩
    rcases key y hy with rfl | hy'
    · exact ⟨by omega, rfl⟩
    · rcases key x hx with rfl | hx'
      · omega
      · omega
  · rintro ⟨rfl, rfl⟩
    exact ⟨⟨by simp, by simp⟩, hhs, by omega⟩

theorem next_spec (h s : ℕ) (r : List ℕ) (hl : (h :: s :: r).Pairwise (· > ·)) (hs : 0 < s) :
    h < next (h :: s :: r) ∧ next (h :: s :: r) ≤ h + s := by
  have hm := cand_mem h s r hl hs
  constructor
  · have := Nat.sInf_mem ⟨_, hm⟩
    exact this.1
  · exact Nat.sInf_le hm

theorem terms_shape : ∀ k, ∃ h s r, terms k = h :: s :: r ∧ (h :: s :: r).Pairwise (· > ·) ∧
    0 < s ∧ r.length = k := by
  intro k
  induction k with
  | zero => exact ⟨2, 1, [], rfl, by decide, by decide, rfl⟩
  | succ k ih =>
    obtain ⟨h, s, r, hk, hp, hs, hr⟩ := ih
    have hn := next_spec h s r hp hs
    have hsh : s < h := List.rel_of_pairwise_cons hp List.mem_cons_self
    refine ⟨next (h :: s :: r), h, s :: r, ?_, ?_, by omega, by simp [hr]⟩
    · simp [terms, hk]
    · refine List.Pairwise.cons ?_ hp
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact hn.1
      · have : h > z := List.rel_of_pairwise_cons hp hz
        exact lt_trans this hn.1

theorem terms_length (k : ℕ) : (terms k).length = k + 2 := by
  obtain ⟨h, s, r, hk, -, -, hr⟩ := terms_shape k
  simp [hk, hr]

theorem rev_stable (k j i : ℕ) (hi : i < k + 2) :
    (terms (k + j)).reverse.getD i 0 = (terms k).reverse.getD i 0 := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have hlen : i < ((terms (k + j)).reverse).length := by
      simp [terms_length]; omega
    rw [show k + (j + 1) = (k + j) + 1 by omega]
    simp only [terms, List.reverse_cons]
    rw [List.getD_append _ _ _ _ hlen, ih]

theorem ulam_head (k : ℕ) (h s : ℕ) (r : List ℕ) (hk : terms k = h :: s :: r) (hr : r.length = k) :
    ulam (k + 2) = h ∧ ulam (k + 1) = s := by
  constructor
  · have := rev_stable k 2 (k + 1) (by omega)
    simp only [ulam, show k + 2 - 1 = k + 1 by omega] at this ⊢
    rw [this, hk]
    simp [List.getD_eq_getElem?_getD, hr]
  · have := rev_stable k 1 k (by omega)
    simp only [ulam, show k + 1 - 1 = k by omega] at this ⊢
    rw [this, hk]
    simp [List.getD_eq_getElem?_getD, hr]

/-- `ulam (k+3) = next (terms k)`, the head of `terms (k+1)`. -/
theorem ulam_succ_succ_succ (k : ℕ) : ulam (k + 3) = next (terms k) := by
  obtain ⟨h, s, r, hk, -, -, hr⟩ := terms_shape k
  have := (ulam_head (k + 1) (next (terms k)) h (s :: r) (by simp [terms, hk]) (by simp [hr])).1
  simpa using this

/-- Each Ulam number exceeds the previous one, and is at most the sum of the two previous ones. -/
theorem ulam_step (k : ℕ) : ulam (k + 2) < ulam (k + 3) ∧ ulam (k + 3) ≤ ulam (k + 2) + ulam (k + 1) := by
  obtain ⟨h, s, r, hk, hp, hs, hr⟩ := terms_shape k
  obtain ⟨h1, h2⟩ := ulam_head k h s r hk hr
  rw [ulam_succ_succ_succ, h1, h2, hk]
  exact next_spec h s r hp hs

theorem ulam_one : ulam 1 = 1 := by
  have := (ulam_head 0 2 1 [] rfl rfl).2
  simpa using this

theorem ulam_two : ulam 2 = 2 := (ulam_head 0 2 1 [] rfl rfl).1

theorem ulam_strict (n : ℕ) (hn : 1 ≤ n) : ulam n < ulam (n + 1) := by
  rcases Nat.lt_or_ge n 2 with h | h
  · have : n = 1 := by omega
    subst this; rw [ulam_one, ulam_two]; omega
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
    exact (ulam_step k).1

theorem ulam_ge (n : ℕ) (hn : 1 ≤ n) : n ≤ ulam n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; rw [ulam_one]
    · have := ulam_strict n h; have := ih h; omega

theorem ulam_mono {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) : ulam a ≤ ulam b := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ b hb ih => exact le_trans ih (le_of_lt (ulam_strict b (by omega)))


/-- Ratios at most `5/4` force an acute triangle: `16 z^2 <= 25 y^2 = 16 y^2 + 9 y^2 < 16 y^2 + 16 x^2`. -/
theorem acute_of_ratio {x y z : ℕ} (hx : 0 < x) (h1 : 4 * y ≤ 5 * x) (h2 : 4 * z ≤ 5 * y) :
    z ^ 2 < x ^ 2 + y ^ 2 := by
  have h3 : 3 * y < 4 * x := by omega
  have hz : (4 * z) ^ 2 ≤ (5 * y) ^ 2 := Nat.pow_le_pow_left h2 2
  have hy : (3 * y) ^ 2 < (4 * x) ^ 2 := Nat.pow_lt_pow_left h3 (by norm_num)
  nlinarith

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a334763.main := by
  intro h1 h2 n hn
  by_cases hn20 : n ≤ 20
  · exact h1 n hn hn20
  · have hn20 : 20 < n := by omega
    have hS : n ∉ ({1, 2, 3, 4, 5, 9} : Finset ℕ) := by simp; omega
    simp only [hS, not_false_eq_true, iff_true]
    exact acute_of_ratio (by have := ulam_ge n hn; omega) (h2 n hn20) (h2 (n + 1) (by omega))

end OMA.R_oeis_a334763_R1
