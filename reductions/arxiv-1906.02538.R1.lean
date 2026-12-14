import OMAStatements.S_arxiv_1906_02538
import Mathlib

/-!
# Reduction to squarefree coefficients for the Hejda–Kala conjecture

Removing a square from a coefficient preserves every representation by
rescaling the corresponding variable. After classifying squarefree forms,
one must check which square multiples of their coefficients retain
universality. Binary nonrepresentation witnesses bound these multiples.
The two sufficiency hypotheses distinguish the established small-prime
rows from the conjectural rows.
-/

namespace OMA.R_arxiv_1906_02538_R1

open OMA.S_arxiv_1906_02538

private def permutations (a b c : ℕ) : List (ℕ × ℕ × ℕ) :=
  [(a, b, c), (a, c, b), (b, a, c), (b, c, a), (c, a, b), (c, b, a)]

private def listed (p l a b c : ℕ) : Prop :=
  ∃ d e f : ℕ, (p, l, d, e, f) ∈ table ∧ (a, b, c) ∈ permutations d e f

private theorem listed_permute {p l a b c d e f : ℕ}
    (h : listed p l a b c) (hperm : (d, e, f) ∈ permutations a b c) : listed p l d e f := by
  obtain ⟨u, v, w, hrow, hcoeff⟩ := h
  refine ⟨u, v, w, hrow, ?_⟩
  simp only [permutations, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at *
  rcases hcoeff with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
    rcases hperm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> simp

private theorem swap_first {p l a b c : ℕ} (h : IsUniversal p l a b c) :
    IsUniversal p l b a c := by
  intro n
  obtain ⟨x, y, z, hxyz⟩ := h n
  exact ⟨y, x, z, by linarith⟩

private theorem swap_last {p l a b c : ℕ} (h : IsUniversal p l a b c) :
    IsUniversal p l a c b := by
  intro n
  obtain ⟨x, y, z, hxyz⟩ := h n
  exact ⟨x, z, y, by linarith⟩

private theorem table_parameters {p l a b c : ℕ} (h : (p, l, a, b, c) ∈ table) :
    p.Prime ∧ 1 ≤ l ∧ l < p ∧ 0 < a ∧ a ≤ b ∧ b ≤ c := by
  have hall : table.all (fun (p, l, a, b, c) ↦
      decide (p.Prime ∧ 1 ≤ l ∧ l < p ∧ 0 < a ∧ a ≤ b ∧ b ≤ c)) = true := by decide
  exact of_decide_eq_true (List.all_eq_true.mp hall _ h)

private theorem listed_of_sorted {p l a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c)
    (h : listed p l a b c) : (p, l, a, b, c) ∈ table := by
  obtain ⟨d, e, f, hrow, hperm⟩ := h
  have ⟨_, _, _, _, hde, hef⟩ := table_parameters hrow
  have heq : (a, b, c) = (d, e, f) := by
    simp only [permutations, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at *
    rcases hperm with h | h | h | h | h | h <;> omega
  injection heq with ha hbc'
  injection hbc' with hb hc
  rwa [ha, hb, hc]

private theorem remove_squares {p l a b c r s t : ℕ}
    (h : IsUniversal p l (a * r ^ 2) (b * s ^ 2) (c * t ^ 2)) : IsUniversal p l a b c := by
  intro n
  obtain ⟨x, y, z, hxyz⟩ := h n
  refine ⟨(r : ℤ) * x, (s : ℤ) * y, (t : ℤ) * z, ?_⟩
  push_cast at hxyz
  linear_combination hxyz

private theorem squarefree_part {n : ℕ} (hn : 0 < n) :
    ∃ a r : ℕ, 0 < r ∧ a * r ^ 2 = n ∧ Squarefree a := by
  obtain ⟨a, r, _, hr, h, ha⟩ := Nat.sq_mul_squarefree_of_pos hn
  exact ⟨a, r, hr, (mul_comm _ _).trans h, ha⟩

/-- Exclusion when all three coefficients are squarefree. -/
def H1 : Prop :=
  ∀ p l a b c : ℕ, p.Prime → 1 ≤ l → l < p →
    Squarefree a → Squarefree b → Squarefree c → IsUniversal p l a b c → listed p l a b c

/-- Lifting listed rows by multiplying coefficients by squares yields only listed universal forms. -/
def H2 : Prop :=
  ∀ p l a b c r s t : ℕ, (p, l, a, b, c) ∈ table → 0 < r → 0 < s → 0 < t →
    IsUniversal p l (a * r ^ 2) (b * s ^ 2) (c * t ^ 2) →
      listed p l (a * r ^ 2) (b * s ^ 2) (c * t ^ 2)

/-- The listed forms for primes up to five are universal on their progressions. -/
def H3 : Prop :=
  ∀ p l a b c : ℕ, (p, l, a, b, c) ∈ table → p ≤ 5 → IsUniversal p l a b c

/-- The listed forms for seven and one hundred and one are universal. -/
def H4 : Prop :=
  ∀ p l a b c : ℕ, (p, l, a, b, c) ∈ table → 5 < p → IsUniversal p l a b c

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_arxiv_1906_02538.main := by
  intro squarefreeCases squareLifts smallCases largeCases
  have exclude (p l a b c : ℕ) (hp : p.Prime) (hl : 1 ≤ l) (hlp : l < p)
      (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hu : IsUniversal p l a b c) :
      listed p l a b c := by
    obtain ⟨A, r, hr, ha', hA⟩ := squarefree_part ha
    obtain ⟨B, s, hs, hb', hB⟩ := squarefree_part hb
    obtain ⟨C, t, ht, hc', hC⟩ := squarefree_part hc
    rw [← ha', ← hb', ← hc'] at hu ⊢
    obtain ⟨d, e, f, hrow, hperm⟩ := squarefreeCases p l A B C hp hl hlp hA hB hC
      (remove_squares hu)
    simp only [permutations, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hperm
    rcases hperm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact squareLifts _ _ _ _ _ _ _ _ hrow hr hs ht hu
    · exact listed_permute (squareLifts _ _ _ _ _ _ _ _ hrow hr ht hs (swap_last hu)) (by
        simp [permutations])
    · exact listed_permute (squareLifts _ _ _ _ _ _ _ _ hrow hs hr ht (swap_first hu)) (by
        simp [permutations])
    · exact listed_permute
        (squareLifts _ _ _ _ _ _ _ _ hrow ht hr hs (swap_first (swap_last hu))) (by
          simp [permutations])
    · exact listed_permute
        (squareLifts _ _ _ _ _ _ _ _ hrow hs ht hr (swap_last (swap_first hu))) (by
          simp [permutations])
    · exact listed_permute
        (squareLifts _ _ _ _ _ _ _ _ hrow ht hs hr (swap_first (swap_last (swap_first hu)))) (by
          simp [permutations])
  constructor
  · let pairs := table.toFinset.image (fun (p, l, _, _, _) ↦ (p, l))
    apply pairs.finite_toSet.subset
    rintro ⟨p, l⟩ ⟨hp, hl, hlp, a, b, c, ha, hb, hc, hu⟩
    obtain ⟨d, e, f, hd, _⟩ := exclude p l a b c hp hl hlp ha hb hc hu
    exact Finset.mem_image.mpr ⟨(p, l, d, e, f), List.mem_toFinset.mpr hd, rfl⟩
  · intro p l a b c
    constructor
    · rintro ⟨hp, hl, hlp, ha, hab, hbc, hu⟩
      exact listed_of_sorted hab hbc
        (exclude p l a b c hp hl hlp ha (ha.trans_le hab) ((ha.trans_le hab).trans_le hbc) hu)
    · intro h
      obtain ⟨hp, hl, hlp, ha, hab, hbc⟩ := table_parameters h
      refine ⟨hp, hl, hlp, ha, hab, hbc, ?_⟩
      by_cases hsmall : p ≤ 5
      · exact smallCases _ _ _ _ _ h hsmall
      · exact largeCases _ _ _ _ _ h (Nat.lt_of_not_ge hsmall)

end OMA.R_arxiv_1906_02538_R1
