-- Credit: @Bytes007
import OMAReductions.R_CollatzConjecture_collatz_conjecture_R2_H2_R1_H3_R1_H3_R1_H4_R1

/-!
Reduction CollatzConjecture.collatz_conjecture.R2.H2.R1.H3.R1.H3.R1.H4.R1.H1.R1 of step
CollatzConjecture.collatz_conjecture.R2.H2.R1.H3.R1.H3.R1.H4.R1.H1.

Idea (2-adic refinement from depth 20 to depth 100, stated as a sieve premise instead of a mask).
Write `n = 2^100 q + r`. For the standard Collatz map, as long as fewer than 100 halvings have
happened, `T^m n = a q + b` with `a = 3^o 2^(100-e)` even, so the parity of `T^m n` is the parity
of `b`: the parity vector is forced by `r = n % 2^100`. The iteration in `H1`/`H2` follows that
forced prefix on `(a, b, 3001^o, 2^e 1000^o)` and stops as soon as `3001^o < 2^e 1000^o`
(the goal of the step) or `a` is odd (`e = 100`). If it stopped on the goal, `main` proves the step
for `n` directly (lemma `inv_iter`, an induction over the iteration, no case enumeration).
Only `n` whose prefix of 100 halvings never reaches the goal remain, split into `H1`/`H2` by the
step's classes mod 8192. The step's testBit mask is exactly the set of classes mod `2^20` that are
not certified within 20 halvings, so it is implied by the premise and dropped.

Size of the residual: of the 2063 classes mod `2^20` of the step, a fraction of about 1.02%
(computed exactly by a dynamic program over the uniformly distributed parity vectors of depth
100; about 67.5% at depth 24, 24% at depth 40, 8% at depth 60) is left in `H1 ∨ H2`.
Each `Hk` is the step's own statement on fewer `n`, so it is true if the Collatz conjecture is.
-/

namespace OMA.R_CollatzConjecture_collatz_conjecture_R2_H2_R1_H3_R1_H3_R1_H4_R1_H1_R1

open CollatzConjecture

def H1 : Prop :=
  ∀ n : ℕ, 50000 ≤ n → n % 8192 ∈ ([91, 111, 319, 415, 447, 603, 767, 795, 831, 871, 895, 1115, 1343] : List ℕ) → n % 3 ≠ 2 →
    (let p := (fun p : ℕ × ℕ × ℕ × ℕ =>
      if p.1 % 2 = 1 ∨ p.2.2.1 < p.2.2.2 then p
      else if p.2.1 % 2 = 0 then (p.1 / 2, p.2.1 / 2, p.2.2.1, 2 * p.2.2.2)
      else (3 * p.1, 3 * p.2.1 + 1, 3001 * p.2.2.1, 1000 * p.2.2.2))^[256]
        (2 ^ 100, n % 2 ^ 100, 1, 1)
     p.2.2.2 ≤ p.2.2.1) →
    ∃ m : ℕ,
      let e := ((Finset.range m).filter (fun i => collatzStep^[i] n % 2 = 0)).card
      let o := ((Finset.range m).filter (fun i => collatzStep^[i] n % 2 = 1)).card
      3001 ^ o < 2 ^ e * 1000 ^ o

def H2 : Prop :=
  ∀ n : ℕ, 50000 ≤ n → n % 8192 ∈ ([1407, 1439, 1471, 1627, 1639, 1791, 1819, 1895, 1919, 1959, 2043, 2139] : List ℕ) → n % 3 ≠ 2 →
    (let p := (fun p : ℕ × ℕ × ℕ × ℕ =>
      if p.1 % 2 = 1 ∨ p.2.2.1 < p.2.2.2 then p
      else if p.2.1 % 2 = 0 then (p.1 / 2, p.2.1 / 2, p.2.2.1, 2 * p.2.2.2)
      else (3 * p.1, 3 * p.2.1 + 1, 3001 * p.2.2.1, 1000 * p.2.2.2))^[256]
        (2 ^ 100, n % 2 ^ 100, 1, 1)
     p.2.2.2 ≤ p.2.2.1) →
    ∃ m : ℕ,
      let e := ((Finset.range m).filter (fun i => collatzStep^[i] n % 2 = 0)).card
      let o := ((Finset.range m).filter (fun i => collatzStep^[i] n % 2 = 1)).card
      3001 ^ o < 2 ^ e * 1000 ^ o

section Helpers

private def F (p : ℕ × ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ × ℕ :=
  if p.1 % 2 = 1 ∨ p.2.2.1 < p.2.2.2 then p
  else if p.2.1 % 2 = 0 then (p.1 / 2, p.2.1 / 2, p.2.2.1, 2 * p.2.2.2)
  else (3 * p.1, 3 * p.2.1 + 1, 3001 * p.2.2.1, 1000 * p.2.2.2)

private lemma evens_succ (n m : ℕ) :
    ((Finset.range (m + 1)).filter (fun i => collatzStep^[i] n % 2 = 0)).card =
      ((Finset.range m).filter (fun i => collatzStep^[i] n % 2 = 0)).card +
        (if collatzStep^[m] n % 2 = 0 then 1 else 0) := by
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp)]
  · rfl

private lemma odds_succ (n m : ℕ) :
    ((Finset.range (m + 1)).filter (fun i => collatzStep^[i] n % 2 = 1)).card =
      ((Finset.range m).filter (fun i => collatzStep^[i] n % 2 = 1)).card +
        (if collatzStep^[m] n % 2 = 1 then 1 else 0) := by
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp)]
  · rfl

private def Inv (n q : ℕ) (p : ℕ × ℕ × ℕ × ℕ) : Prop :=
  ∃ m : ℕ, collatzStep^[m] n = p.1 * q + p.2.1 ∧
    p.2.2.1 = 3001 ^ ((Finset.range m).filter (fun i => collatzStep^[i] n % 2 = 1)).card ∧
    p.2.2.2 = 2 ^ ((Finset.range m).filter (fun i => collatzStep^[i] n % 2 = 0)).card *
      1000 ^ ((Finset.range m).filter (fun i => collatzStep^[i] n % 2 = 1)).card

private lemma inv_step (n q : ℕ) (p : ℕ × ℕ × ℕ × ℕ) (hp : Inv n q p) : Inv n q (F p) := by
  obtain ⟨a, b, u, v⟩ := p
  obtain ⟨m, hm, hu, hv⟩ := hp
  simp only at hm hu hv
  unfold F
  simp only
  by_cases hstop : a % 2 = 1 ∨ u < v
  · rw [if_pos hstop]; exact ⟨m, hm, hu, hv⟩
  rw [if_neg hstop]
  have ha : a % 2 = 0 := by omega
  have ha2 : a = 2 * (a / 2) := by omega
  have haq : a * q = 2 * ((a / 2) * q) := by
    calc a * q = (2 * (a / 2)) * q := by rw [← ha2]
      _ = 2 * ((a / 2) * q) := by ring
  by_cases hb : b % 2 = 0
  · rw [if_pos hb]
    have hpar : collatzStep^[m] n % 2 = 0 := by rw [hm, haq]; omega
    refine ⟨m + 1, ?_, ?_, ?_⟩
    · simp only
      rw [Function.iterate_succ_apply', hm]
      have hev : Even (a * q + b) := by rw [Nat.even_iff, haq]; omega
      unfold collatzStep
      rw [if_pos hev, haq]
      omega
    · have hodd : ¬ collatzStep^[m] n % 2 = 1 := by omega
      simp only
      rw [odds_succ, hu, if_neg hodd, Nat.add_zero]
    · have hodd : ¬ collatzStep^[m] n % 2 = 1 := by omega
      simp only
      rw [odds_succ, evens_succ, hv, if_neg hodd, if_pos hpar, Nat.add_zero, pow_succ]
      ring
  · rw [if_neg hb]
    have hpar : collatzStep^[m] n % 2 = 1 := by rw [hm, haq]; omega
    refine ⟨m + 1, ?_, ?_, ?_⟩
    · simp only
      rw [Function.iterate_succ_apply', hm]
      have hnev : ¬ Even (a * q + b) := by rw [Nat.even_iff, haq]; omega
      unfold collatzStep
      rw [if_neg hnev]
      ring
    · simp only
      rw [odds_succ, hu, if_pos hpar, pow_succ]
      ring
    · have hev0 : ¬ collatzStep^[m] n % 2 = 0 := by omega
      simp only
      rw [odds_succ, evens_succ, hv, if_pos hpar, if_neg hev0, Nat.add_zero, pow_succ]
      ring

private lemma inv_iter (n q : ℕ) : ∀ k (p : ℕ × ℕ × ℕ × ℕ), Inv n q p → Inv n q (F^[k] p)
  | 0, p, hp => hp
  | k + 1, p, hp => by
    rw [Function.iterate_succ_apply]
    exact inv_iter n q k (F p) (inv_step n q p hp)

private lemma F_eq : (fun p : ℕ × ℕ × ℕ × ℕ =>
    if p.1 % 2 = 1 ∨ p.2.2.1 < p.2.2.2 then p
    else if p.2.1 % 2 = 0 then (p.1 / 2, p.2.1 / 2, p.2.2.1, 2 * p.2.2.2)
    else (3 * p.1, 3 * p.2.1 + 1, 3001 * p.2.2.1, 1000 * p.2.2.2)) = F := rfl

private lemma certified (n : ℕ)
    (hc : ¬ (F^[256] (2 ^ 100, n % 2 ^ 100, 1, 1)).2.2.2 ≤ (F^[256] (2 ^ 100, n % 2 ^ 100, 1, 1)).2.2.1) :
    ∃ m : ℕ,
      let e := ((Finset.range m).filter (fun i => collatzStep^[i] n % 2 = 0)).card
      let o := ((Finset.range m).filter (fun i => collatzStep^[i] n % 2 = 1)).card
      3001 ^ o < 2 ^ e * 1000 ^ o := by
  have h0 : Inv n (n / 2 ^ 100) (2 ^ 100, n % 2 ^ 100, 1, 1) := by
    refine ⟨0, ?_, ?_, ?_⟩
    · simp only [Function.iterate_zero, id_eq]
      exact (Nat.div_add_mod' n (2 ^ 100)).symm.trans (by ring)
    · simp
    · simp
  obtain ⟨m, -, hu, hv⟩ := inv_iter n (n / 2 ^ 100) 256 _ h0
  refine ⟨m, ?_⟩
  simp only
  rw [← hu, ← hv]
  omega

private lemma base_split {n : ℕ} (h : n % 8192 ∈ ([91, 111, 319, 415, 447, 603, 767, 795, 831, 871, 895, 1115, 1343, 1407, 1439, 1471, 1627, 1639, 1791, 1819, 1895, 1919, 1959, 2043, 2139] : List ℕ)) :
    n % 8192 ∈ ([91, 111, 319, 415, 447, 603, 767, 795, 831, 871, 895, 1115, 1343] : List ℕ) ∨ n % 8192 ∈ ([1407, 1439, 1471, 1627, 1639, 1791, 1819, 1895, 1919, 1959, 2043, 2139] : List ℕ) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢
  omega

end Helpers

theorem main : H1 → H2 → OMA.R_CollatzConjecture_collatz_conjecture_R2_H2_R1_H3_R1_H3_R1_H4_R1.H1 := by
  intro hyp1 hyp2 n hn hL _ hmod3
  by_cases hc :
    (let p := (fun p : ℕ × ℕ × ℕ × ℕ =>
      if p.1 % 2 = 1 ∨ p.2.2.1 < p.2.2.2 then p
      else if p.2.1 % 2 = 0 then (p.1 / 2, p.2.1 / 2, p.2.2.1, 2 * p.2.2.2)
      else (3 * p.1, 3 * p.2.1 + 1, 3001 * p.2.2.1, 1000 * p.2.2.2))^[256]
        (2 ^ 100, n % 2 ^ 100, 1, 1)
     p.2.2.2 ≤ p.2.2.1)
  · rcases base_split hL with h | h
    · exact hyp1 n hn h hmod3 hc
    · exact hyp2 n hn h hmod3 hc
  · rw [F_eq] at hc
    exact certified n hc

end OMA.R_CollatzConjecture_collatz_conjecture_R2_H2_R1_H3_R1_H3_R1_H4_R1_H1_R1
