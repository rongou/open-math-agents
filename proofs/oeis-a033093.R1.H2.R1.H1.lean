import OMAReductions.R_oeis_a033093_R1_H2_R1

open OMA.S_oeis_a033093

private theorem z {l : List ℕ} (h : ∀ d ∈ l, d = 1) :
    Nat.ofDigits 2 l = 2 ^ l.length - 1 := by
  induction l with
  | nil => rfl
  | cons d l ih =>
    have c : d = 1 := h d (by simp)
    have d : ∀ x ∈ l, x = 1 := fun x hx => h x (by simp [hx])
    have e : 0 < (2 : ℕ) ^ l.length := by positivity
    rw [Nat.ofDigits_cons, c, ih d, List.length_cons, pow_succ]
    omega

private theorem b {b n : ℕ} (f : 2 ≤ b) (g : b < n)
    (h : 0 ∈ Nat.digits b n) : 2 ≤ a n := by
  let i (d : ℕ) := ((Nat.digits d n).filter (· = 0)).length
  have j : ({b, n} : Finset ℕ) ⊆ Finset.Icc 2 (n + 1) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_Icc] at hx ⊢
    omega
  have k : i b + i n ≤ a n := by
    simpa [Finset.sum_pair (ne_of_lt g), a, i] using
      (Finset.sum_le_sum_of_subset (f := i) j)
  have l : 1 ≤ i b := by
    have m : 0 ∈ (Nat.digits b n).filter (· = 0) := by simp [h]
    cases o : (Nat.digits b n).filter (· = 0) with
    | nil => simp [o] at m
    | cons d l => simp [i, o]
  have p : 1 ≤ i n :=
    OMA.R_oeis_a033093_R1.zero_digit (by omega) (by omega) (dvd_refl n)
  omega

theorem OMA.solution : OMA.R_oeis_a033093_R1_H2_R1.H1 := by
  intro p e m s _ _
  have t : 2 < p := lt_of_le_of_ne e.two_le (Ne.symm s)
  have h : 0 ∈ Nat.digits 2 p := by
    by_contra h0
    have v : ∀ d ∈ Nat.digits 2 p, d = 1 := by
      intro d c
      have w := Nat.digits_lt_base (by decide : 1 < 2) c
      have x : d ≠ 0 := fun he => h0 (he ▸ c)
      omega
    have he := z v
    rw [Nat.ofDigits_digits] at he
    exact m _ he
  have y := b (b := 2) (by decide) t h
  omega


