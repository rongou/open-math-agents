import OMAReductions.R_oeis_a271620_R1

-- Credit: @TheBeems

/-!
# High and low valuations in the first row of three-pile Sharing Nim

Multiples of 4096 cover all the odd 2-adic valuations at least thirteen.
For the five remaining valuations, pile symmetry and color localization allow
the search for a bounded missing color to use only two short option windows.
-/

namespace OMA.R_oeis_a271620_R1_H3_R1

open OMA.S_oeis_a271620

/-- A bound of three on multiples of 4096. The computer-assisted tail argument
is described in desk note #2514924. This hypothesis requires a Lean proof. -/
def H1 : Prop :=
  ∀ g : Position → ℕ, IsGrundy g → ∀ t : ℕ, g ![0, 0, 4096 * t] ≤ 3

/-- A position of a given color has a small middle pile or a small gap
between its two largest piles after translation and sorting. The mathematical
argument is described in desk note #2515685. This hypothesis also requires a
Lean proof. -/
def H2 : Prop :=
  ∀ g : Position → ℕ, IsGrundy g → ∀ a b : ℕ, a ≤ b →
    min a (b - a) ≤ 7 * g ![0, a, b]

/-- For each low valuation and each index of that valuation, some bounded
color `c` is absent from both option windows of width controlled by `c`. -/
def H3 : Prop :=
  ∀ g : Position → ℕ, IsGrundy g → ∀ k : ℕ, k < 5 →
    ∃ B : ℕ, ∀ j : ℕ,
      let n := 2 ^ (2 * k + 3) * (2 * j + 1)
      ∃ c : ℕ, c ≤ B ∧ ∀ u : ℕ, 0 < u → 2 * u ≤ n →
        min u ((n - u) - u) ≤ 7 * c → g ![0, u, n - u] ≠ c

section

private theorem move_reindex (s : Fin 3 → Fin 3) (hs : Function.Involutive s)
    {p q : Position} (h : IsMove p q) : IsMove (p ∘ s) (q ∘ s) := by
  obtain ⟨i, j, hij, u, hu, hcap, hqi, hqj, hrest⟩ := h
  have inv (l : Fin 3) : s (s l) = l := hs l
  refine ⟨s i, s j, fun he => hij (hs.injective he), u, hu, ?_, ?_, ?_, ?_⟩
  · simpa only [Function.comp_apply, inv] using hcap
  · simpa only [Function.comp_apply, inv] using hqi
  · simpa only [Function.comp_apply, inv] using hqj
  · intro l hli hlj
    apply hrest (s l)
    · intro he
      exact hli (by simpa only [inv] using congrArg s he)
    · intro he
      exact hlj (by simpa only [inv] using congrArg s he)

private theorem grundy_reindex {g : Position → ℕ} (hg : IsGrundy g)
    (s : Fin 3 → Fin 3) (hs : Function.Involutive s) (p : Position) :
    g (p ∘ s) = g p := by
  have inv (q : Position) : (q ∘ s) ∘ s = q := by
    funext l
    change q (s (s l)) = q l
    rw [hs l]
  have hg' : IsGrundy (fun q => g (q ∘ s)) := by
    intro r
    change IsLeast {c : ℕ | ∀ q : Position, IsMove r q → g (q ∘ s) ≠ c} (g (r ∘ s))
    have he :
        {c : ℕ | ∀ q : Position, IsMove r q → g (q ∘ s) ≠ c} =
          {c : ℕ | ∀ q : Position, IsMove (r ∘ s) q → g q ≠ c} := by
      ext c
      simp only [Set.mem_ofPred_eq]
      constructor
      · intro h q hq
        have hback : IsMove r (q ∘ s) := by
          simpa only [inv] using move_reindex s hs hq
        simpa only [inv] using h (q ∘ s) hback
      · intro h q hq
        exact h (q ∘ s) (move_reindex s hs hq)
    rw [he]
    exact hg (r ∘ s)
  exact congrFun (OMA.R_oeis_a271620_R1.grundy_unique hg' hg) p

private theorem grundy_swap_first {g : Position → ℕ} (hg : IsGrundy g) (u v : ℕ) :
    g ![u, 0, v] = g ![0, u, v] := by
  let s : Fin 3 → Fin 3 := ![1, 0, 2]
  have hs : Function.Involutive s := by
    intro l
    fin_cases l <;> rfl
  have he : (![0, u, v] : Position) ∘ s = ![u, 0, v] := by
    funext l
    fin_cases l <;> rfl
  rw [← he]
  exact grundy_reindex hg s hs ![0, u, v]

private theorem first_row_move {n u : ℕ} (hu : 0 < u) (hcap : 2 * u ≤ n) :
    IsMove ![0, 0, n] ![0, u, n - u] := by
  refine ⟨2, 1, by decide, u, hu, ?_, ?_, ?_, ?_⟩
  · change 0 + 2 * u ≤ n
    simpa only [Nat.zero_add] using hcap
  · rfl
  · exact (Nat.zero_add u).symm
  · intro l hl2 hl1
    fin_cases l
    · rfl
    · exact (hl1 rfl).elim
    · exact (hl2 rfl).elim

private theorem first_row_options {n : ℕ} {q : Position}
    (h : IsMove ![0, 0, n] q) :
    ∃ u : ℕ, 0 < u ∧ 2 * u ≤ n ∧ (q = ![0, u, n - u] ∨ q = ![u, 0, n - u]) := by
  obtain ⟨i, j, hij, u, hu, hcap, hqi, hqj, hrest⟩ := h
  have hi : i = 2 := by
    fin_cases i
    · change (![0, 0, n] : Position) j + 2 * u ≤ 0 at hcap
      omega
    · change (![0, 0, n] : Position) j + 2 * u ≤ 0 at hcap
      omega
    · rfl
  subst i
  fin_cases j
  · change 0 + 2 * u ≤ n at hcap
    refine ⟨u, hu, by omega, Or.inr ?_⟩
    funext l
    fin_cases l
    · change q 0 = u
      change q 0 = 0 + u at hqj
      simpa only [Nat.zero_add] using hqj
    · exact hrest 1 (by decide) (by decide)
    · exact hqi
  · change 0 + 2 * u ≤ n at hcap
    refine ⟨u, hu, by omega, Or.inl ?_⟩
    funext l
    fin_cases l
    · exact hrest 0 (by decide) (by decide)
    · change q 1 = u
      change q 1 = 0 + u at hqj
      simpa only [Nat.zero_add] using hqj
    · exact hqi
  · exact (hij rfl).elim

/-- The first-row value is at most `B` exactly when some color at most `B`
is absent from the options that transfer tokens to the second pile. -/
theorem row_le_iff_missing {g : Position → ℕ} (hg : IsGrundy g) (n B : ℕ) :
    g ![0, 0, n] ≤ B ↔
      ∃ c : ℕ, c ≤ B ∧ ∀ u : ℕ, 0 < u → 2 * u ≤ n → g ![0, u, n - u] ≠ c := by
  constructor
  · intro hB
    refine ⟨g ![0, 0, n], hB, fun u hu hcap => ?_⟩
    exact (hg ![0, 0, n]).1 _ (first_row_move hu hcap)
  · rintro ⟨c, hc, hmissing⟩
    have hleast : g ![0, 0, n] ≤ c := (hg ![0, 0, n]).2 (by
      intro q hq
      obtain ⟨u, hu, hcap, he | he⟩ := first_row_options hq
      · rw [he]
        exact hmissing u hu hcap
      · rw [he, grundy_swap_first hg u (n - u)]
        exact hmissing u hu hcap)
    exact hleast.trans hc

/-- Under color localization, absence from the two windows is equivalent
to absence from the whole option family. -/
private theorem row_le_iff_window_missing {g : Position → ℕ} (hg : IsGrundy g)
    (hloc : H2) (n B : ℕ) : g ![0, 0, n] ≤ B ↔
      ∃ c : ℕ, c ≤ B ∧ ∀ u : ℕ, 0 < u → 2 * u ≤ n →
        min u ((n - u) - u) ≤ 7 * c → g ![0, u, n - u] ≠ c := by
  rw [row_le_iff_missing hg n B]
  constructor
  · rintro ⟨c, hc, hmissing⟩
    exact ⟨c, hc, fun u hu hcap _ => hmissing u hu hcap⟩
  · rintro ⟨c, hc, hmissing⟩
    refine ⟨c, hc, fun u hu hcap he => ?_⟩
    have hwindow := hloc g hg u (n - u) (by omega)
    rw [he] at hwindow
    exact hmissing u hu hcap hwindow he

/-- With localization, the window hypothesis is equivalent to separate
uniform bounds on the five low-valuation classes. -/
theorem low_bounds_iff_missing (hloc : H2) : H3 ↔
    ∀ g : Position → ℕ, IsGrundy g → ∀ k : ℕ, k < 5 →
      ∃ B : ℕ, ∀ j : ℕ, g ![0, 0, 2 ^ (2 * k + 3) * (2 * j + 1)] ≤ B := by
  constructor
  · intro h g hg k hk
    obtain ⟨B, hB⟩ := h g hg k hk
    exact ⟨B, fun j => (row_le_iff_window_missing hg hloc _ B).mpr (hB j)⟩
  · intro h g hg k hk
    obtain ⟨B, hB⟩ := h g hg k hk
    exact ⟨B, fun j => (row_le_iff_window_missing hg hloc _ B).mp (hB j)⟩

theorem main : H1 → H2 → H3 → OMA.R_oeis_a271620_R1.H3 := by
  intro h1 h2 h3 g hg
  have low := (low_bounds_iff_missing h2).mp h3 g hg
  obtain ⟨B0, hb0⟩ := low 0 (by decide)
  obtain ⟨B1, hb1⟩ := low 1 (by decide)
  obtain ⟨B2, hb2⟩ := low 2 (by decide)
  obtain ⟨B3, hb3⟩ := low 3 (by decide)
  obtain ⟨B4, hb4⟩ := low 4 (by decide)
  refine ⟨3 + B0 + B1 + B2 + B3 + B4, ?_⟩
  intro k j
  by_cases hk : k < 5
  · have hcases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl
    · exact (hb0 j).trans (by omega)
    · exact (hb1 j).trans (by omega)
    · exact (hb2 j).trans (by omega)
    · exact (hb3 j).trans (by omega)
    · exact (hb4 j).trans (by omega)
  · have hexp : 2 * k + 3 = 12 + (2 * k + 3 - 12) := by omega
    have hn : 2 ^ (2 * k + 3) * (2 * j + 1) =
        4096 * (2 ^ (2 * k + 3 - 12) * (2 * j + 1)) := by
      calc
        2 ^ (2 * k + 3) * (2 * j + 1) =
            2 ^ (12 + (2 * k + 3 - 12)) * (2 * j + 1) :=
          congrArg (fun e : ℕ => 2 ^ e * (2 * j + 1)) hexp
        _ = _ := by rw [pow_add, Nat.mul_assoc, show (2 : ℕ) ^ 12 = 4096 by decide]
    rw [hn]
    exact (h1 g hg _).trans (by omega)

end

end OMA.R_oeis_a271620_R1_H3_R1
