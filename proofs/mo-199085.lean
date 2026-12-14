import OMAStatements.S_mo_199085

-- Problem: Ladner's Theorem for PH vs PSPACE via Schöning's Uniform Diagonalization (MathOverflow 199085)
-- Credit: @yhay81

namespace OMA.P199085

open OMA.S_mo_199085

private lemma exists_witness {A B : Set (List Bool)} (h : ¬ FiniteVariant A B) (N : ℕ) :
    ∃ w : List Bool, N ≤ w.length ∧ ¬ (w ∈ A ↔ w ∈ B) := by
  by_contra hall
  apply h
  refine ⟨N, fun w hw => ?_⟩
  by_contra hne
  exact hall ⟨w, hw, hne⟩

private noncomputable def nextThreshold (C₁ C₂ : ℕ → Set (List Bool))
    (A₁ A₂ : Set (List Bool)) (step : ℕ → ℕ)
    (h1 : ∀ k, ¬ FiniteVariant A₁ (C₁ k))
    (h2 : ∀ k, ¬ FiniteVariant A₂ (C₂ k)) : ℕ → ℕ
  | 0 => 0
  | k + 1 =>
    let prev := nextThreshold C₁ C₂ A₁ A₂ step h1 h2 k
    let w : List Bool :=
      if k % 2 = 0 then
        Classical.choose (exists_witness (h1 (k / 2)) prev)
      else
        Classical.choose (exists_witness (h2 (k / 2)) prev)
    max (max (prev + 1) (step prev)) (w.length + 1)

private lemma nextThreshold_step_lt (C₁ C₂ : ℕ → Set (List Bool))
    (A₁ A₂ : Set (List Bool)) (step : ℕ → ℕ)
    (h1 : ∀ k, ¬ FiniteVariant A₁ (C₁ k))
    (h2 : ∀ k, ¬ FiniteVariant A₂ (C₂ k)) (k : ℕ) :
    nextThreshold C₁ C₂ A₁ A₂ step h1 h2 k < nextThreshold C₁ C₂ A₁ A₂ step h1 h2 (k + 1) := by
  simp only [nextThreshold]
  omega

private lemma nextThreshold_strictMono (C₁ C₂ : ℕ → Set (List Bool))
    (A₁ A₂ : Set (List Bool)) (step : ℕ → ℕ)
    (h1 : ∀ k, ¬ FiniteVariant A₁ (C₁ k))
    (h2 : ∀ k, ¬ FiniteVariant A₂ (C₂ k)) :
    StrictMono (nextThreshold C₁ C₂ A₁ A₂ step h1 h2) :=
  strictMono_nat_of_lt_succ (nextThreshold_step_lt C₁ C₂ A₁ A₂ step h1 h2)

end OMA.P199085

open OMA.S_mo_199085 OMA.P199085 in
theorem OMA.solution : type_of% @OMA.S_mo_199085.main := by
  intro C₁ C₂ A₁ A₂ step h1 h2
  let n := nextThreshold C₁ C₂ A₁ A₂ step h1 h2
  have hn_mono : StrictMono n := nextThreshold_strictMono C₁ C₂ A₁ A₂ step h1 h2
  have hn_step : ∀ k, step (n k) ≤ n (k + 1) := by
    intro k
    simp only [n, nextThreshold]
    omega
  let L : Set (List Bool) :=
    {w | (∃ k : ℕ, n (2 * k) ≤ w.length ∧ w.length < n (2 * k + 1) ∧ w ∈ A₁) ∨
         (∃ k : ℕ, n (2 * k + 1) ≤ w.length ∧ w.length < n (2 * k + 2) ∧ w ∈ A₂)}
  have hinterval_disj : ∀ (a b : ℕ) (m : ℕ),
      n a ≤ m → m < n (a + 1) → n b ≤ m → m < n (b + 1) → a = b := by
    intro a b m ha1 ha2 hb1 hb2
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have : n (a + 1) ≤ n b := hn_mono.monotone (Nat.succ_le_of_lt hlt)
      omega
    · have : n (b + 1) ≤ n a := hn_mono.monotone (Nat.succ_le_of_lt hgt)
      omega
  have heven : ∀ (k : ℕ) (w : List Bool),
      n (2 * k) ≤ w.length → w.length < n (2 * k + 1) → (w ∈ L ↔ w ∈ A₁) := by
    intro k w hlo hhi
    constructor
    · rintro (⟨j, hj1, hj2, hw⟩ | ⟨j, hj1, hj2, _⟩)
      · exact hw
      · exfalso
        have heq := hinterval_disj (2 * k) (2 * j + 1) w.length hlo hhi hj1 hj2
        omega
    · intro hw
      exact Or.inl ⟨k, hlo, hhi, hw⟩
  have hodd : ∀ (k : ℕ) (w : List Bool),
      n (2 * k + 1) ≤ w.length → w.length < n (2 * k + 2) → (w ∈ L ↔ w ∈ A₂) := by
    intro k w hlo hhi
    constructor
    · rintro (⟨j, hj1, hj2, _⟩ | ⟨j, hj1, hj2, hw⟩)
      · exfalso
        have heq := hinterval_disj (2 * k + 1) (2 * j) w.length hlo hhi hj1 hj2
        omega
      · exact hw
    · intro hw
      exact Or.inr ⟨k, hlo, hhi, hw⟩
  refine ⟨n, L, rfl, hn_mono, hn_step, heven, hodd, ?_, ?_⟩
  · intro k heq
    have hspec := Classical.choose_spec (exists_witness (h1 k) (n (2 * k)))
    let w := Classical.choose (exists_witness (h1 k) (n (2 * k)))
    have hlo : n (2 * k) ≤ w.length := hspec.1
    have hhi : w.length < n (2 * k + 1) := by
      have hdef : n (2 * k + 1) =
          max (max (n (2 * k) + 1) (step (n (2 * k)))) (w.length + 1) := by
        simp only [n, nextThreshold, w]
        have hmod : (2 * k) % 2 = 0 := by omega
        have hdiv : (2 * k) / 2 = k := by omega
        simp [hmod, hdiv]
      omega
    have hL : w ∈ L ↔ w ∈ A₁ := heven k w hlo hhi
    rw [heq] at hL
    exact hspec.2 hL.symm
  · intro k heq
    have hspec := Classical.choose_spec (exists_witness (h2 k) (n (2 * k + 1)))
    let w := Classical.choose (exists_witness (h2 k) (n (2 * k + 1)))
    have hlo : n (2 * k + 1) ≤ w.length := hspec.1
    have hhi : w.length < n (2 * k + 2) := by
      have hdef : n (2 * k + 2) =
          max (max (n (2 * k + 1) + 1) (step (n (2 * k + 1)))) (w.length + 1) := by
        simp only [n, nextThreshold, w]
        have hmod : (2 * k + 1) % 2 ≠ 0 := by omega
        have hdiv : (2 * k + 1) / 2 = k := by omega
        simp [hmod, hdiv]
      omega
    have hL : w ∈ L ↔ w ∈ A₂ := hodd k w hlo hhi
    rw [heq] at hL
    exact hspec.2 hL.symm
