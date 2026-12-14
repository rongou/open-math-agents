import OMAStatements.S_mo_421224

noncomputable section
open MvPolynomial OMA.S_mo_421224
namespace TorusObstruction

def freq : Freq := ![1, 0, 0]

theorem different : freq ≠ -freq := by
  intro h
  have hh := congrFun h (0 : Fin 3)
  norm_num [freq] at hh

def mode (k : ℕ) (n : Freq) : P :=
  if n = freq then X 1 ^ k else if n = -freq then X 2 ^ k else 0

theorem positive_mode (k : ℕ) : mode k freq = X 1 ^ k := by simp [mode]

theorem negative_mode (k : ℕ) : mode k (-freq) = X 2 ^ k := by
  simp [mode, Ne.symm different]

theorem reality (k : ℕ) (n : Freq) : mode k (-n) = conjP (mode k n) := by
  by_cases h : n = freq
  · subst n
    simp [negative_mode, positive_mode, conjP]
  by_cases h' : n = -freq
  · subst n
    simp [negative_mode, positive_mode, conjP]
  have hn : -n ≠ freq := fun he => h' (by simpa using congrArg Neg.neg he)
  simp [mode, h, h', hn, conjP]

theorem tensor_mode (k : ℕ) : Tensor k (mode k) := by
  classical
  refine ⟨?_, reality k, ?_⟩
  · intro n
    unfold mode
    split
    · simpa using (isHomogeneous_X (R := ℂ) (1 : Fin 3)).pow k
    split
    · simpa using (isHomogeneous_X (R := ℂ) (2 : Fin 3)).pow k
    exact isHomogeneous_zero (σ := Fin 3) (R := ℂ) k
  · intro d r
    let weight (n : Freq) : ℝ := (1 + ∑ j, |(n j : ℝ)|)^r * ‖coeff d (mode k n)‖
    refine ⟨max 0 (max (weight freq) (weight (-freq))), ?_⟩
    intro n
    change weight n ≤ _
    by_cases h : n = freq
    · subst n
      exact (le_max_left _ _).trans (le_max_right _ _)
    by_cases h' : n = -freq
    · subst n
      exact (le_max_right _ _).trans (le_max_right _ _)
    simpa [weight, mode, h, h'] using (le_max_left (0 : ℝ) (max (weight freq) (weight (-freq))))

theorem harmonic (k : ℕ) (n : Freq) : lap (mode k n) = 0 := by
  classical
  unfold mode
  split
  · simp [lap]
  split
  · simp [lap]
  simp [lap]

theorem symbol_at : symbol freq = X 0 := by
  simp [symbol, freq]

def sample : Fin 3 → ℂ := ![0,1,0]

theorem impossible (k : ℕ) (hk : 0 < k) (a c : Field) (hc : Codazzi c)
    (he : ∀ n, ∃ q : P, mode k n = C Complex.I * symbol n * a n + metric * q + c n) : False := by
  have h := hc freq 0 1
  have hc' : pderiv 1 (c freq) = 0 := by
    simpa [symbol_at, Pi.single_apply] using h
  obtain ⟨q, hq⟩ := he freq
  rw [positive_mode, symbol_at] at hq
  have hval := congrArg (fun p : P => eval sample (pderiv 1 p)) hq
  simp [metric, hc', sample] at hval
  exact (Nat.ne_of_gt hk) (by exact_mod_cast hval)

end TorusObstruction

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_421224.main) := by
  intro h
  obtain ⟨a, c, _, _, _, hc, he⟩ := h 3 (by decide) (TorusObstruction.mode 3)
    (TorusObstruction.tensor_mode 3) (TorusObstruction.harmonic 3)
  exact TorusObstruction.impossible 3 (by decide) a c hc he
