import OMAStatements.S_mo_407359

open OMA.S_mo_407359

open Finset

/-- The tuples of `d`-subsets that avoid every element of `t` are the tuples of `d`-subsets of
the complement of `t`. -/
theorem OMA.card_avoid (n k d : ℕ) (t : Finset (Fin n)) :
    ((samples n k d).filter fun A => ∀ j ∈ t, ∀ i, j ∉ A i).card
      = ((n - t.card).choose d) ^ k := by
  have h : ((samples n k d).filter fun A => ∀ j ∈ t, ∀ i, j ∉ A i)
      = Fintype.piFinset fun _ : Fin k => powersetCard d tᶜ := by
    ext A
    simp [samples]
    constructor
    · rintro ⟨h1, h2⟩ i
      refine ⟨fun x hx => ?_, h1 i⟩
      rw [mem_compl]
      exact fun hxt => h2 x hxt i hx
    · intro h
      refine ⟨fun i => (h i).2, fun j hj i hji => ?_⟩
      have h3 := (h i).1 hji
      rw [mem_compl] at h3
      exact h3 hj
  rw [h, Fintype.card_piFinset]
  simp [card_powersetCard, card_compl]

/-- Inclusion-exclusion count of the covering tuples. -/
theorem OMA.card_covering (n k d : ℕ) :
    ((covering n k d).card : ℤ)
      = ∑ r ∈ range (n + 1), (-1 : ℤ) ^ r * (n.choose r : ℤ) * ((n - r).choose d : ℤ) ^ k := by
  classical
  have key := inclusion_exclusion_sum_inf_compl (G := ℤ) (univ : Finset (Fin n))
    (fun j => (univ.filter fun A : Fin k → Finset (Fin n) => ∀ i, j ∉ A i))
    (fun A => if A ∈ samples n k d then 1 else 0)
  have hL : (univ.inf fun j : Fin n =>
      (univ.filter fun A : Fin k → Finset (Fin n) => ∀ i, j ∉ A i)ᶜ).filter
        (fun A => A ∈ samples n k d) = covering n k d := by
    ext A
    simp only [covering, mem_filter, Finset.mem_inf, mem_compl, mem_univ,
      true_and, not_forall, not_not, true_imp_iff]
    rw [and_comm]
    refine and_congr_right fun _ => ?_
    constructor
    · intro h
      ext j
      simp only [mem_biUnion, mem_univ, true_and, iff_true]
      exact h j
    · intro h j
      have hj : j ∈ univ.biUnion A := by rw [h]; exact mem_univ j
      simpa using hj
  have hR : ∀ t : Finset (Fin n),
      (t.inf fun j => (univ.filter fun A : Fin k → Finset (Fin n) => ∀ i, j ∉ A i)).filter
        (fun A => A ∈ samples n k d)
      = (samples n k d).filter fun A => ∀ j ∈ t, ∀ i, j ∉ A i := by
    intro t
    ext A
    simp only [mem_filter, Finset.mem_inf, mem_univ, true_and]
    exact and_comm
  simp only [sum_boole, hL, hR, OMA.card_avoid, smul_eq_mul] at key
  rw [key]
  have hs := sum_powerset_apply_card (α := ℤ)
    (fun m => (-1 : ℤ) ^ m * ((n - m).choose d : ℤ) ^ k) (x := (univ : Finset (Fin n)))
  simp only [card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
  push_cast
  rw [hs]
  refine sum_congr rfl fun r _ => ?_
  ring

theorem OMA.solution : type_of% @OMA.S_mo_407359.main := by
  intro n k d hdn
  unfold coverProbability
  have h1 : ((samples n k d).card : ℚ) = (n.choose d : ℚ) ^ k := by
    have := OMA.card_avoid n k d ∅
    simp at this
    rw [this]
    push_cast
    rfl
  have h2 := OMA.card_covering n k d
  have h3 : ((covering n k d).card : ℚ)
      = ∑ r ∈ range (n + 1), (-1 : ℚ) ^ r * (n.choose r : ℚ) * ((n - r).choose d : ℚ) ^ k := by
    have := congrArg (Int.cast : ℤ → ℚ) h2
    push_cast at this
    exact this
  rw [h1, h3]

