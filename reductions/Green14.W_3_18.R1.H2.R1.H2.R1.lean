import OMAReductions.R_Green14_W_3_18_R1_H2_R1

-- Source: reductions/Green14.W_3_18.R1.H2.R1.lean
/-! Replace maximality by local forcing and split on the last position. -/

namespace OMA.R_Green14_W_3_18_R1_H2_R1_H2_R1

private theorem forced_cells (S : Finset (Fin 311))
    (maximal : ∀ T : Finset (Fin 311), S ⊆ T →
      (∀ a d : Fin 311, 0 < d.val → a.val + 2 * d.val < 311 →
        ¬ ∀ t : Fin 3, Fin.ofNat 311 (a.val + t.val * d.val) ∈ T) → T ⊆ S) :
    ∀ x : Fin 311, x ∉ S → ∃ a d : Fin 311, 0 < d.val ∧ a.val + 2 * d.val < 311 ∧
      ∀ t : Fin 3, Fin.ofNat 311 (a.val + t.val * d.val) ∈ S ∨
        Fin.ofNat 311 (a.val + t.val * d.val) = x := by
  classical
  intro x hx
  by_contra hn
  apply hx
  refine maximal (insert x S) (Finset.subset_insert x S) ?_ (Finset.mem_insert_self x S)
  intro a d hd hb all
  apply hn
  refine ⟨a, d, hd, hb, fun t => ?_⟩
  rcases Finset.mem_insert.mp (all t) with h | h
  · exact Or.inr h
  · exact Or.inl h

private theorem last_value {m : ℕ} (bound : m < 311)
    (last : Fin.ofNat 311 m = (310 : Fin 311)) : m = 310 := by
  have h := congrArg Fin.val last
  have hv : m % 311 = 310 := by
    exact h.trans (show (310 : Fin 311).val = 310 by decide)
  exact (Nat.mod_eq_of_lt bound).symm.trans hv

private theorem red_pair_at_last {S : Finset (Fin 311)}
    (free : ∀ a d : Fin 311, 0 < d.val → a.val + 2 * d.val < 311 →
      ¬ ∀ t : Fin 3, Fin.ofNat 311 (a.val + t.val * d.val) ∈ S)
    {a d : Fin 311} (hd : 0 < d.val) (hb : a.val + 2 * d.val < 311)
    (cover : ∀ t : Fin 3, Fin.ofNat 311 (a.val + t.val * d.val) ∈ S ∨
      Fin.ofNat 311 (a.val + t.val * d.val) = (310 : Fin 311)) :
    ∃ gap : Fin 156, 0 < gap.val ∧ Fin.ofNat 311 (310 - 2 * gap.val) ∈ S ∧
      Fin.ofNat 311 (310 - gap.val) ∈ S := by
  have hsum : a.val + 2 * d.val = 310 := by
    by_contra hne
    apply free a d hd hb
    intro t
    rcases cover t with red | last
    · exact red
    · exfalso
      have ht : t.val = 0 ∨ t.val = 1 ∨ t.val = 2 := by
        have htBound := t.isLt
        omega
      rcases ht with h | h | h <;> rw [h] at last
      · have := last_value (by omega) last
        omega
      · have := last_value (by omega) last
        omega
      · exact hne (last_value hb last)
  have zeroRed : Fin.ofNat 311 a.val ∈ S := by
    have h := cover 0
    simp only [show (0 : Fin 3).val = 0 from rfl, zero_mul, add_zero] at h
    rcases h with red | last
    · exact red
    · have := last_value a.isLt last
      omega
  have oneRed : Fin.ofNat 311 (a.val + d.val) ∈ S := by
    have h := cover 1
    simp only [show (1 : Fin 3).val = 1 from rfl, one_mul] at h
    rcases h with red | last
    · exact red
    · have := last_value (by omega) last
      omega
  refine ⟨⟨d.val, by omega⟩, hd, ?_, ?_⟩
  · change Fin.ofNat 311 (310 - 2 * d.val) ∈ S
    rw [show 310 - 2 * d.val = a.val by omega]
    exact zeroRed
  · change Fin.ofNat 311 (310 - d.val) ∈ S
    rw [show 310 - d.val = a.val + d.val by omega]
    exact oneRed

/-- Residual with maximality replaced by forced cells, case `310 ∈ S`. -/
def H1 : Prop :=
  let Free (T : Finset (Fin 311)) : Prop :=
    ∀ a d : Fin 311, 0 < d.val → a.val + 2 * d.val < 311 →
      ¬ ∀ t : Fin 3, Fin.ofNat 311 (a.val + t.val * d.val) ∈ T
  ∀ S : Finset (Fin 311), Free S →
    (∀ x : Fin 311, x ∉ S → ∃ a d : Fin 311, 0 < d.val ∧ a.val + 2 * d.val < 311 ∧
      ∀ t : Fin 3, Fin.ofNat 311 (a.val + t.val * d.val) ∈ S ∨
        Fin.ofNat 311 (a.val + t.val * d.val) = x) →
    (∀ a d : Fin 311, 0 < d.val → a.val + 17 * d.val < 311 →
      ∃ t : Fin 18, Fin.ofNat 311 (a.val + t.val * d.val) ∈ S) →
    (∃ d : Fin 156, 0 < d.val ∧ ∀ t : Fin 2,
      Fin.ofNat 311 (311 - (2 - t.val) * d.val) ∈ S) →
    (¬ ({42, 43, 123, 172, 200, 215, 219, 254, 265, 272, 273, 291, 296} : Finset (Fin 311)) ⊆ S) →
    (¬ ({6, 19, 37, 91, 100, 118, 138, 161, 187, 192, 210, 216, 218, 229, 237} : Finset (Fin 311)) ⊆ S) →
    (310 : Fin 311) ∈ S →
    ∃ d : Fin 19, 0 < d.val ∧ ∀ t : Fin 17,
      Fin.ofNat 311 (311 - (17 - t.val) * d.val) ∉ S

/-- Case `310 ∉ S`, with the forced red pair ending at 310. -/
def H2 : Prop :=
  let Free (T : Finset (Fin 311)) : Prop :=
    ∀ a d : Fin 311, 0 < d.val → a.val + 2 * d.val < 311 →
      ¬ ∀ t : Fin 3, Fin.ofNat 311 (a.val + t.val * d.val) ∈ T
  ∀ S : Finset (Fin 311), Free S →
    (∀ x : Fin 311, x ∉ S → ∃ a d : Fin 311, 0 < d.val ∧ a.val + 2 * d.val < 311 ∧
      ∀ t : Fin 3, Fin.ofNat 311 (a.val + t.val * d.val) ∈ S ∨
        Fin.ofNat 311 (a.val + t.val * d.val) = x) →
    (∀ a d : Fin 311, 0 < d.val → a.val + 17 * d.val < 311 →
      ∃ t : Fin 18, Fin.ofNat 311 (a.val + t.val * d.val) ∈ S) →
    (∃ d : Fin 156, 0 < d.val ∧ ∀ t : Fin 2,
      Fin.ofNat 311 (311 - (2 - t.val) * d.val) ∈ S) →
    (¬ ({42, 43, 123, 172, 200, 215, 219, 254, 265, 272, 273, 291, 296} : Finset (Fin 311)) ⊆ S) →
    (¬ ({6, 19, 37, 91, 100, 118, 138, 161, 187, 192, 210, 216, 218, 229, 237} : Finset (Fin 311)) ⊆ S) →
    (310 : Fin 311) ∉ S →
    (∃ d : Fin 156, 0 < d.val ∧ Fin.ofNat 311 (310 - 2 * d.val) ∈ S ∧
      Fin.ofNat 311 (310 - d.val) ∈ S) →
    ∃ d : Fin 19, 0 < d.val ∧ ∀ t : Fin 17,
      Fin.ofNat 311 (311 - (17 - t.val) * d.val) ∉ S

theorem main : H1 → H2 → OMA.R_Green14_W_3_18_R1_H2_R1.H2 := by
  intro h1 h2
  simp only [OMA.R_Green14_W_3_18_R1_H2_R1.H2]
  intro S free maximal hit ends ha hb
  have forced := forced_cells S maximal
  by_cases h310 : (310 : Fin 311) ∈ S
  · exact h1 S free forced hit ends ha hb h310
  · obtain ⟨a, d, hd, hlt, cover⟩ := forced 310 h310
    exact h2 S free forced hit ends ha hb h310 (red_pair_at_last free hd hlt cover)

end OMA.R_Green14_W_3_18_R1_H2_R1_H2_R1
