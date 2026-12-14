import OMAStatements.S_oeis_a371699

/-! Use the base-136 witnesses from the previous proof. A single finite
check rules out all descending candidates through the ascending witness. -/
open OMA.S_oeis_a371699 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a371699.main) := by
  intro h
  let desc (m : ℕ) := 1 < m ∧ ¬ m.Prime ∧ m ∣ concat 136 m.primeFactorsList.reverse
  have hle : a 136 ≤ 105 := (h 136 (by decide)).trans
    (Nat.sInf_le (show 1 < 105 ∧ ¬ Nat.Prime 105 ∧
      105 ∣ concat 136 (Nat.primeFactorsList 105) by decide +kernel))
  have hw : {m | desc m}.Nonempty := ⟨342, by decide +kernel⟩
  have checked : ∀ m : Fin 106, ¬ desc m.val := by decide +kernel
  exact checked ⟨a 136, by omega⟩ (Nat.sInf_mem hw)
