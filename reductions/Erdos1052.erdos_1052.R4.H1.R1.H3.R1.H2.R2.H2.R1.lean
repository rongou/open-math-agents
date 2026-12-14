import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R1_H3_R1_H2_R2

/-! Rank realized orders by the longest divisibility chain below them. Each rank is an antichain. -/
namespace OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H3_R1_H2_R2_H2_R1

def H1 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ q ∈ n.primeFactors, q ≠ 2 → 2 ≤ n.factorization q →
    let e := n.factorization q
    let s := ∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), p
    let P := (Nat.gcd s (1 + q ^ e)).primeFactors
    let D := (2 * e).divisors.filter (fun d => ∃ p ∈ P, orderOf (q : ZMod p) = d)
    ∀ C ⊆ D, (∀ a ∈ C, ∀ b ∈ C, a ∣ b ∨ b ∣ a) → C.card ≤ B

def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ q ∈ n.primeFactors, q ≠ 2 → 2 ≤ n.factorization q →
    let e := n.factorization q
    let s := ∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), p
    let P := (Nat.gcd s (1 + q ^ e)).primeFactors
    let D := (2 * e).divisors.filter (fun d => ∃ p ∈ P, orderOf (q : ZMod p) = d)
    ∀ C ⊆ D, (∀ a ∈ C, ∀ b ∈ C, a ∣ b → a = b) → C.card ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H3_R1_H2_R2.H2 := by
  classical
  rintro ⟨A, hA⟩ ⟨B, hB⟩
  refine ⟨(A + 1) * B, fun n hn q hq hodd he => ?_⟩
  let e := n.factorization q
  let s := ∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), p
  let P := (Nat.gcd s (1 + q ^ e)).primeFactors
  let D := (2 * e).divisors.filter (fun d => ∃ p ∈ P, orderOf (q : ZMod p) = d)
  change D.card ≤ _
  specialize hA n hn q hq hodd he
  specialize hB n hn q hq hodd he
  let chains (x : ℕ) := D.powerset.filter fun C =>
    (∀ a ∈ C, a ∣ x) ∧ (∀ a ∈ C, ∀ b ∈ C, a ∣ b ∨ b ∣ a)
  let rank (x : ℕ) := (chains x).sup Finset.card
  have bounded (x : ℕ) : rank x ≤ A := by
    apply Finset.sup_le
    intro C hC
    obtain ⟨hs, _, hc⟩ := Finset.mem_filter.mp hC
    exact hA C (Finset.mem_powerset.mp hs) hc
  have strict {x y : ℕ} (hy : y ∈ D) (hxy : x ∣ y) (hne : x ≠ y) :
      rank x < rank y := by
    have hzero : ∅ ∈ chains x := by simp [chains]
    obtain ⟨C, hC, hr⟩ := Finset.exists_mem_eq_sup _ ⟨_, hzero⟩ Finset.card
    obtain ⟨hs, hx, hc⟩ := Finset.mem_filter.mp hC
    have hout : y ∉ C := fun h => hne (Nat.dvd_antisymm hxy (hx y h))
    have hi : insert y C ∈ chains y := by
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_powerset.mpr (Finset.insert_subset hy (Finset.mem_powerset.mp hs)), ?_, ?_⟩
      · intro a ha
        rcases Finset.mem_insert.mp ha with rfl | ha
        · exact dvd_refl _
        · exact (hx a ha).trans hxy
      · intro a ha b hb
        rcases Finset.mem_insert.mp ha with rfl | haC <;>
          rcases Finset.mem_insert.mp hb with rfl | hb
        · exact Or.inl (dvd_refl _)
        · exact Or.inr ((hx b hb).trans hxy)
        · exact Or.inl ((hx a haC).trans hxy)
        · exact hc a haC b hb
    have hle : (insert y C).card ≤ rank y := Finset.le_sup hi
    rw [Finset.card_insert_of_notMem hout] at hle
    exact lt_of_lt_of_le (hr.trans_lt (Nat.lt_succ_self _)) hle
  let levels := Finset.range (A + 1)
  let layer := fun k => D.filter fun x => rank x = k
  calc
    D.card ≤ (levels.biUnion layer).card := by
      apply Finset.card_le_card
      intro x hx
      exact Finset.mem_biUnion.mpr ⟨rank x, Finset.mem_range.mpr (Nat.lt_succ_of_le (bounded x)),
        Finset.mem_filter.mpr ⟨hx, rfl⟩⟩
    _ ≤ levels.card * B := by
      apply Finset.card_biUnion_le_card_mul
      intro k _
      apply hB _ (Finset.filter_subset _ _)
      intro a ha b hb hab
      obtain ⟨_, hka⟩ := Finset.mem_filter.mp ha
      obtain ⟨hbD, hkb⟩ := Finset.mem_filter.mp hb
      by_contra hne
      exact (strict hbD hab hne).ne (hka.trans hkb.symm)
    _ = _ := by simp [levels]

end OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H3_R1_H2_R2_H2_R1
