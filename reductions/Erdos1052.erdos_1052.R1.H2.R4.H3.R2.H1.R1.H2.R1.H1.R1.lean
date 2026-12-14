import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R4_H3_R2_H1_R1_H2_R1

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R4_H3_R2_H1_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ j : ℕ, ∃ C : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ¬ Squarefree (n / 2 ^ padicValNat 2 n) → ∀ p ∈ n.primeFactors,
    ∀ S : Finset ℕ, (∀ d ∈ S, (∃ k : ℕ, Odd k ∧ n.factorization p = d * k) ∧
      ∃ q ∈ (1 + p ^ d).primeFactors, q ≠ 2 ∧ 2 ≤ n.factorization q ∧
        Odd (n.factorization q) ∧ (1 + q).factorization 2 = j ∧
        ∀ e < d, (∃ t : ℕ, Odd t ∧ d = e * t) → ¬ q ∣ 1 + p ^ e) →
    (∀ a ∈ S, ∀ b ∈ S, a < b → a ∣ b) → S.card ≤ C

def H2 : Prop :=
  ∀ j : ℕ, ∃ C : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ¬ Squarefree (n / 2 ^ padicValNat 2 n) → ∀ p ∈ n.primeFactors,
    ∀ S : Finset ℕ, (∀ d ∈ S, (∃ k : ℕ, Odd k ∧ n.factorization p = d * k) ∧
      ∃ q ∈ (1 + p ^ d).primeFactors, q ≠ 2 ∧ 2 ≤ n.factorization q ∧
        Odd (n.factorization q) ∧ (1 + q).factorization 2 = j ∧
        ∀ e < d, (∃ t : ℕ, Odd t ∧ d = e * t) → ¬ q ∣ 1 + p ^ e) →
    (∀ a ∈ S, ∀ b ∈ S, a < b → ¬ a ∣ b) → S.card ≤ C

lemma card_bound (A B : ℕ) (S : Finset ℕ)
    (hc : ∀ T ⊆ S, (∀ a ∈ T, ∀ b ∈ T, a < b → a ∣ b) → T.card ≤ A)
    (ha : ∀ T ⊆ S, (∀ a ∈ T, ∀ b ∈ T, a < b → ¬ a ∣ b) → T.card ≤ B) :
    S.card ≤ A * B := by
  classical
  induction A generalizing S with
  | zero =>
    by_contra! h
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (by simpa using h)
    have hh := hc {x} (by simpa using hx) (by simp)
    simp at hh
  | succ A ih =>
    let M := S.filter fun x => ¬ ∃ y ∈ S, x < y ∧ x ∣ y
    have hm : M ⊆ S := Finset.filter_subset _ _
    have hmB : M.card ≤ B := ha M hm (by
      intro a h b hb hab hdvd
      exact (Finset.mem_filter.mp h).2 ⟨b, hm hb, hab, hdvd⟩)
    have hr := ih (S \ M) (by
      intro T hT hchain
      rcases T.eq_empty_or_nonempty with he | hne
      · simp [he]
      let m := T.max' hne
      have hmT : m ∈ T := T.max'_mem hne
      obtain ⟨hms, hnm⟩ := Finset.mem_sdiff.mp (hT hmT)
      have hex : ∃ y ∈ S, m < y ∧ m ∣ y := by
        by_contra h
        exact hnm (Finset.mem_filter.mpr ⟨hms, h⟩)
      obtain ⟨y, hys, hmy, hd⟩ := hex
      have hle : ∀ a ∈ T, a ≤ m := fun a h => T.le_max' a h
      have hy : y ∉ T := fun h => (not_le_of_gt hmy) (hle y h)
      have hcard := hc (insert y T)
        (Finset.insert_subset hys (fun a h => (Finset.mem_sdiff.mp (hT h)).1)) (by
          intro a ha b hb hab
          rcases Finset.mem_insert.mp ha with rfl | hat
          · rcases Finset.mem_insert.mp hb with rfl | hbt
            · omega
            · have := hle b hbt
              omega
          · rcases Finset.mem_insert.mp hb with rfl | hbt
            · rcases (hle a hat).eq_or_lt with rfl | hlt
              · exact hd
              · exact dvd_trans (hchain a hat m hmT hlt) hd
            · exact hchain a hat b hbt hab)
      rw [Finset.card_insert_of_notMem hy] at hcard
      omega) (fun T h => ha T (fun a ha => (Finset.mem_sdiff.mp (h ha)).1))
    have hsum := Finset.card_sdiff_add_card_eq_card hm
    rw [Nat.succ_mul]
    omega

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R4_H3_R2_H1_R1_H2_R1.H1 := by
  classical
  intro hc ha j
  obtain ⟨A, hcA⟩ := hc j
  obtain ⟨B, haB⟩ := ha j
  refine ⟨A * B, fun n hn hns p hp => ?_⟩
  let P := fun d : ℕ => (∃ k : ℕ, Odd k ∧ n.factorization p = d * k) ∧
      ∃ q ∈ (1 + p ^ d).primeFactors, q ≠ 2 ∧ 2 ≤ n.factorization q ∧
        Odd (n.factorization q) ∧ (1 + q).factorization 2 = j ∧
        ∀ e < d, (∃ t : ℕ, Odd t ∧ d = e * t) → ¬ q ∣ 1 + p ^ e
  let S := (n.factorization p).divisors.filter P
  have hs : ∀ d ∈ S, P d := fun d hd => (Finset.mem_filter.mp hd).2
  refine ⟨S, card_bound A B S (fun T ht => hcA n hn hns p hp T (fun d hd => hs d (ht hd)))
    (fun T ht => haB n hn hns p hp T (fun d hd => hs d (ht hd))), ?_⟩
  intro d hi hq
  obtain ⟨k, hk, he⟩ := hi
  obtain ⟨hpp, hpn, hn0⟩ := Nat.mem_primeFactors.mp hp
  exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr
    ⟨⟨k, he⟩, (hpp.factorization_pos_of_dvd hn0 hpn).ne'⟩, ⟨⟨k, hk, he⟩, hq⟩⟩

end OMA.R_Erdos1052_erdos_1052_R1_H2_R4_H3_R2_H1_R1_H2_R1_H1_R1
