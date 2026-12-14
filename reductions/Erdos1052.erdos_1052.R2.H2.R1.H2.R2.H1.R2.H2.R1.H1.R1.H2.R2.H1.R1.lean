import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H1_R2_H2_R1_H1_R1_H2_R2

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H1_R2_H2_R1_H1_R1_H2_R2_H1_R1

open scoped BigOperators

def H1 : Prop :=
  ∀ e : ℕ, 3 ≤ e →
    (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 3 → ¬ r ^ 2 ∣ 1 + 3 ^ e) →
    ∃ M2 : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * 3 ^ e
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → Odd a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p →
      ∃ C : Finset ℕ, C.card ≤ M2 ∧
        ∀ p ∈ S, ∀ r ∈ S, ¬ 3 ∣ p + 1 → ¬ 3 ∣ r + 1 →
          p < r → p ∣ r + 1 → p ∈ C ∨ r ∈ C

def H2 : Prop :=
  ∀ (S : Finset ℕ) (b u : ℕ),
    (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b ∧ p ≠ 2) →
    u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p →
    ∀ p ∈ S, ∀ r ∈ S, ∀ t ∈ S, p ∣ r + 1 → p ∣ t + 1 → r = t

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H1_R2_H2_R1_H1_R1_H2_R2.H1 := by
  classical
  intro hcover huniq e he hsq
  obtain ⟨K, hK⟩ := hcover e he hsq
  refine ⟨K + K, ?_⟩
  intro a S
  dsimp only
  intro ha ho hc hi hp hb
  obtain ⟨C, hC, hhit⟩ := hK a S ha ho hc hi hp hb
  have hu := huniq S _ _ (fun p h => ⟨(hp p h).1, (hp p h).2,
    by have := (Finset.mem_Icc.mp (hi h)).1; omega⟩) hb
  let f := fun p : ℕ => if h : ∃ r ∈ S, p ∣ r + 1 then h.choose else 0
  have hf (p r : ℕ) (hps : p ∈ S) (hrs : r ∈ S) (hd : p ∣ r + 1) : f p = r := by
    have h : ∃ t ∈ S, p ∣ t + 1 := ⟨r, hrs, hd⟩
    dsimp only [f]
    rw [dif_pos h]
    exact hu p hps _ h.choose_spec.1 r hrs h.choose_spec.2 hd
  calc
    _ ≤ (C ∪ C.image f).card := by
      apply Finset.card_le_card
      intro r hr
      obtain ⟨hrs, hrn, p, hps, hpn, hlt, hd⟩ := Finset.mem_filter.mp hr
      rcases hhit p hps r hrs hpn hrn hlt hd with hpc | hrc
      · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨p, hpc, hf p r hps hrs hd⟩)
      · exact Finset.mem_union_left _ hrc
    _ ≤ C.card + (C.image f).card := Finset.card_union_le _ _
    _ ≤ K + K := Nat.add_le_add hC (Finset.card_image_le.trans hC)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H1_R2_H2_R1_H1_R1_H2_R2_H1_R1
