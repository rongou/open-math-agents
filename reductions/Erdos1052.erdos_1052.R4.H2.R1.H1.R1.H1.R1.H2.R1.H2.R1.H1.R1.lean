import OMAReductions.R_Erdos1052_erdos_1052_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1

namespace OMA.R_Erdos1052_erdos_1052_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ S : Finset ℕ,
    (∀ m ∈ S, ∃ q ∈ n.primeFactors, 5 ∣ q ^ 2 + 1 ∧ q ^ 2 + 1 ∣ 2 * n ∧
      m = (q ^ 2 + 1) / 5 ^ (q ^ 2 + 1).factorization 5) →
    (∀ x ∈ S, ∀ y ∈ S, x < y → x ∣ y) → S.card ≤ K

def H2 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ S : Finset ℕ,
    (∀ m ∈ S, ∃ q ∈ n.primeFactors, 5 ∣ q ^ 2 + 1 ∧ q ^ 2 + 1 ∣ 2 * n ∧
      m = (q ^ 2 + 1) / 5 ^ (q ^ 2 + 1).factorization 5) →
    (∀ x ∈ S, ∀ y ∈ S, x < y → ¬ x ∣ y) → S.card ≤ K

lemma count (S : Finset ℕ) (a b : ℕ)
    (hc : ∀ T ⊆ S, (∀ x ∈ T, ∀ y ∈ T, x < y → x ∣ y) → T.card ≤ a)
    (hi : ∀ T ⊆ S, (∀ x ∈ T, ∀ y ∈ T, x < y → ¬ x ∣ y) → T.card ≤ b) :
    S.card < 2 ^ (a + b) := by
  classical
  by_cases h : S.Nonempty
  · let m := S.min' h
    have hm : m ∈ S := S.min'_mem h
    have small : ∀ x ∈ S, m ≤ x := fun x hx => S.min'_le x hx
    have oneC := hc {m} (Finset.singleton_subset_iff.mpr hm) (by simp)
    have oneI := hi {m} (Finset.singleton_subset_iff.mpr hm) (by simp)
    simp only [Finset.card_singleton] at oneC oneI
    obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a ≠ 0)
    obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : b ≠ 0)
    let U := (S.erase m).filter fun x => m ∣ x
    let V := (S.erase m).filter fun x => ¬ m ∣ x
    have extBound (P : ℕ → ℕ → Prop) (k : ℕ)
        (bound : ∀ T ⊆ S, (∀ x ∈ T, ∀ y ∈ T, x < y → P x y) → T.card ≤ k + 1)
        (T : Finset ℕ) (ht : T ⊆ S.erase m) (htp : ∀ x ∈ T, P m x)
        (hp : ∀ x ∈ T, ∀ y ∈ T, x < y → P x y) : T.card ≤ k := by
      have sub := ht.trans (Finset.erase_subset m S)
      have hn : m ∉ T := fun hmT => Finset.notMem_erase m S (ht hmT)
      have hb := bound (insert m T) (Finset.insert_subset hm sub) (by
        intro x hx y hy hxy
        rcases Finset.mem_insert.mp hx with rfl | hx
        · rcases Finset.mem_insert.mp hy with rfl | hy
          · omega
          · exact htp _ hy
        · rcases Finset.mem_insert.mp hy with rfl | hy
          · have := small x (sub hx)
            omega
          · exact hp x hx y hy hxy)
      simpa [Finset.card_insert_of_notMem hn] using hb
    have us : U ⊆ S.erase m := Finset.filter_subset _ _
    have vs : V ⊆ S.erase m := Finset.filter_subset _ _
    have hu := count U a (b + 1)
      (fun T ht => extBound _ a hc T (ht.trans us) (fun x hx => (Finset.mem_filter.mp (ht hx)).2))
      (fun T ht => hi T (ht.trans (us.trans (Finset.erase_subset _ _))))
    have hv := count V (a + 1) b
      (fun T ht => hc T (ht.trans (vs.trans (Finset.erase_subset _ _))))
      (fun T ht => extBound _ b hi T (ht.trans vs) (fun x hx => (Finset.mem_filter.mp (ht hx)).2))
    have hs : U.card + V.card = (S.erase m).card := Finset.card_filter_add_card_filter_not ..
    rw [Finset.card_erase_of_mem hm] at hs
    rw [show a + 1 + b = a + (b + 1) by omega] at hv
    rw [show a + 1 + (b + 1) = a + (b + 1) + 1 by omega, pow_succ]
    omega
  · simp [Finset.not_nonempty_iff_eq_empty.mp h]
termination_by a + b

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
  classical
  rintro ⟨a, ha⟩ ⟨b, hb⟩
  refine ⟨2 ^ (a + b), fun n hn => ?_⟩
  apply Nat.le_of_lt
  apply count _ a b
  all_goals
    intro T ht
    first | apply ha n hn T | apply hb n hn T
    intro m hm
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp (ht hm)
    obtain ⟨hd, h5, q, hq, rfl⟩ := Finset.mem_filter.mp hd
    exact ⟨q, hq, h5, (Nat.mem_divisors.mp hd).1, rfl⟩

end OMA.R_Erdos1052_erdos_1052_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
