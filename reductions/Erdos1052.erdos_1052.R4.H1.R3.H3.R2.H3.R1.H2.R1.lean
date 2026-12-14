import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R3_H3_R2_H3_R1

namespace OMA.R_Erdos1052_erdos_1052_R4_H1_R3_H3_R2_H3_R1_H2_R1

-- Count the distinct odd parts of m-1 represented by eligible prime pairs.
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ((n.divisors.filter (fun m => m.Prime ∧ m % 6 = 1 ∧ 7 ≤ m ∧ ¬ 5 ∣ m ∧
      (2*m-1).Prime ∧ n.factorization (2*m-1) = 1)).image
      (fun m => ((m-1) / 2^((m-1).factorization 2)))).card ≤ A

-- On one sequence d*2^k+1 count the starts of adjacent prime pairs.
def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ d : ℕ, 0 < d →
    ∀ s : Finset ℕ, (∀ k ∈ s,
      let m := 2^k*d+1
      m ∣ n ∧ m.Prime ∧ m % 6 = 1 ∧ 7 ≤ m ∧ ¬ 5 ∣ m ∧
      (2^(k+1)*d+1).Prime ∧ n.factorization (2^(k+1)*d+1) = 1) → s.card ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R4_H1_R3_H3_R2_H3_R1.H2 := by
  rintro ⟨A, hA⟩ ⟨B, hB⟩
  refine ⟨B*A, fun n hn => ?_⟩
  let S := n.divisors.filter (fun m => m.Prime ∧ m % 6 = 1 ∧ 7 ≤ m ∧ ¬ 5 ∣ m ∧
    (2*m-1).Prime ∧ n.factorization (2*m-1) = 1)
  let core := fun m : ℕ => ((m-1) / 2^((m-1).factorization 2))
  let exp := fun m : ℕ => (m-1).factorization 2
  apply le_trans (Finset.card_le_mul_card_image (f := core) S B ?_)
    (Nat.mul_le_mul_left B (hA n hn))
  intro d hd
  let T := S.filter (fun m => core m = d)
  have reconstruct (m : ℕ) (hm : m ∈ T) : 2^(exp m)*d+1 = m := by
    obtain ⟨hs, he⟩ := Finset.mem_filter.mp hm
    have hmin := (Finset.mem_filter.mp hs).2.2.2.1
    have h := Nat.ordProj_mul_ordCompl_eq_self (m-1) 2
    change 2^(exp m)*core m = m-1 at h
    rw [he] at h
    omega
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hd
  have hut : u ∈ T := Finset.mem_filter.mpr ⟨hu,rfl⟩
  have hpos : 0 < core u := by
    have h := reconstruct u hut
    have hmin := (Finset.mem_filter.mp hu).2.2.2.1
    by_contra! hz
    rw [Nat.eq_zero_of_le_zero hz, Nat.mul_zero] at h
    omega
  apply le_trans (Finset.card_le_card_of_injOn exp (fun m hm => Finset.mem_image_of_mem exp hm) ?_)
    (hB n hn (core u) hpos (T.image exp) ?_)
  · intro x hx y hy he
    rw [← reconstruct x hx, ← reconstruct y hy, he]
  · intro k hk
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hk
    obtain ⟨hdiv, hp, hmod, hmin, h5, hq, ha⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hm).1
    have hr := reconstruct m hm
    have hnext : 2^(exp m+1)*core u+1 = 2*m-1 := by
      rw [pow_succ, mul_right_comm (2^exp m) 2]
      omega
    dsimp only
    rw [hr, hnext]
    exact ⟨(Nat.mem_divisors.mp hdiv).1, hp, hmod, hmin, h5, hq, ha⟩

end OMA.R_Erdos1052_erdos_1052_R4_H1_R3_H3_R2_H3_R1_H2_R1
