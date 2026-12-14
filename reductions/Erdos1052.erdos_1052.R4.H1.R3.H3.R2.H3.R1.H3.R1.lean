import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R3_H3_R2_H3_R1

/-! A maximal matching of least-prime and cofactor pairs covers the qualifying divisors. -/

namespace OMA.R_Erdos1052_erdos_1052_R4_H1_R3_H3_R2_H3_R1_H3_R1

-- A matching of factor pairs uses each least prime and each cofactor at most once.
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ T : Finset ℕ,
    (∀ m ∈ T, m ∈ n.divisors ∧ ¬ m.Prime ∧ m % 6 = 1 ∧ 7 ≤ m ∧ ¬ 5 ∣ m ∧
      (2*m-1).Prime ∧ n.factorization (2*m-1) = 1) →
    (T : Set ℕ).Pairwise (fun x y => x.minFac ≠ y.minFac ∧
      x / x.minFac ≠ y / y.minFac) → T.card ≤ A

-- A fixed factor occurs in boundedly many pairs, in either position.
def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ d : ℕ,
    (n.divisors.filter (fun m => (m.minFac = d ∨ m / m.minFac = d) ∧
      ¬ m.Prime ∧ m % 6 = 1 ∧ 7 ≤ m ∧ ¬ 5 ∣ m ∧
      (2*m-1).Prime ∧ n.factorization (2*m-1) = 1)).card ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R4_H1_R3_H3_R2_H3_R1.H3 := by
  classical
  rintro ⟨A, hA⟩ ⟨B, hB⟩
  refine ⟨A * (B+B), fun n hn => ?_⟩
  let P := fun m : ℕ => ¬ m.Prime ∧ m % 6 = 1 ∧ 7 ≤ m ∧ ¬ 5 ∣ m ∧
    (2*m-1).Prime ∧ n.factorization (2*m-1) = 1
  let S := n.divisors.filter P
  let R := fun x y : ℕ => x.minFac ≠ y.minFac ∧ x / x.minFac ≠ y / y.minFac
  let family := S.powerset.filter (fun (T : Finset ℕ) => (T : Set ℕ).Pairwise R)
  have empty_mem : ∅ ∈ family := by simp [family]
  obtain ⟨T, hT, hmax⟩ := family.exists_max_image Finset.card ⟨_, empty_mem⟩
  obtain ⟨hsub, hmatch⟩ := Finset.mem_filter.mp hT
  have hTS := Finset.mem_powerset.mp hsub
  have hsize := hA n hn T (fun m hm => Finset.mem_filter.mp (hTS hm)) hmatch
  let F := fun d : ℕ => n.divisors.filter (fun m =>
    (m.minFac = d ∨ m / m.minFac = d) ∧ P m)
  let U := fun t : ℕ => F t.minFac ∪ F (t / t.minFac)
  have cover : S ⊆ T.biUnion U := by
    intro m hm
    by_contra hout
    have sep : ∀ t ∈ T, R m t := by
      intro t ht
      have miss : m ∉ U t := fun h => hout (Finset.mem_biUnion.mpr ⟨t, ht, h⟩)
      obtain ⟨hd, hp⟩ := Finset.mem_filter.mp hm
      exact ⟨fun e => miss (Finset.mem_union_left _ (Finset.mem_filter.mpr
        ⟨hd, Or.inl e, hp⟩)), fun e => miss (Finset.mem_union_right _ (Finset.mem_filter.mpr
        ⟨hd, Or.inr e, hp⟩))⟩
    have fresh : m ∉ T := fun h => (sep m h).1 rfl
    have larger : insert m T ∈ family := by
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_powerset.mpr (Finset.insert_subset hm hTS), ?_⟩
      intro x hx y hy hxy
      rcases Finset.mem_insert.mp hx with ex | hxt
      · subst x
        rcases Finset.mem_insert.mp hy with ey | hyt
        · exact (hxy ey.symm).elim
        · exact sep _ hyt
      · rcases Finset.mem_insert.mp hy with ey | hyt
        · subst y
          exact ⟨(sep _ hxt).1.symm, (sep _ hxt).2.symm⟩
        · exact hmatch hxt hyt hxy
    have h := hmax _ larger
    simp [fresh] at h
  calc
    S.card ≤ (T.biUnion U).card := Finset.card_le_card cover
    _ ≤ ∑ t ∈ T, (U t).card := Finset.card_biUnion_le
    _ ≤ ∑ _t ∈ T, (B+B) := Finset.sum_le_sum fun t _ =>
      (Finset.card_union_le _ _).trans (Nat.add_le_add (hB n hn _) (hB n hn _))
    _ = T.card * (B+B) := by simp
    _ ≤ A * (B+B) := Nat.mul_le_mul_right _ hsize

end OMA.R_Erdos1052_erdos_1052_R4_H1_R3_H3_R2_H3_R1_H3_R1
