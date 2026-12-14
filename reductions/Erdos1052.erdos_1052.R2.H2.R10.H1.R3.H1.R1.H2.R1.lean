import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R10_H1_R3_H1_R1

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R10_H1_R3_H1_R1_H2_R1

-- The largest odd prime in the complement divides the outside coefficient.
def H1 : Prop :=
  ∀ (D : ℕ) (V : Finset ℕ), 0 < D →
    (∀ p ∈ V, p.Prime ∧ p ≠ 2) →
    (∏ p ∈ V,p) ∣ D*(∏ p ∈ V,(p+1)) →
    ∀ p ∈ V, p ≤ D

-- At the largest remaining odd prime the denominator valuation detects
-- membership exactly. Clearing its ratio gives the descending scan.
def H2 : Prop :=
  ∀ (N D B : ℕ) (F V : Finset ℕ), 0 < N → 0 < D →
    (∀ p ∈ V, p.Prime ∧ p ≠ 2 ∧ p ∉ F ∧ p ≤ B) →
    D*(∏ p ∈ V,(p+1)) = N*(∏ p ∈ V,p) →
    let r := (List.range (B+1)).reverse.foldl (fun (s : ℕ × ℕ) p =>
      if p.Prime ∧ p ∉ F ∧ s.1.factorization p < s.2.factorization p then
        (s.1*p,s.2*(p+1)) else s) (N,D)
    r.1 = r.2

-- The remaining arithmetic problem involves only the seed and a
-- deterministic valuation test, with no complementary prime set.
def H3 : Prop :=
  {a : ℕ | Odd a ∧ a.Prime ∧ 5 ≤ a ∧ ∃ U : Finset ℕ,
    (∀ p ∈ U, p.Prime ∧ p ∉ ({2,3,5,19,23,137,139,151,547,4831,9661} : Finset ℕ)) ∧
    (∀ p ∈ U, 2*a ∣ p-1) ∧ 2^a+1 = 3*(∏ p ∈ U,p) ∧
    let N := 2^(a+1)*1565001
    let D := 3*2^21*(∏ p ∈ U,(p+1))
    let B := D
    let F := U ∪ ({2,3,5,19,23,137,139,151,547,4831,9661} : Finset ℕ)
    let r := (List.range (B+1)).reverse.foldl (fun (s : ℕ × ℕ) p =>
      if p.Prime ∧ p ∉ F ∧ s.1.factorization p < s.2.factorization p then
        (s.1*p,s.2*(p+1)) else s) (N,D)
    r.1 = r.2}.Finite

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H2_R10_H1_R3_H1_R1.H2 := by
  intro bound scan fin
  apply fin.subset
  intro a hw
  obtain ⟨odd,pr,lo,U,V,dis,good,ord,seed,bal⟩ := hw
  let D := 3*2^21*(∏ p ∈ U,(p+1))
  have pos : 0 < D := by
    dsimp [D]
    exact Nat.mul_pos (by decide) (Finset.prod_pos fun p m => Nat.succ_pos p)
  have hv (p : ℕ) (m : p ∈ V) := good p (Finset.mem_union_right U m)
  have oddV (p : ℕ) (m : p ∈ V) : p.Prime ∧ p ≠ 2 := by
    refine ⟨(hv p m).1, ?_⟩
    rintro rfl
    exact (hv 2 m).2 (by decide)
  have cap := bound D V pos oddV (bal ▸ dvd_mul_left _ _)
  refine ⟨odd,pr,lo,U,(fun p m => good p (Finset.mem_union_left V m)),ord,seed,?_⟩
  apply scan _ D D _ V (by positivity) pos _ bal
  intro p m
  exact ⟨(oddV p m).1,(oddV p m).2,
    Finset.notMem_union.mpr ⟨fun u => Finset.disjoint_left.mp dis u m,(hv p m).2⟩,cap p m⟩

end OMA.R_Erdos1052_erdos_1052_R2_H2_R10_H1_R3_H1_R1_H2_R1
