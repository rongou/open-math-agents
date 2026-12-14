import OMAStatements.S_mo_49925

open OMA.S_mo_49925

namespace OMA.P_mo_49925

private lemma q0 (A B : Finset (Fin 6)) : shuffleSign A B ≠ 0 := by
  unfold shuffleSign
  split_ifs <;> norm_num

private lemma q1 {A B : Finset (Fin 6)}
    (h : ((A ×ˢ B).filter fun p => p.2 < p.1).card % 2 = 0) :
    shuffleSign A B = 1 := by
  unfold shuffleSign
  rw [if_pos h]

private lemma q2 (α₁ α₂ β : Form6) :
    wedge (α₁ + α₂) β = wedge α₁ β + wedge α₂ β := by
  funext S
  simp only [wedge, Pi.add_apply, add_mul, mul_add, Finset.sum_add_distrib]

private lemma q3 (α β₁ β₂ : Form6) :
    wedge α (β₁ + β₂) = wedge α β₁ + wedge α β₂ := by
  funext S
  simp only [wedge, Pi.add_apply, mul_add, Finset.sum_add_distrib]

private lemma q4 (A : Finset (Fin 6)) (β : Form6) (S : Finset (Fin 6)) :
    wedge (eBasis A) β S = if A ⊆ S then shuffleSign A (S \ A) * β (S \ A) else 0 := by
  unfold wedge
  by_cases hA : A ⊆ S
  · rw [if_pos hA]
    rw [Finset.sum_eq_single A]
    · simp [eBasis]
    · intro X _ hXA
      simp [eBasis, hXA]
    · intro hnot
      exact False.elim (hnot (Finset.mem_powerset.mpr hA))
  · rw [if_neg hA]
    apply Finset.sum_eq_zero
    intro X hX
    have hXA : X ≠ A := by
      intro h
      subst h
      exact hA (Finset.mem_powerset.mp hX)
    simp [eBasis, hXA]

private lemma q5 (α : Form6) (B S : Finset (Fin 6)) :
    wedge α (eBasis B) S = if B ⊆ S then shuffleSign (S \ B) B * α (S \ B) else 0 := by
  unfold wedge
  by_cases hB : B ⊆ S
  · rw [if_pos hB]
    rw [Finset.sum_eq_single (S \ B)]
    · have hss : S \ (S \ B) = B := Finset.sdiff_sdiff_eq_self hB
      simp [eBasis, hss]
    · intro X hX hXne
      have hXsub : X ⊆ S := Finset.mem_powerset.mp hX
      have hne : S \ X ≠ B := by
        intro hEq
        apply hXne
        rw [← hEq, Finset.sdiff_sdiff_eq_self hXsub]
      simp [eBasis, hne]
    · intro hnot
      exact False.elim (hnot (Finset.mem_powerset.mpr Finset.sdiff_subset))
  · rw [if_neg hB]
    apply Finset.sum_eq_zero
    intro X _
    have hne : S \ X ≠ B := by
      intro hEq
      apply hB
      rw [← hEq]
      exact Finset.sdiff_subset
    simp [eBasis, hne]

private lemma q6 (A B S : Finset (Fin 6)) :
    wedge (eBasis A) (eBasis B) S =
      if Disjoint A B ∧ A ∪ B = S then shuffleSign A B else 0 := by
  rw [q4]
  by_cases h : Disjoint A B ∧ A ∪ B = S
  · rcases h with ⟨hdisj, hunion⟩
    have hA : A ⊆ S := by rw [← hunion]; exact Finset.subset_union_left
    have hsdiff : S \ A = B := by
      rw [← hunion, Finset.union_sdiff_cancel_left hdisj]
    rw [if_pos hA, if_pos ⟨hdisj, hunion⟩, hsdiff]
    simp [eBasis]
  · rw [if_neg h]
    by_cases hA : A ⊆ S
    · rw [if_pos hA]
      have hne : S \ A ≠ B := by
        intro hEq
        apply h
        refine ⟨?_, ?_⟩
        · rw [← hEq]; exact Finset.disjoint_sdiff
        · rw [← hEq]; exact Finset.union_sdiff_of_subset hA
      simp [eBasis, hne]
    · rw [if_neg hA]

private lemma q7 {A B : Finset (Fin 6)}
    (h : ¬ Disjoint A B) : wedge (eBasis A) (eBasis B) = 0 := by
  funext S
  rw [q6]
  simp [h]

private lemma q8 (T S : Finset (Fin 6)) :
    dBasis T S =
      (if (4 : Fin 6) ∈ T then
        (if (T.filter fun j => j < 4).card % 2 = 0 then (1 : ℝ) else -1) *
          wedge (eBasis {0, 1}) (eBasis (T.erase 4)) S
      else 0) +
      (if (5 : Fin 6) ∈ T then
        (if (T.filter fun j => j < 5).card % 2 = 0 then (1 : ℝ) else -1) *
          wedge (eBasis {0, 2}) (eBasis (T.erase 5)) S
      else 0) := by
  unfold dBasis
  simp only [Pi.add_apply]
  congr 1 <;> split_ifs <;> simp

private lemma q9 (α β : Form6) : dNil (α + β) = dNil α + dNil β := by
  funext S
  simp only [dNil, Pi.add_apply, add_mul, Finset.sum_add_distrib]

private lemma q10 (α : Form6) : dNil (-α) = -dNil α := by
  funext S
  simp only [dNil, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]

private lemma q11 (T : Finset (Fin 6)) : dNil (eBasis T) = dBasis T := by
  funext S
  unfold dNil
  rw [Finset.sum_eq_single T]
  · simp [eBasis]
  · intro X _ hXT
    simp [eBasis, hXT]
  · intro hnot
    exact False.elim (hnot (Finset.mem_univ T))

private lemma q12 {U : Finset (Fin 6)} (h0 : (0 : Fin 6) ∈ U) :
    dBasis U = 0 := by
  unfold dBasis
  have h1 : ¬ Disjoint ({0, 1} : Finset (Fin 6)) (U.erase 4) := by
    rw [Finset.not_disjoint_iff]
    refine ⟨0, by decide, Finset.mem_erase.mpr ⟨by decide, h0⟩⟩
  have h2 : ¬ Disjoint ({0, 2} : Finset (Fin 6)) (U.erase 5) := by
    rw [Finset.not_disjoint_iff]
    refine ⟨0, by decide, Finset.mem_erase.mpr ⟨by decide, h0⟩⟩
  rw [q7 h1, q7 h2]
  simp

private lemma q13 (T S : Finset (Fin 6)) (h0 : (0 : Fin 6) ∉ S) :
    dBasis T S = 0 := by
  rw [q8]
  have h1 : wedge (eBasis ({0, 1} : Finset (Fin 6))) (eBasis (T.erase 4)) S = 0 := by
    rw [q6]
    split_ifs with h
    · exfalso
      apply h0
      rw [← h.2]
      exact Finset.mem_union_left _ (by decide)
    · rfl
  have h2 : wedge (eBasis ({0, 2} : Finset (Fin 6))) (eBasis (T.erase 5)) S = 0 := by
    rw [q6]
    split_ifs with h
    · exfalso
      apply h0
      rw [← h.2]
      exact Finset.mem_union_left _ (by decide)
    · rfl
  rw [h1, h2]
  simp

private lemma q14 (T : Finset (Fin 6)) : dNil (dBasis T) = 0 := by
  funext S
  unfold dNil
  apply Finset.sum_eq_zero
  intro U _
  by_cases h0 : (0 : Fin 6) ∈ U
  · rw [q12 h0]
    simp
  · rw [q13 T U h0]
    simp

private lemma q15 (α : Form6) : dNil (dNil α) = 0 := by
  funext S
  calc
    dNil (dNil α) S
        = ∑ U : Finset (Fin 6), (∑ T : Finset (Fin 6), α T * dBasis T U) * dBasis U S := rfl
    _ = ∑ U : Finset (Fin 6), ∑ T : Finset (Fin 6), α T * (dBasis T U * dBasis U S) := by
          refine Finset.sum_congr rfl ?_
          intro U _
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl ?_
          intro T _
          ring
    _ = ∑ T : Finset (Fin 6), ∑ U : Finset (Fin 6), α T * (dBasis T U * dBasis U S) :=
          Finset.sum_comm
    _ = ∑ T : Finset (Fin 6), α T * dNil (dBasis T) S := by
          refine Finset.sum_congr rfl ?_
          intro T _
          rw [← Finset.mul_sum]
          rfl
    _ = 0 := by
          simp [q14]

private lemma q16 (T : Finset (Fin 6)) : dBasis T Finset.univ = 0 := by
  rw [q8]
  have h1 : wedge (eBasis ({0, 1} : Finset (Fin 6))) (eBasis (T.erase 4)) Finset.univ = 0 := by
    rw [q6]
    split_ifs with h
    · exfalso
      have h4 : (4 : Fin 6) ∈ ({0, 1} : Finset (Fin 6)) ∪ T.erase 4 := by
        rw [h.2]
        exact Finset.mem_univ 4
      rcases Finset.mem_union.mp h4 with h4' | h4'
      · exact absurd h4' (by decide)
      · exact (Finset.mem_erase.mp h4').1 rfl
    · rfl
  have h2 : wedge (eBasis ({0, 2} : Finset (Fin 6))) (eBasis (T.erase 5)) Finset.univ = 0 := by
    rw [q6]
    split_ifs with h
    · exfalso
      have h5 : (5 : Fin 6) ∈ ({0, 2} : Finset (Fin 6)) ∪ T.erase 5 := by
        rw [h.2]
        exact Finset.mem_univ 5
      rcases Finset.mem_union.mp h5 with h5' | h5'
      · exact absurd h5' (by decide)
      · exact (Finset.mem_erase.mp h5').1 rfl
    · rfl
  rw [h1, h2]
  simp

private lemma q17 (γ : Form6) : dNil γ Finset.univ = 0 := by
  unfold dNil
  simp [q16]

private lemma q18 (α β : Form6) :
    wedge (wedge α β) omegaTorus Finset.univ =
      wedge α β {2, 3, 4, 5} + wedge α β {0, 1, 4, 5} + wedge α β {0, 1, 2, 3} := by
  unfold omegaTorus
  rw [q3, q3]
  simp only [Pi.add_apply, q5]
  have hs1 : ({0, 1} : Finset (Fin 6)) ⊆ Finset.univ := Finset.subset_univ _
  have hs2 : ({2, 3} : Finset (Fin 6)) ⊆ Finset.univ := Finset.subset_univ _
  have hs3 : ({4, 5} : Finset (Fin 6)) ⊆ Finset.univ := Finset.subset_univ _
  have hd1 : (Finset.univ : Finset (Fin 6)) \ {0, 1} = {2, 3, 4, 5} := by decide
  have hd2 : (Finset.univ : Finset (Fin 6)) \ {2, 3} = {0, 1, 4, 5} := by decide
  have hd3 : (Finset.univ : Finset (Fin 6)) \ {4, 5} = {0, 1, 2, 3} := by decide
  have hg1 : shuffleSign ({2, 3, 4, 5} : Finset (Fin 6)) {0, 1} = 1 :=
    q1 (by decide)
  have hg2 : shuffleSign ({0, 1, 4, 5} : Finset (Fin 6)) {2, 3} = 1 :=
    q1 (by decide)
  have hg3 : shuffleSign ({0, 1, 2, 3} : Finset (Fin 6)) {4, 5} = 1 :=
    q1 (by decide)
  rw [if_pos hs1, if_pos hs2, if_pos hs3, hd1, hd2, hd3, hg1, hg2, hg3]
  ring

private lemma q19 (β : Form6) (S : Finset (Fin 6)) :
    wedge omegaTorus β S =
      (if ({0, 1} : Finset (Fin 6)) ⊆ S then
        shuffleSign {0, 1} (S \ {0, 1}) * β (S \ {0, 1}) else 0) +
      (if ({2, 3} : Finset (Fin 6)) ⊆ S then
        shuffleSign {2, 3} (S \ {2, 3}) * β (S \ {2, 3}) else 0) +
      (if ({4, 5} : Finset (Fin 6)) ⊆ S then
        shuffleSign {4, 5} (S \ {4, 5}) * β (S \ {4, 5}) else 0) := by
  unfold omegaTorus
  rw [q2, q2]
  simp only [Pi.add_apply, q4]

private lemma q20 : omegaTorus {0, 1} = 1 := by
  unfold omegaTorus eBasis
  simp only [Pi.add_apply]
  have h1 : ({0, 1} : Finset (Fin 6)) ≠ {2, 3} := by decide
  have h2 : ({0, 1} : Finset (Fin 6)) ≠ {4, 5} := by decide
  simp [h1, h2]

private lemma q21 : omegaTorus {2, 3} = 1 := by
  unfold omegaTorus eBasis
  simp only [Pi.add_apply]
  have h1 : ({2, 3} : Finset (Fin 6)) ≠ {0, 1} := by decide
  have h2 : ({2, 3} : Finset (Fin 6)) ≠ {4, 5} := by decide
  simp [h1, h2]

private lemma q22 : omegaTorus {4, 5} = 1 := by
  unfold omegaTorus eBasis
  simp only [Pi.add_apply]
  have h1 : ({4, 5} : Finset (Fin 6)) ≠ {0, 1} := by decide
  have h2 : ({4, 5} : Finset (Fin 6)) ≠ {2, 3} := by decide
  simp [h1, h2]

private lemma q23 :
    wedge (wedge omegaTorus omegaTorus) omegaTorus Finset.univ ≠ 0 := by
  rw [q18]
  have h1 : wedge omegaTorus omegaTorus {2, 3, 4, 5} = 2 := by
    rw [q19]
    have hn : ¬ ({0, 1} : Finset (Fin 6)) ⊆ {2, 3, 4, 5} := by decide
    have hy1 : ({2, 3} : Finset (Fin 6)) ⊆ {2, 3, 4, 5} := by decide
    have hy2 : ({4, 5} : Finset (Fin 6)) ⊆ {2, 3, 4, 5} := by decide
    have hd1 : ({2, 3, 4, 5} : Finset (Fin 6)) \ {2, 3} = {4, 5} := by decide
    have hd2 : ({2, 3, 4, 5} : Finset (Fin 6)) \ {4, 5} = {2, 3} := by decide
    have hs1 : shuffleSign ({2, 3} : Finset (Fin 6)) {4, 5} = 1 :=
      q1 (by decide)
    have hs2 : shuffleSign ({4, 5} : Finset (Fin 6)) {2, 3} = 1 :=
      q1 (by decide)
    rw [if_neg hn, if_pos hy1, if_pos hy2, hd1, hd2, hs1, hs2,
      q22, q21]
    norm_num
  have h2 : wedge omegaTorus omegaTorus {0, 1, 4, 5} = 2 := by
    rw [q19]
    have hy1 : ({0, 1} : Finset (Fin 6)) ⊆ {0, 1, 4, 5} := by decide
    have hn : ¬ ({2, 3} : Finset (Fin 6)) ⊆ {0, 1, 4, 5} := by decide
    have hy2 : ({4, 5} : Finset (Fin 6)) ⊆ {0, 1, 4, 5} := by decide
    have hd1 : ({0, 1, 4, 5} : Finset (Fin 6)) \ {0, 1} = {4, 5} := by decide
    have hd2 : ({0, 1, 4, 5} : Finset (Fin 6)) \ {4, 5} = {0, 1} := by decide
    have hs1 : shuffleSign ({0, 1} : Finset (Fin 6)) {4, 5} = 1 :=
      q1 (by decide)
    have hs2 : shuffleSign ({4, 5} : Finset (Fin 6)) {0, 1} = 1 :=
      q1 (by decide)
    rw [if_pos hy1, if_neg hn, if_pos hy2, hd1, hd2, hs1, hs2,
      q22, q20]
    norm_num
  have h3 : wedge omegaTorus omegaTorus {0, 1, 2, 3} = 2 := by
    rw [q19]
    have hy1 : ({0, 1} : Finset (Fin 6)) ⊆ {0, 1, 2, 3} := by decide
    have hy2 : ({2, 3} : Finset (Fin 6)) ⊆ {0, 1, 2, 3} := by decide
    have hn : ¬ ({4, 5} : Finset (Fin 6)) ⊆ {0, 1, 2, 3} := by decide
    have hd1 : ({0, 1, 2, 3} : Finset (Fin 6)) \ {0, 1} = {2, 3} := by decide
    have hd2 : ({0, 1, 2, 3} : Finset (Fin 6)) \ {2, 3} = {0, 1} := by decide
    have hs1 : shuffleSign ({0, 1} : Finset (Fin 6)) {2, 3} = 1 :=
      q1 (by decide)
    have hs2 : shuffleSign ({2, 3} : Finset (Fin 6)) {0, 1} = 1 :=
      q1 (by decide)
    rw [if_pos hy1, if_pos hy2, if_neg hn, hd1, hd2, hs1, hs2,
      q21, q20]
    norm_num
  rw [h1, h2, h3]
  norm_num

private lemma q24 {S : Finset (Fin 6)} {k : ℕ} (hk : S.card = k) :
    isDeg k (eBasis S) := by
  intro T hT
  simp only [eBasis]
  split_ifs with h
  · subst h
    exact False.elim (hT hk)
  · rfl

private lemma q25 (a b : Fin 6) :
    ({a, b} : Finset (Fin 6)) ⊆ {2, 3, 4, 5} ∨
    ({a, b} : Finset (Fin 6)) ⊆ {0, 1, 4, 5} ∨
    ({a, b} : Finset (Fin 6)) ⊆ {0, 1, 2, 3} := by
  fin_cases a <;> fin_cases b <;> decide

private lemma q26 (α : Form6) (hdeg : isDeg 2 α)
    (hHR : ∀ β : Form6, isDeg 2 β → wedge (wedge α β) omegaTorus Finset.univ = 0) :
    α = 0 := by
  have heq01 : α {2, 3} + α {4, 5} = 0 := by
    have h := hHR (eBasis {0, 1}) (q24 (by decide))
    rw [q18] at h
    simp only [q5] at h
    have hn1 : ¬ ({0, 1} : Finset (Fin 6)) ⊆ {2, 3, 4, 5} := by decide
    have hy2 : ({0, 1} : Finset (Fin 6)) ⊆ {0, 1, 4, 5} := by decide
    have hy3 : ({0, 1} : Finset (Fin 6)) ⊆ {0, 1, 2, 3} := by decide
    have hd2 : ({0, 1, 4, 5} : Finset (Fin 6)) \ {0, 1} = {4, 5} := by decide
    have hd3 : ({0, 1, 2, 3} : Finset (Fin 6)) \ {0, 1} = {2, 3} := by decide
    have hs2 : shuffleSign ({4, 5} : Finset (Fin 6)) {0, 1} = 1 :=
      q1 (by decide)
    have hs3 : shuffleSign ({2, 3} : Finset (Fin 6)) {0, 1} = 1 :=
      q1 (by decide)
    rw [if_neg hn1, if_pos hy2, if_pos hy3, hd2, hd3, hs2, hs3] at h
    linarith
  have heq23 : α {0, 1} + α {4, 5} = 0 := by
    have h := hHR (eBasis {2, 3}) (q24 (by decide))
    rw [q18] at h
    simp only [q5] at h
    have hy1 : ({2, 3} : Finset (Fin 6)) ⊆ {2, 3, 4, 5} := by decide
    have hn2 : ¬ ({2, 3} : Finset (Fin 6)) ⊆ {0, 1, 4, 5} := by decide
    have hy3 : ({2, 3} : Finset (Fin 6)) ⊆ {0, 1, 2, 3} := by decide
    have hd1 : ({2, 3, 4, 5} : Finset (Fin 6)) \ {2, 3} = {4, 5} := by decide
    have hd3 : ({0, 1, 2, 3} : Finset (Fin 6)) \ {2, 3} = {0, 1} := by decide
    have hs1 : shuffleSign ({4, 5} : Finset (Fin 6)) {2, 3} = 1 :=
      q1 (by decide)
    have hs3 : shuffleSign ({0, 1} : Finset (Fin 6)) {2, 3} = 1 :=
      q1 (by decide)
    rw [if_pos hy1, if_neg hn2, if_pos hy3, hd1, hd3, hs1, hs3] at h
    linarith
  have heq45 : α {0, 1} + α {2, 3} = 0 := by
    have h := hHR (eBasis {4, 5}) (q24 (by decide))
    rw [q18] at h
    simp only [q5] at h
    have hy1 : ({4, 5} : Finset (Fin 6)) ⊆ {2, 3, 4, 5} := by decide
    have hy2 : ({4, 5} : Finset (Fin 6)) ⊆ {0, 1, 4, 5} := by decide
    have hn3 : ¬ ({4, 5} : Finset (Fin 6)) ⊆ {0, 1, 2, 3} := by decide
    have hd1 : ({2, 3, 4, 5} : Finset (Fin 6)) \ {4, 5} = {2, 3} := by decide
    have hd2 : ({0, 1, 4, 5} : Finset (Fin 6)) \ {4, 5} = {0, 1} := by decide
    have hs1 : shuffleSign ({2, 3} : Finset (Fin 6)) {4, 5} = 1 :=
      q1 (by decide)
    have hs2 : shuffleSign ({0, 1} : Finset (Fin 6)) {4, 5} = 1 :=
      q1 (by decide)
    rw [if_pos hy1, if_pos hy2, if_neg hn3, hd1, hd2, hs1, hs2] at h
    linarith
  have hα01 : α {0, 1} = 0 := by linarith
  have hα23 : α {2, 3} = 0 := by linarith
  have hα45 : α {4, 5} = 0 := by linarith
  have hoff : ∀ S Q : Finset (Fin 6),
      Q.card = 2 →
      ((Q ⊆ {2, 3, 4, 5} ∧ ({2, 3, 4, 5} : Finset (Fin 6)) \ Q = S ∧
        ¬ Q ⊆ {0, 1, 4, 5} ∧ ¬ Q ⊆ {0, 1, 2, 3}) ∨
       (¬ Q ⊆ {2, 3, 4, 5} ∧ Q ⊆ {0, 1, 4, 5} ∧ ({0, 1, 4, 5} : Finset (Fin 6)) \ Q = S ∧
        ¬ Q ⊆ {0, 1, 2, 3}) ∨
       (¬ Q ⊆ {2, 3, 4, 5} ∧ ¬ Q ⊆ {0, 1, 4, 5} ∧ Q ⊆ {0, 1, 2, 3} ∧
        ({0, 1, 2, 3} : Finset (Fin 6)) \ Q = S)) →
      α S = 0 := by
    intro S Q hQ hcases
    have h := hHR (eBasis Q) (q24 hQ)
    rw [q18] at h
    simp only [q5] at h
    rcases hcases with ⟨h1, hs, h2, h3⟩ | ⟨h1, h2, hs, h3⟩ | ⟨h1, h2, h3, hs⟩
    · rw [if_pos h1, if_neg h2, if_neg h3, hs] at h
      have hmul : shuffleSign S Q * α S = 0 := by linarith
      exact (mul_eq_zero.mp hmul).resolve_left (q0 S Q)
    · rw [if_neg h1, if_pos h2, if_neg h3, hs] at h
      have hmul : shuffleSign S Q * α S = 0 := by linarith
      exact (mul_eq_zero.mp hmul).resolve_left (q0 S Q)
    · rw [if_neg h1, if_neg h2, if_pos h3, hs] at h
      have hmul : shuffleSign S Q * α S = 0 := by linarith
      exact (mul_eq_zero.mp hmul).resolve_left (q0 S Q)
  funext S
  by_cases hcard : S.card = 2
  · by_cases h1 : S = {0, 1}
    · rw [h1]; exact hα01
    by_cases h2 : S = {2, 3}
    · rw [h2]; exact hα23
    by_cases h3 : S = {4, 5}
    · rw [h3]; exact hα45
    have hsub : S ⊆ {2, 3, 4, 5} ∨ S ⊆ {0, 1, 4, 5} ∨ S ⊆ {0, 1, 2, 3} := by
      rcases Finset.card_eq_two.mp hcard with ⟨a, b, _, rfl⟩
      exact q25 a b
    rcases hsub with hs | hs | hs
    · refine hoff S ({2, 3, 4, 5} \ S) ?_ (Or.inl ⟨Finset.sdiff_subset,
        Finset.sdiff_sdiff_eq_self hs, ?_, ?_⟩)
      · rw [Finset.card_sdiff_of_subset hs, hcard]; decide
      · intro hsub'
        have hle : ({2, 3, 4, 5} : Finset (Fin 6)) \ S ⊆ {4, 5} := by
          intro x hx
          have hx1 := Finset.sdiff_subset hx
          have hx2 := hsub' hx
          clear hx
          revert x hx1 hx2
          decide
        have hcardQ : (({2, 3, 4, 5} : Finset (Fin 6)) \ S).card = 2 := by
          rw [Finset.card_sdiff_of_subset hs, hcard]; decide
        have hEqQ : ({2, 3, 4, 5} : Finset (Fin 6)) \ S = {4, 5} :=
          Finset.eq_of_subset_of_card_le hle (by rw [hcardQ]; decide)
        apply h2
        rw [← Finset.sdiff_sdiff_eq_self hs, hEqQ]
        decide
      · intro hsub'
        have hle : ({2, 3, 4, 5} : Finset (Fin 6)) \ S ⊆ {2, 3} := by
          intro x hx
          have hx1 := Finset.sdiff_subset hx
          have hx2 := hsub' hx
          clear hx
          revert x hx1 hx2
          decide
        have hcardQ : (({2, 3, 4, 5} : Finset (Fin 6)) \ S).card = 2 := by
          rw [Finset.card_sdiff_of_subset hs, hcard]; decide
        have hEqQ : ({2, 3, 4, 5} : Finset (Fin 6)) \ S = {2, 3} :=
          Finset.eq_of_subset_of_card_le hle (by rw [hcardQ]; decide)
        apply h3
        rw [← Finset.sdiff_sdiff_eq_self hs, hEqQ]
        decide
    · refine hoff S ({0, 1, 4, 5} \ S) ?_ (Or.inr (Or.inl ⟨?_, Finset.sdiff_subset,
        Finset.sdiff_sdiff_eq_self hs, ?_⟩))
      · rw [Finset.card_sdiff_of_subset hs, hcard]; decide
      · intro hsub'
        have hle : ({0, 1, 4, 5} : Finset (Fin 6)) \ S ⊆ {4, 5} := by
          intro x hx
          have hx1 := Finset.sdiff_subset hx
          have hx2 := hsub' hx
          clear hx
          revert x hx1 hx2
          decide
        have hcardQ : (({0, 1, 4, 5} : Finset (Fin 6)) \ S).card = 2 := by
          rw [Finset.card_sdiff_of_subset hs, hcard]; decide
        have hEqQ : ({0, 1, 4, 5} : Finset (Fin 6)) \ S = {4, 5} :=
          Finset.eq_of_subset_of_card_le hle (by rw [hcardQ]; decide)
        apply h1
        rw [← Finset.sdiff_sdiff_eq_self hs, hEqQ]
        decide
      · intro hsub'
        have hle : ({0, 1, 4, 5} : Finset (Fin 6)) \ S ⊆ {0, 1} := by
          intro x hx
          have hx1 := Finset.sdiff_subset hx
          have hx2 := hsub' hx
          clear hx
          revert x hx1 hx2
          decide
        have hcardQ : (({0, 1, 4, 5} : Finset (Fin 6)) \ S).card = 2 := by
          rw [Finset.card_sdiff_of_subset hs, hcard]; decide
        have hEqQ : ({0, 1, 4, 5} : Finset (Fin 6)) \ S = {0, 1} :=
          Finset.eq_of_subset_of_card_le hle (by rw [hcardQ]; decide)
        apply h3
        rw [← Finset.sdiff_sdiff_eq_self hs, hEqQ]
        decide
    · refine hoff S ({0, 1, 2, 3} \ S) ?_ (Or.inr (Or.inr ⟨?_, ?_, Finset.sdiff_subset,
        Finset.sdiff_sdiff_eq_self hs⟩))
      · rw [Finset.card_sdiff_of_subset hs, hcard]; decide
      · intro hsub'
        have hle : ({0, 1, 2, 3} : Finset (Fin 6)) \ S ⊆ {2, 3} := by
          intro x hx
          have hx1 := Finset.sdiff_subset hx
          have hx2 := hsub' hx
          clear hx
          revert x hx1 hx2
          decide
        have hcardQ : (({0, 1, 2, 3} : Finset (Fin 6)) \ S).card = 2 := by
          rw [Finset.card_sdiff_of_subset hs, hcard]; decide
        have hEqQ : ({0, 1, 2, 3} : Finset (Fin 6)) \ S = {2, 3} :=
          Finset.eq_of_subset_of_card_le hle (by rw [hcardQ]; decide)
        apply h1
        rw [← Finset.sdiff_sdiff_eq_self hs, hEqQ]
        decide
      · intro hsub'
        have hle : ({0, 1, 2, 3} : Finset (Fin 6)) \ S ⊆ {0, 1} := by
          intro x hx
          have hx1 := Finset.sdiff_subset hx
          have hx2 := hsub' hx
          clear hx
          revert x hx1 hx2
          decide
        have hcardQ : (({0, 1, 2, 3} : Finset (Fin 6)) \ S).card = 2 := by
          rw [Finset.card_sdiff_of_subset hs, hcard]; decide
        have hEqQ : ({0, 1, 2, 3} : Finset (Fin 6)) \ S = {0, 1} :=
          Finset.eq_of_subset_of_card_le hle (by rw [hcardQ]; decide)
        apply h2
        rw [← Finset.sdiff_sdiff_eq_self hs, hEqQ]
        decide
  · exact hdeg S hcard

private lemma q27 : dNil omegaNil = 0 := by
  unfold omegaNil
  rw [q9, q9, q11, q11, q11]
  have h1 : dBasis ({0, 5} : Finset (Fin 6)) = 0 := q12 (by decide)
  have h2 : dBasis ({1, 4} : Finset (Fin 6)) = 0 := by
    unfold dBasis
    have hnd : ¬ Disjoint ({0, 1} : Finset (Fin 6)) (({1, 4} : Finset (Fin 6)).erase 4) := by
      decide
    rw [q7 hnd]
    have h5 : (5 : Fin 6) ∉ ({1, 4} : Finset (Fin 6)) := by decide
    simp [h5]
  have h3 : dBasis ({2, 3} : Finset (Fin 6)) = 0 := by
    unfold dBasis
    have h4 : (4 : Fin 6) ∉ ({2, 3} : Finset (Fin 6)) := by decide
    have h5 : (5 : Fin 6) ∉ ({2, 3} : Finset (Fin 6)) := by decide
    simp [h4, h5]
  rw [h1, h2, h3]
  simp

private lemma q28 (α β : Form6) :
    wedge (wedge α β) omegaNil Finset.univ =
      shuffleSign {1, 2, 3, 4} {0, 5} * wedge α β {1, 2, 3, 4} +
      shuffleSign {0, 2, 3, 5} {1, 4} * wedge α β {0, 2, 3, 5} +
      shuffleSign {0, 1, 4, 5} {2, 3} * wedge α β {0, 1, 4, 5} := by
  unfold omegaNil
  rw [q3, q3]
  simp only [Pi.add_apply, q5]
  have hs1 : ({0, 5} : Finset (Fin 6)) ⊆ Finset.univ := Finset.subset_univ _
  have hs2 : ({1, 4} : Finset (Fin 6)) ⊆ Finset.univ := Finset.subset_univ _
  have hs3 : ({2, 3} : Finset (Fin 6)) ⊆ Finset.univ := Finset.subset_univ _
  have hd1 : (Finset.univ : Finset (Fin 6)) \ {0, 5} = {1, 2, 3, 4} := by decide
  have hd2 : (Finset.univ : Finset (Fin 6)) \ {1, 4} = {0, 2, 3, 5} := by decide
  have hd3 : (Finset.univ : Finset (Fin 6)) \ {2, 3} = {0, 1, 4, 5} := by decide
  rw [if_pos hs1, if_pos hs2, if_pos hs3, hd1, hd2, hd3]

private lemma q29 (β : Form6) (S : Finset (Fin 6)) :
    wedge omegaNil β S =
      (if ({0, 5} : Finset (Fin 6)) ⊆ S then
        shuffleSign {0, 5} (S \ {0, 5}) * β (S \ {0, 5}) else 0) +
      (if ({1, 4} : Finset (Fin 6)) ⊆ S then
        shuffleSign {1, 4} (S \ {1, 4}) * β (S \ {1, 4}) else 0) +
      (if ({2, 3} : Finset (Fin 6)) ⊆ S then
        shuffleSign {2, 3} (S \ {2, 3}) * β (S \ {2, 3}) else 0) := by
  unfold omegaNil
  rw [q2, q2]
  simp only [Pi.add_apply, q4]

private lemma q30 : omegaNil {0, 5} = 1 := by
  unfold omegaNil eBasis
  simp only [Pi.add_apply]
  have h1 : ({0, 5} : Finset (Fin 6)) ≠ {1, 4} := by decide
  have h2 : ({0, 5} : Finset (Fin 6)) ≠ {2, 3} := by decide
  simp [h1, h2]

private lemma q31 : omegaNil {1, 4} = 1 := by
  unfold omegaNil eBasis
  simp only [Pi.add_apply]
  have h1 : ({1, 4} : Finset (Fin 6)) ≠ {0, 5} := by decide
  have h2 : ({1, 4} : Finset (Fin 6)) ≠ {2, 3} := by decide
  simp [h1, h2]

private lemma q32 : omegaNil {2, 3} = 1 := by
  unfold omegaNil eBasis
  simp only [Pi.add_apply]
  have h1 : ({2, 3} : Finset (Fin 6)) ≠ {0, 5} := by decide
  have h2 : ({2, 3} : Finset (Fin 6)) ≠ {1, 4} := by decide
  simp [h1, h2]

private lemma q33 :
    wedge (wedge omegaNil omegaNil) omegaNil Finset.univ ≠ 0 := by
  rw [q28]
  have h1 : wedge omegaNil omegaNil {1, 2, 3, 4} = 2 := by
    rw [q29]
    have hn : ¬ ({0, 5} : Finset (Fin 6)) ⊆ {1, 2, 3, 4} := by decide
    have hy1 : ({1, 4} : Finset (Fin 6)) ⊆ {1, 2, 3, 4} := by decide
    have hy2 : ({2, 3} : Finset (Fin 6)) ⊆ {1, 2, 3, 4} := by decide
    have hd1 : ({1, 2, 3, 4} : Finset (Fin 6)) \ {1, 4} = {2, 3} := by decide
    have hd2 : ({1, 2, 3, 4} : Finset (Fin 6)) \ {2, 3} = {1, 4} := by decide
    have hs1 : shuffleSign ({1, 4} : Finset (Fin 6)) {2, 3} = 1 :=
      q1 (by decide)
    have hs2 : shuffleSign ({2, 3} : Finset (Fin 6)) {1, 4} = 1 :=
      q1 (by decide)
    rw [if_neg hn, if_pos hy1, if_pos hy2, hd1, hd2, hs1, hs2,
      q32, q31]
    norm_num
  have h2 : wedge omegaNil omegaNil {0, 2, 3, 5} = 2 := by
    rw [q29]
    have hy1 : ({0, 5} : Finset (Fin 6)) ⊆ {0, 2, 3, 5} := by decide
    have hn : ¬ ({1, 4} : Finset (Fin 6)) ⊆ {0, 2, 3, 5} := by decide
    have hy2 : ({2, 3} : Finset (Fin 6)) ⊆ {0, 2, 3, 5} := by decide
    have hd1 : ({0, 2, 3, 5} : Finset (Fin 6)) \ {0, 5} = {2, 3} := by decide
    have hd2 : ({0, 2, 3, 5} : Finset (Fin 6)) \ {2, 3} = {0, 5} := by decide
    have hs1 : shuffleSign ({0, 5} : Finset (Fin 6)) {2, 3} = 1 :=
      q1 (by decide)
    have hs2 : shuffleSign ({2, 3} : Finset (Fin 6)) {0, 5} = 1 :=
      q1 (by decide)
    rw [if_pos hy1, if_neg hn, if_pos hy2, hd1, hd2, hs1, hs2,
      q32, q30]
    norm_num
  have h3 : wedge omegaNil omegaNil {0, 1, 4, 5} = 2 := by
    rw [q29]
    have hy1 : ({0, 5} : Finset (Fin 6)) ⊆ {0, 1, 4, 5} := by decide
    have hy2 : ({1, 4} : Finset (Fin 6)) ⊆ {0, 1, 4, 5} := by decide
    have hn : ¬ ({2, 3} : Finset (Fin 6)) ⊆ {0, 1, 4, 5} := by decide
    have hd1 : ({0, 1, 4, 5} : Finset (Fin 6)) \ {0, 5} = {1, 4} := by decide
    have hd2 : ({0, 1, 4, 5} : Finset (Fin 6)) \ {1, 4} = {0, 5} := by decide
    have hs1 : shuffleSign ({0, 5} : Finset (Fin 6)) {1, 4} = 1 :=
      q1 (by decide)
    have hs2 : shuffleSign ({1, 4} : Finset (Fin 6)) {0, 5} = 1 :=
      q1 (by decide)
    rw [if_pos hy1, if_pos hy2, if_neg hn, hd1, hd2, hs1, hs2,
      q31, q30]
    norm_num
  have hg1 : shuffleSign ({1, 2, 3, 4} : Finset (Fin 6)) {0, 5} = 1 :=
    q1 (by decide)
  have hg2 : shuffleSign ({0, 2, 3, 5} : Finset (Fin 6)) {1, 4} = 1 :=
    q1 (by decide)
  have hg3 : shuffleSign ({0, 1, 4, 5} : Finset (Fin 6)) {2, 3} = 1 :=
    q1 (by decide)
  rw [h1, h2, h3, hg1, hg2, hg3]
  norm_num

private lemma q34 : dNil (eBasis {1, 2}) = 0 := by
  rw [q11]
  unfold dBasis
  have h4 : (4 : Fin 6) ∉ ({1, 2} : Finset (Fin 6)) := by decide
  have h5 : (5 : Fin 6) ∉ ({1, 2} : Finset (Fin 6)) := by decide
  simp [h4, h5]

private lemma q35 (γ : Form6) : dNil γ ≠ eBasis {1, 2} := by
  intro h
  have hval := congr_fun h {1, 2}
  have h0 : dNil γ {1, 2} = 0 := by
    unfold dNil
    apply Finset.sum_eq_zero
    intro T _
    rw [q13 T {1, 2} (by decide)]
    ring
  rw [h0] at hval
  simp [eBasis] at hval

private lemma q36 :
    wedge (eBasis {1, 2}) omegaNil = dNil (-eBasis {2, 4, 5}) := by
  rw [q10, q11]
  funext S
  unfold omegaNil
  rw [q3, q3]
  simp only [Pi.add_apply, Pi.neg_apply]
  rw [q8, q6, q6, q6,
    q6, q6]
  have hnd1 : ¬ Disjoint ({1, 2} : Finset (Fin 6)) {1, 4} := by decide
  have hnd2 : ¬ Disjoint ({1, 2} : Finset (Fin 6)) {2, 3} := by decide
  have hdisj0 : Disjoint ({1, 2} : Finset (Fin 6)) {0, 5} := by decide
  have hu0 : ({1, 2} : Finset (Fin 6)) ∪ {0, 5} = {0, 1, 2, 5} := by decide
  have hs0 : shuffleSign ({1, 2} : Finset (Fin 6)) {0, 5} = 1 :=
    q1 (by decide)
  have h4 : (4 : Fin 6) ∈ ({2, 4, 5} : Finset (Fin 6)) := by decide
  have h5 : (5 : Fin 6) ∈ ({2, 4, 5} : Finset (Fin 6)) := by decide
  have he4 : ({2, 4, 5} : Finset (Fin 6)).erase 4 = {2, 5} := by decide
  have he5 : ({2, 4, 5} : Finset (Fin 6)).erase 5 = {2, 4} := by decide
  have hdisj4 : Disjoint ({0, 1} : Finset (Fin 6)) {2, 5} := by decide
  have hnd5 : ¬ Disjoint ({0, 2} : Finset (Fin 6)) {2, 4} := by decide
  have hu4 : ({0, 1} : Finset (Fin 6)) ∪ {2, 5} = {0, 1, 2, 5} := by decide
  have hs4 : shuffleSign ({0, 1} : Finset (Fin 6)) {2, 5} = 1 :=
    q1 (by decide)
  have hf4 : (({2, 4, 5} : Finset (Fin 6)).filter fun j => j < 4).card % 2 ≠ 0 := by decide
  rw [if_pos h4, if_pos h5, if_neg hf4, he4, he5]
  simp only [hnd1, hnd2, hdisj0, hu0, hs0, hdisj4, hnd5, hu4, hs4,
    ↓reduceIte, false_and, true_and]
  split_ifs <;> ring

private lemma q37 (β : Form6) (_hdeg : isDeg 2 β) (hclosed : dNil β = 0) :
    wedge (wedge (eBasis {1, 2}) β) omegaNil Finset.univ = 0 := by
  have hβ34 : β {3, 4} = 0 := by
    have hval : dNil β {0, 1, 3} = 0 := by rw [hclosed]; rfl
    unfold dNil at hval
    rw [Finset.sum_eq_single ({3, 4} : Finset (Fin 6))] at hval
    · have hd34 : dBasis ({3, 4} : Finset (Fin 6)) {0, 1, 3} = -1 := by
        rw [q8]
        have h4 : (4 : Fin 6) ∈ ({3, 4} : Finset (Fin 6)) := by decide
        have h5 : (5 : Fin 6) ∉ ({3, 4} : Finset (Fin 6)) := by decide
        have he4 : ({3, 4} : Finset (Fin 6)).erase 4 = {3} := by decide
        have hf4 : (({3, 4} : Finset (Fin 6)).filter fun j => j < 4).card % 2 ≠ 0 := by decide
        rw [if_pos h4, if_neg h5, if_neg hf4, he4, q6]
        have hdisj : Disjoint ({0, 1} : Finset (Fin 6)) {3} := by decide
        have hu : ({0, 1} : Finset (Fin 6)) ∪ {3} = {0, 1, 3} := by decide
        have hs : shuffleSign ({0, 1} : Finset (Fin 6)) {3} = 1 :=
          q1 (by decide)
        rw [if_pos ⟨hdisj, hu⟩, hs]
        norm_num
      rw [hd34] at hval
      linarith
    · intro T _ hTne
      have hdT : dBasis T {0, 1, 3} = 0 := by
        rw [q8]
        have hterm2 :
            wedge (eBasis ({0, 2} : Finset (Fin 6))) (eBasis (T.erase 5)) {0, 1, 3} = 0 := by
          rw [q6]
          split_ifs with h
          · exfalso
            have h2 : (2 : Fin 6) ∈ ({0, 1, 3} : Finset (Fin 6)) := by
              rw [← h.2]
              exact Finset.mem_union_left _ (by decide)
            exact absurd h2 (by decide)
          · rfl
        by_cases h4 : (4 : Fin 6) ∈ T
        · have hterm1 :
              wedge (eBasis ({0, 1} : Finset (Fin 6))) (eBasis (T.erase 4)) {0, 1, 3} = 0 := by
            rw [q6]
            split_ifs with h
            · exfalso
              have heq : T.erase 4 = {3} := by
                have hdiff := congr_arg (fun X => X \ ({0, 1} : Finset (Fin 6))) h.2
                simp only [Finset.union_sdiff_cancel_left h.1] at hdiff
                rw [hdiff]
                decide
              apply hTne
              rw [← Finset.insert_erase h4, heq]
              decide
            · rfl
          rw [if_pos h4, hterm1, hterm2]
          simp
        · rw [if_neg h4, hterm2]
          simp
      rw [hdT]
      ring
    · intro hnot
      exact False.elim (hnot (Finset.mem_univ _))
  rw [q28]
  simp only [q4]
  have hy1 : ({1, 2} : Finset (Fin 6)) ⊆ {1, 2, 3, 4} := by decide
  have hn2 : ¬ ({1, 2} : Finset (Fin 6)) ⊆ {0, 2, 3, 5} := by decide
  have hn3 : ¬ ({1, 2} : Finset (Fin 6)) ⊆ {0, 1, 4, 5} := by decide
  have hd1 : ({1, 2, 3, 4} : Finset (Fin 6)) \ {1, 2} = {3, 4} := by decide
  rw [if_pos hy1, if_neg hn2, if_neg hn3, hd1, hβ34]
  ring

private lemma q38
    {H₂ H₂nm₂ : Type} [AddCommGroup H₂] [Module ℝ H₂] [FiniteDimensional ℝ H₂]
    [AddCommGroup H₂nm₂] [Module ℝ H₂nm₂] [FiniteDimensional ℝ H₂nm₂]
    (P : H₂ →ₗ[ℝ] H₂nm₂ →ₗ[ℝ] ℝ)
    (hL_nd : ∀ α : H₂, (∀ γ : H₂nm₂, P α γ = 0) → α = 0)
    (hR_nd : ∀ γ : H₂nm₂, (∀ α : H₂, P α γ = 0) → γ = 0) :
    (∀ L : H₂ →ₗ[ℝ] H₂nm₂,
      (∀ α : H₂, (∀ β : H₂, P β (L α) = 0) ↔ L α = 0) ∧
      ((∀ α : H₂, (∀ β : H₂, P β (L α) = 0) → α = 0) ↔ Function.Bijective L)) ∧
    (∀ (P₄ : H₂ →ₗ[ℝ] H₂ →ₗ[ℝ] ℝ),
      (∀ γ : H₂, (∀ β : H₂, P₄ β γ = 0) → γ = 0) →
      ∀ α : H₂, (∀ β : H₂, P₄ β (LinearMap.id (R := ℝ) α) = 0) → α = 0) := by
  have hP_inj : Function.Injective P := by
    rw [injective_iff_map_eq_zero]
    intro α hα
    exact hL_nd α (fun γ => by rw [hα]; rfl)
  have hPflip_inj : Function.Injective P.flip := by
    rw [injective_iff_map_eq_zero]
    intro γ hγ
    exact hR_nd γ (fun α => by
      have := LinearMap.congr_fun hγ α
      simpa using this)
  have hle1 : Module.finrank ℝ H₂ ≤ Module.finrank ℝ H₂nm₂ := by
    calc
      Module.finrank ℝ H₂
          ≤ Module.finrank ℝ (Module.Dual ℝ H₂nm₂) :=
            LinearMap.finrank_le_finrank_of_injective hP_inj
      _ = Module.finrank ℝ H₂nm₂ := Subspace.dual_finrank_eq
  have hle2 : Module.finrank ℝ H₂nm₂ ≤ Module.finrank ℝ H₂ := by
    calc
      Module.finrank ℝ H₂nm₂
          ≤ Module.finrank ℝ (Module.Dual ℝ H₂) :=
            LinearMap.finrank_le_finrank_of_injective hPflip_inj
      _ = Module.finrank ℝ H₂ := Subspace.dual_finrank_eq
  have hdim : Module.finrank ℝ H₂ = Module.finrank ℝ H₂nm₂ := le_antisymm hle1 hle2
  refine ⟨?_, ?_⟩
  · intro L
    have hker : ∀ α : H₂, (∀ β : H₂, P β (L α) = 0) ↔ L α = 0 := by
      intro α
      constructor
      · exact hR_nd (L α)
      · intro h β
        rw [h, map_zero]
    refine ⟨hker, ?_⟩
    constructor
    · intro hnd
      have hinj : Function.Injective L := by
        rw [injective_iff_map_eq_zero]
        intro α hLα
        exact hnd α ((hker α).mpr hLα)
      exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hinj⟩
    · intro hbij α h0
      have hLα : L α = 0 := (hker α).mp h0
      exact (injective_iff_map_eq_zero L).mp hbij.1 α hLα
  · intro P₄ hP₄ α h0
    exact hP₄ α h0

end OMA.P_mo_49925

theorem OMA.solution : type_of% @OMA.S_mo_49925.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro H₂ H₂nm₂ _ _ _ _ _ _ P hL hR
    exact OMA.P_mo_49925.q38 P hL hR
  · exact ⟨OMA.P_mo_49925.q23, OMA.P_mo_49925.q26⟩
  · exact ⟨OMA.P_mo_49925.q15,
      OMA.P_mo_49925.q17,
      OMA.P_mo_49925.q27,
      OMA.P_mo_49925.q33,
      OMA.P_mo_49925.q24 (by decide),
      OMA.P_mo_49925.q34,
      OMA.P_mo_49925.q35,
      OMA.P_mo_49925.q36,
      OMA.P_mo_49925.q37⟩
