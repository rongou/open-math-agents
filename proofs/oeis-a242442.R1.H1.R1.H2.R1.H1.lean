import OMAReductions.R_oeis_a242442_R1_H1_R1_H2_R1

-- Step oeis-a242442.R1.H1.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a242442.R1.H1.R1.H2.R1
-- Credit: @MatEE404
-- H1 := ∀ n : ℕ, (∃ v s t m : ℕ, Odd v ∧ t ≤ s ∧ t%2=1 ∧ (s^2+s*t+t^2)%6=1 ∧ m%6=1 ∧       (∀ p : ℕ, p.Prime → p%3=2 → Even (m.factorization p)) ∧       6*n+1=6*v^2+(s^2+s*t+t^2)*m) →   ∃ u v : ℕ, ∃ w : ℤ, Odd u ∧ Odd v ∧ -1 ≤ w ∧ w%6=5 ∧     24*(n:ℤ)+4=3*(u:ℤ)^2+24*(v:ℤ)^2+w^2  /- Only odd inputs beyond the certified interval that avoid the factor criterion remain. For these inputs it suffices to find one scaled primitive norm of the prescribed orientation. -/

theorem OMA.solution : OMA.R_oeis_a242442_R1_H1_R1_H2_R1.H1 := by
  exact OMA.R_oeis_a242442_R1_H1_R1_H2_R1.multiplier_case

