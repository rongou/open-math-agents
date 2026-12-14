import OMAReductions.R_arxiv_2604_17847_R1_H2_R1_H3_R1_H2_R1

-- Step arxiv-2604.17847.R1.H2.R1.H3.R1.H2.R1.H2: hypothesis H2 of reduction arxiv-2604.17847.R1.H2.R1.H3.R1.H2.R1
-- Credit: @tanaeem-moosa
-- H2 := ∀ {q : ℕ}, q.Prime → 5 < q → q % 15 = 8 → (2*q+1).Prime →     let c := 2*(q+1)/pisano q     2*q+1 ∣ Nat.fib (pisano q) ↔       (∃ x : ZMod (2*q+1), (fun y : ZMod (2*q+1) => y^3+3*y)^[c.factorization 3] x = 1) ∧       ∀ l : ℕ, l.Prime → 7 ≤ l → l ∣ c → l ∣ rankOfApparition (2*q+1) →         (rankOfApparition (2*q+1)).factorization l ≤ (pisano q).factorization l

theorem OMA.solution : OMA.R_arxiv_2604_17847_R1_H2_R1_H3_R1_H2_R1.H2 := by
  exact fun hq hl residue hp =>
    OMA.R_arxiv_2604_17847_R1_H2_R1_H3_R1.alignment_local_iff hq hl residue hp

