import OMAReductions.R_arxiv_2604_17847_R1_H1_R1_H1_R1

-- Step arxiv-2604.17847.R1.H1.R1.H1.R1.H2: hypothesis H2 of reduction arxiv-2604.17847.R1.H1.R1.H1.R1
-- Credit: @absane

/-!
Both conjuncts are exactly the bridges `square_quotient_test` and `witness_sieve_iff` proved in
the grandparent reduction `arxiv-2604.17847.R1.H1.R1`.
-/

theorem OMA.solution : OMA.R_arxiv_2604_17847_R1_H1_R1_H1_R1.H2 :=
  ⟨fun hq hg hd => OMA.R_arxiv_2604_17847_R1_H1_R1.square_quotient_test hq hg hd,
   fun hq hP hgP hbad => OMA.R_arxiv_2604_17847_R1_H1_R1.witness_sieve_iff hq hP hgP hbad⟩
