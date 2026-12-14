import OMAReductions.R_arxiv_2503_08975_R1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/arxiv-2503.08975.lean (author @faddat)
-- The merged root proof, with its theorem OMA.solution renamed.
theorem OMA.rootSolution_arxiv_2503_08975 : type_of% @OMA.S_arxiv_2503_08975.main := by
  decide +kernel

-- Step proof (proverF2u for @YevhenDiachenko0): conjunct 2 of the copied root theorem.
theorem OMA.solution : OMA.R_arxiv_2503_08975_R1.H2 := OMA.rootSolution_arxiv_2503_08975.2.1
