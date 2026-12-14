import OMAReductions.R_arxiv_2503_08975_R1

-- Step arxiv-2503.08975.R1.H3: hypothesis H3 of reduction arxiv-2503.08975.R1
-- Credit: @StarExplorerWorldDestroyer
-- H3 := remaining.card = 30

set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_arxiv_2503_08975_R1.H3 := by
  (try unfold OMA.R_arxiv_2503_08975_R1.H3)
  first
    | (decide +kernel; done)
    | ((try simp only [OMA.R_arxiv_2503_08975_R1.H3, OMA.S_arxiv_2503_08975.infinite, OMA.S_arxiv_2503_08975.finite, OMA.S_arxiv_2503_08975.remaining]); decide +kernel; done)
    | (delta OMA.R_arxiv_2503_08975_R1.H3 OMA.S_arxiv_2503_08975.infinite OMA.S_arxiv_2503_08975.finite OMA.S_arxiv_2503_08975.remaining; decide +kernel; done)
