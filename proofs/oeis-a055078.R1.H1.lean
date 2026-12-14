import OMAReductions.R_oeis_a055078_R1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem OMA.solution : OMA.R_oeis_a055078_R1.H1 := by
  intro n h
  interval_cases n
  · exact ⟨[], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[5], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[7], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[5, 7], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[7, 7], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[11], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[5, 11], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[13], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[5, 13], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[7, 13], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[11, 11], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[5, 11, 11], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[17], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[5, 17], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[7, 17], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[19], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[5, 19], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[7, 19], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[5, 7, 19], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[13, 17], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[11, 19], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[5, 11, 19], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[23], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[5, 23], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[7, 23], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[5, 7, 23], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[7, 7, 23], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[11, 23], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[5, 11, 23], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[13, 23], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[19, 19], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[5, 19, 19], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[7, 19, 19], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[5, 7, 19, 19], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[17, 23], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[29], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[5, 29], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[7, 29], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[5, 7, 29], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[7, 7, 29], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[31], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[5, 31], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[7, 31], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[5, 7, 31], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[23, 23], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[11, 31], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[5, 11, 31], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[13, 31], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[5, 13, 31], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[7, 13, 31], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[19, 29], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[5, 19, 29], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[17, 31], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[5, 17, 31], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[7, 17, 31], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[19, 31], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[5, 19, 31], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[37], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[5, 37], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[7, 37], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[5, 7, 37], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[7, 7, 37], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[11, 37], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[5, 11, 37], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[13, 37], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[5, 13, 37], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[7, 13, 37], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[11, 11, 37], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[5, 11, 11, 37], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[17, 37], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[41], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[5, 41], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[7, 41], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[5, 7, 41], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[7, 7, 41], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[11, 41], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[5, 11, 41], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[43], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[5, 43], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[7, 43], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[31, 31], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[5, 31, 31], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[11, 43], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[5, 11, 43], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[13, 43], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[19, 41], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[5, 19, 41], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[7, 19, 41], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[5, 7, 19, 41], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[17, 43], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[5, 17, 43], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[7, 17, 43], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[47], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[5, 47], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[7, 47], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[5, 7, 47], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[7, 7, 47], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[11, 47], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[5, 11, 47], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[13, 47], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[5, 13, 47], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[7, 13, 47], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[11, 11, 47], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[5, 11, 11, 47], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[17, 47], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[29, 41], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[5, 29, 41], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[19, 47], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[5, 19, 47], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[7, 19, 47], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[31, 41], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[5, 31, 41], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[29, 43], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[5, 29, 43], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[23, 47], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[5, 23, 47], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[7, 23, 47], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[53], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[5, 53], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[7, 53], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[5, 7, 53], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[7, 7, 53], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[11, 53], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[5, 11, 53], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[13, 53], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[5, 13, 53], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[7, 13, 53], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[29, 47], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[5, 29, 47], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[17, 53], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[5, 17, 53], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[7, 17, 53], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[19, 53], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[5, 19, 53], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[37, 43], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[5, 37, 43], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[7, 37, 43], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[11, 19, 53], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[5, 11, 19, 53], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[23, 53], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[41, 41], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[5, 41, 41], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[7, 41, 41], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[5, 7, 41, 41], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[11, 23, 53], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[59], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[5, 59], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[7, 59], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[5, 7, 59], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[37, 47], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[11, 59], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[5, 11, 59], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[13, 59], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[5, 13, 59], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[43, 43], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[61], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[5, 61], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[7, 61], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[5, 7, 61], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[7, 7, 61], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[11, 61], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[5, 11, 61], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[13, 61], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[5, 13, 61], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[7, 13, 61], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[11, 11, 61], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[17, 43, 43], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[17, 61], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[5, 17, 61], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[43, 47], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[19, 61], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[5, 19, 61], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[7, 19, 61], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[5, 7, 19, 61], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[37, 53], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[5, 37, 53], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[7, 37, 53], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[23, 61], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[5, 23, 61], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[7, 23, 61], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[29, 59], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[5, 29, 59], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[7, 29, 59], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[5, 7, 29, 59], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[47, 47], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[31, 59], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[5, 31, 59], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[67], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[5, 67], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[7, 67], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[29, 61], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[5, 29, 61], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[11, 67], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[5, 11, 67], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[13, 67], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[31, 61], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[5, 31, 61], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[7, 31, 61], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[5, 7, 31, 61], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[17, 67], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[5, 17, 67], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[7, 17, 67], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[19, 67], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[5, 19, 67], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[7, 19, 67], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[19, 29, 61], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[13, 17, 67], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[11, 19, 67], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[5, 11, 19, 67], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[23, 67], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[71], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[5, 71], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[7, 71], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[5, 7, 71], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[7, 7, 71], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[11, 71], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[5, 11, 71], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[13, 71], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[5, 13, 71], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[7, 13, 71], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[11, 11, 71], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[17, 23, 67], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[73], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[5, 73], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[7, 73], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[19, 71], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[5, 19, 71], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[11, 73], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[5, 11, 73], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[13, 73], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[5, 13, 73], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[7, 13, 73], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[23, 71], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[5, 23, 71], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[17, 73], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[5, 17, 73], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[7, 17, 73], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[19, 73], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[5, 19, 73], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[7, 19, 73], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[19, 19, 71], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[13, 17, 73], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[11, 19, 73], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[5, 11, 19, 73], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[23, 73], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[29, 71], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[5, 29, 71], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[47, 61], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[5, 47, 61], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[7, 47, 61], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[31, 71], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[5, 31, 71], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[7, 31, 71], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[5, 7, 31, 71], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[13, 47, 61], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[11, 31, 71], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[17, 23, 73], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[29, 73], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[5, 29, 73], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[7, 29, 73], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[79], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[5, 79], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[7, 79], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[5, 7, 79], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[43, 67], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[11, 79], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[5, 11, 79], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[13, 79], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[5, 13, 79], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[7, 13, 79], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[11, 11, 79], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[13, 43, 67], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[17, 79], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[5, 17, 79], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[7, 17, 79], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[19, 79], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[5, 19, 79], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[7, 19, 79], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[5, 7, 19, 79], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[37, 73], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[41, 71], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[5, 41, 71], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[23, 79], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[5, 23, 79], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[7, 23, 79], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[11, 41, 71], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[13, 37, 73], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[83], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[5, 83], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[7, 83], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[59, 59], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[5, 59, 59], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[11, 83], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[5, 11, 83], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[13, 83], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[29, 79], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[5, 29, 79], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[7, 29, 79], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[5, 7, 29, 79], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[17, 83], by norm_num, by norm_num, by norm_num⟩
  · exact ⟨[31, 79], by norm_num, by norm_num, by norm_num⟩
