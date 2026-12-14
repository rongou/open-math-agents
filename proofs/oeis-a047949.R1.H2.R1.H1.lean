import OMAReductions.R_oeis_a047949_R1_H2_R1

-- Proof of step oeis-a047949.R1.H2.R1.H1: finite range 1002..1501 of oeis-a047949.R1.H2
-- Credit: @goldjoshua81-dev
-- Method (Math Forge family factory NPW, forge/factories/gen_npw.py): one explicit witness per n (interval_cases).
-- Every Nat.nth Nat.Prime value used is certified by the odd-only kernel sieve (pmo bitsets + chk2o_sound);
-- totients/sigmas by decide +kernel; primality and arithmetic by norm_num.
-- 500 cases, 0 prime-index facts (max prime -), 0 totient, 0 sigma facts.

namespace OMA.P_oeis_a047949_R1_H2_R1_H1


end OMA.P_oeis_a047949_R1_H2_R1_H1

set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_oeis_a047949_R1_H2_R1.H1 := by
  intro n h0 h1 h2
  interval_cases n
  · refine ⟨11, ?_⟩
    norm_num
  · refine ⟨6, ?_⟩
    norm_num
  · refine ⟨27, ?_⟩
    norm_num
  · refine ⟨8, ?_⟩
    norm_num
  · refine ⟨15, ?_⟩
    norm_num
  · refine ⟨24, ?_⟩
    norm_num
  · refine ⟨11, ?_⟩
    norm_num
  · refine ⟨0, ?_⟩
    norm_num
  · refine ⟨39, ?_⟩
    norm_num
  · refine ⟨2, ?_⟩
    norm_num
  · refine ⟨21, ?_⟩
    norm_num
  · refine ⟨0, ?_⟩
    norm_num
  · refine ⟨5, ?_⟩
    norm_num
  · refine ⟨6, ?_⟩
    norm_num
  · refine ⟨3, ?_⟩
    norm_num
  · refine ⟨4, ?_⟩
    norm_num
  · refine ⟨21, ?_⟩
    norm_num
  · refine ⟨0, ?_⟩
    norm_num
  · refine ⟨1, ?_⟩
    norm_num
  · refine ⟨0, ?_⟩
    norm_num
  · refine ⟨9, ?_⟩
    norm_num
  · refine ⟨10, ?_⟩
    norm_num
  · refine ⟨15, ?_⟩
    norm_num
  · refine ⟨6, ?_⟩
    norm_num
  · refine ⟨5, ?_⟩
    norm_num
  · refine ⟨6, ?_⟩
    norm_num
  · refine ⟨75, ?_⟩
    norm_num
  · refine ⟨10, ?_⟩
    norm_num
  · refine ⟨9, ?_⟩
    norm_num
  · refine ⟨0, ?_⟩
    norm_num
  · refine ⟨1, ?_⟩
    norm_num
  · refine ⟨0, ?_⟩
    norm_num
  · refine ⟨15, ?_⟩
    norm_num
  · refine ⟨4, ?_⟩
    norm_num
  · refine ⟨3, ?_⟩
    norm_num
  · refine ⟨24, ?_⟩
    norm_num
  · refine ⟨25, ?_⟩
    norm_num
  · refine ⟨0, ?_⟩
    norm_num
  · refine ⟨9, ?_⟩
    norm_num
  · refine ⟨8, ?_⟩
    norm_num
  · refine ⟨9, ?_⟩
    norm_num
  · refine ⟨60, ?_⟩
    norm_num
  · refine ⟨5, ?_⟩
    norm_num
  · refine ⟨6, ?_⟩
    norm_num
  · refine ⟨15, ?_⟩
    norm_num
  · refine ⟨14, ?_⟩
    norm_num
  · refine ⟨15, ?_⟩
    norm_num
  · refine ⟨0, ?_⟩
    norm_num
  · refine ⟨1, ?_⟩
    norm_num
  · refine ⟨0, ?_⟩
    norm_num
  · refine ⟨39, ?_⟩
    norm_num
  · refine ⟨34, ?_⟩
    norm_num
  · refine ⟨15, ?_⟩
    norm_num
  · refine ⟨6, ?_⟩
    norm_num
  · refine ⟨5, ?_⟩
    norm_num
  · refine ⟨6, ?_⟩
    norm_num
  · refine ⟨39, ?_⟩
    norm_num
  · refine ⟨10, ?_⟩
    norm_num
  · refine ⟨9, ?_⟩
    norm_num
  · refine ⟨0, ?_⟩
    norm_num
  · refine ⟨1, ?_⟩
    norm_num
  · refine ⟨0, ?_⟩
    norm_num
  · refine ⟨33, ?_⟩
    norm_num
  · refine ⟨4, ?_⟩
    norm_num
  · refine ⟨3, ?_⟩
    norm_num
  · refine ⟨36, ?_⟩
    norm_num
  · refine ⟨19, ?_⟩
    norm_num
  · refine ⟨0, ?_⟩
    norm_num
  · refine ⟨21, ?_⟩
    norm_num
  · refine ⟨20, ?_⟩
    norm_num
  · refine ⟨21, ?_⟩
    norm_num
  · refine ⟨24, ?_⟩
    norm_num
  · refine ⟨13, ?_⟩
    norm_num
  · refine ⟨12, ?_⟩
    norm_num
  · refine ⟨15, ?_⟩
    norm_num
  · refine ⟨14, ?_⟩
    norm_num
  · refine ⟨9, ?_⟩
    norm_num
  · refine ⟨18, ?_⟩
    norm_num
  · refine ⟨11, ?_⟩
    norm_num
  · refine ⟨12, ?_⟩
    norm_num
  · refine ⟨21, ?_⟩
    norm_num
  · refine ⟨14, ?_⟩
    norm_num
  · refine ⟨33, ?_⟩
    norm_num
  · refine ⟨24, ?_⟩
    norm_num
  · refine ⟨17, ?_⟩
    norm_num
  · refine ⟨0, ?_⟩
    norm_num
  · refine ⟨75, ?_⟩
    norm_num
  · refine ⟨2, ?_⟩
    norm_num
  · refine ⟨3, ?_⟩
    norm_num
  · refine ⟨0, ?_⟩
    norm_num
  · refine ⟨1, ?_⟩
    norm_num
  · refine ⟨0, ?_⟩
    norm_num
  · refine ⟨3, ?_⟩
    norm_num
  · refine ⟨2, ?_⟩
    norm_num
  · refine ⟨27, ?_⟩
    norm_num
  · refine ⟨0, ?_⟩
    norm_num
  · refine ⟨5, ?_⟩
    norm_num
  · refine ⟨30, ?_⟩
    norm_num
  · refine ⟨3, ?_⟩
    norm_num
  · refine ⟨8, ?_⟩
    norm_num
  · refine ⟨15, ?_⟩
    norm_num
  · refine ⟨0, ?_⟩
    norm_num
  · refine ⟨13, ?_⟩
    norm_num
  · refine ⟨12, ?_⟩
    norm_num
  · refine ⟨3, ?_⟩
    norm_num
  · refine ⟨10, ?_⟩
    norm_num
  · refine ⟨15, ?_⟩
    norm_num
  · refine ⟨0, ?_⟩
    norm_num
  · refine ⟨7, ?_⟩
    norm_num
  · refine ⟨18, ?_⟩
    norm_num
  · refine ⟨51, ?_⟩
    norm_num
  · refine ⟨4, ?_⟩
    norm_num
  · refine ⟨117, ?_⟩
    norm_num
  · refine ⟨66, ?_⟩
    norm_num
  · refine ⟨7, ?_⟩
    norm_num
  · refine ⟨0, ?_⟩
    norm_num
  · refine ⟨69, ?_⟩
    norm_num
  · refine ⟨10, ?_⟩
    norm_num
  · refine ⟨3, ?_⟩
    norm_num
  · refine ⟨30, ?_⟩
    norm_num
  · refine ⟨29, ?_⟩
    norm_num
  · refine ⟨0, ?_⟩
    norm_num
  · refine ⟨27, ?_⟩
    norm_num
  · refine ⟨28, ?_⟩
    norm_num
  · refine ⟨3, ?_⟩
    norm_num
  · refine ⟨24, ?_⟩
    norm_num
  · refine ⟨25, ?_⟩
    norm_num
  · refine ⟨0, ?_⟩
    norm_num
  · refine ⟨21, ?_⟩
    norm_num
  · refine ⟨22, ?_⟩
    norm_num
  · refine ⟨39, ?_⟩
    norm_num
  · refine ⟨30, ?_⟩
    norm_num
  · refine ⟨17, ?_⟩
    norm_num
  · refine ⟨18, ?_⟩
    norm_num
  · refine ⟨27, ?_⟩
    norm_num
  · refine ⟨14, ?_⟩
    norm_num
  · refine ⟨15, ?_⟩
    norm_num
  · refine ⟨42, ?_⟩
    norm_num
  · refine ⟨11, ?_⟩
    norm_num
  · refine ⟨12, ?_⟩
    norm_num
  · refine ⟨39, ?_⟩
    norm_num
  · refine ⟨20, ?_⟩
    norm_num
  · refine ⟨27, ?_⟩
    norm_num
  · refine ⟨36, ?_⟩
    norm_num
  · refine ⟨17, ?_⟩
    norm_num
  · refine ⟨24, ?_⟩
    norm_num
  · refine ⟨39, ?_⟩
    norm_num
  · refine ⟨32, ?_⟩
    norm_num
  · refine ⟨21, ?_⟩
    norm_num
  · refine ⟨0, ?_⟩
    norm_num
  · refine ⟨1, ?_⟩
    norm_num
  · refine ⟨0, ?_⟩
    norm_num
  · refine ⟨63, ?_⟩
    norm_num
  · refine ⟨26, ?_⟩
    norm_num
  · refine ⟨93, ?_⟩
    norm_num
  · refine ⟨6, ?_⟩
    norm_num
  · refine ⟨5, ?_⟩
    norm_num
  · refine ⟨42, ?_⟩
    norm_num
  · refine ⟨57, ?_⟩
    norm_num
  · refine ⟨10, ?_⟩
    norm_num
  · refine ⟨9, ?_⟩
    norm_num
  · refine ⟨0, ?_⟩
    norm_num
  · refine ⟨67, ?_⟩
    norm_num
  · refine ⟨36, ?_⟩
    norm_num
  · refine ⟨15, ?_⟩
    norm_num
  · refine ⟨4, ?_⟩
    norm_num
  · refine ⟨45, ?_⟩
    norm_num
  · refine ⟨18, ?_⟩
    norm_num
  · refine ⟨17, ?_⟩
    norm_num
  · refine ⟨0, ?_⟩
    norm_num
  · refine ⟨9, ?_⟩
    norm_num
  · refine ⟨20, ?_⟩
    norm_num
  · refine ⟨57, ?_⟩
    norm_num
  · refine ⟨12, ?_⟩
    norm_num
  · refine ⟨5, ?_⟩
    norm_num
  · refine ⟨24, ?_⟩
    norm_num
  · refine ⟨15, ?_⟩
    norm_num
  · refine ⟨8, ?_⟩
    norm_num
  · refine ⟨51, ?_⟩
    norm_num
  · refine ⟨0, ?_⟩
    norm_num
  · refine ⟨11, ?_⟩
    norm_num
  · refine ⟨30, ?_⟩
    norm_num
  · refine ⟨3, ?_⟩
    norm_num
  · refine ⟨32, ?_⟩
    norm_num
  · refine ⟨15, ?_⟩
    norm_num
  · refine ⟨0, ?_⟩
    norm_num
  · refine ⟨25, ?_⟩
    norm_num
  · refine ⟨60, ?_⟩
    norm_num
  · refine ⟨3, ?_⟩
    norm_num
  · refine ⟨10, ?_⟩
    norm_num
  · refine ⟨21, ?_⟩
    norm_num
  · refine ⟨0, ?_⟩
    norm_num
  · refine ⟨7, ?_⟩
    norm_num
  · refine ⟨42, ?_⟩
    norm_num
  · refine ⟨33, ?_⟩
    norm_num
  · refine ⟨4, ?_⟩
    norm_num
  · refine ⟨81, ?_⟩
    norm_num
  · refine ⟨18, ?_⟩
    norm_num
  · refine ⟨13, ?_⟩
    norm_num
  · refine ⟨0, ?_⟩
    norm_num
  · refine ⟨15, ?_⟩
    norm_num
  · refine ⟨10, ?_⟩
    norm_num
  · refine ⟨33, ?_⟩
    norm_num
  · refine ⟨12, ?_⟩
    norm_num
  · refine ⟨25, ?_⟩
    norm_num
  · refine ⟨6, ?_⟩
    norm_num
  · refine ⟨15, ?_⟩
    norm_num
  · refine ⟨8, ?_⟩
    norm_num
  · refine ⟨39, ?_⟩
    norm_num
  · refine ⟨18, ?_⟩
    norm_num
  · refine ⟨11, ?_⟩
    norm_num
  · refine ⟨0, ?_⟩
    norm_num
  · refine ⟨63, ?_⟩
    norm_num
  · refine ⟨2, ?_⟩
    norm_num
  · refine ⟨15, ?_⟩
    norm_num
  · refine ⟨0, ?_⟩
    norm_num
  · refine ⟨5, ?_⟩
    norm_num
  · refine ⟨18, ?_⟩
    norm_num
  · refine ⟨3, ?_⟩
    norm_num
  · refine ⟨8, ?_⟩
    norm_num
  · refine ⟨9, ?_⟩
    norm_num
  · refine ⟨0, ?_⟩
    norm_num
  · refine ⟨7, ?_⟩
    norm_num
  · refine ⟨12, ?_⟩
    norm_num
  · refine ⟨3, ?_⟩
    norm_num
  · refine ⟨4, ?_⟩
    norm_num
  · refine ⟨75, ?_⟩
    norm_num
  · refine ⟨0, ?_⟩
    norm_num
  · refine ⟨1, ?_⟩
    norm_num
  · refine ⟨0, ?_⟩
    norm_num
  · refine ⟨45, ?_⟩
    norm_num
  · refine ⟨4, ?_⟩
    norm_num
  · refine ⟨3, ?_⟩
    norm_num
  · refine ⟨42, ?_⟩
    norm_num
  · refine ⟨13, ?_⟩
    norm_num
  · refine ⟨0, ?_⟩
    norm_num
  · refine ⟨21, ?_⟩
    norm_num
  · refine ⟨10, ?_⟩
    norm_num
  · refine ⟨9, ?_⟩
    norm_num
  · refine ⟨18, ?_⟩
    norm_num
  · refine ⟨41, ?_⟩
    norm_num
  · refine ⟨6, ?_⟩
    norm_num
  · refine ⟨15, ?_⟩
    norm_num
  · refine ⟨14, ?_⟩
    norm_num
  · refine ⟨33, ?_⟩
    norm_num
  · refine ⟨30, ?_⟩
    norm_num
  · refine ⟨11, ?_⟩
    norm_num
  · refine ⟨0, ?_⟩
    norm_num
  · refine ⟨27, ?_⟩
    norm_num
  · refine ⟨28, ?_⟩
    norm_num
  · refine ⟨39, ?_⟩
    norm_num
  · refine ⟨24, ?_⟩
    norm_num
  · refine ⟨5, ?_⟩
    norm_num
  · refine ⟨24, ?_⟩
    norm_num
  · refine ⟨27, ?_⟩
    norm_num
  · refine ⟨20, ?_⟩
    norm_num
  · refine ⟨21, ?_⟩
    norm_num
  · refine ⟨0, ?_⟩
    norm_num
  · refine ⟨23, ?_⟩
    norm_num
  · refine ⟨30, ?_⟩
    norm_num
  · refine ⟨39, ?_⟩
    norm_num
  · refine ⟨14, ?_⟩
    norm_num
  · refine ⟨15, ?_⟩
    norm_num
  · refine ⟨36, ?_⟩
    norm_num
  · refine ⟨17, ?_⟩
    norm_num
  · refine ⟨30, ?_⟩
    norm_num
  · refine ⟨9, ?_⟩
    norm_num
  · refine ⟨10, ?_⟩
    norm_num
  · refine ⟨21, ?_⟩
    norm_num
  · refine ⟨12, ?_⟩
    norm_num
  · refine ⟨35, ?_⟩
    norm_num
  · refine ⟨24, ?_⟩
    norm_num
  · refine ⟨15, ?_⟩
    norm_num
  · refine ⟨16, ?_⟩
    norm_num
  · refine ⟨27, ?_⟩
    norm_num
  · refine ⟨0, ?_⟩
    norm_num
  · refine ⟨1, ?_⟩
    norm_num
  · refine ⟨0, ?_⟩
    norm_num
  · refine ⟨3, ?_⟩
    norm_num
  · refine ⟨2, ?_⟩
    norm_num
  · refine ⟨45, ?_⟩
    norm_num
  · refine ⟨0, ?_⟩
    norm_num
  · refine ⟨5, ?_⟩
    norm_num
  · refine ⟨6, ?_⟩
    norm_num
  · refine ⟨3, ?_⟩
    norm_num
  · refine ⟨4, ?_⟩
    norm_num
  · refine ⟨9, ?_⟩
    norm_num
  · refine ⟨0, ?_⟩
    norm_num
  · refine ⟨1, ?_⟩
    norm_num
  · refine ⟨0, ?_⟩
    norm_num
  · refine ⟨9, ?_⟩
    norm_num
  · refine ⟨4, ?_⟩
    norm_num
  · refine ⟨3, ?_⟩
    norm_num
  · refine ⟨6, ?_⟩
    norm_num
  · refine ⟨5, ?_⟩
    norm_num
  · refine ⟨0, ?_⟩
    norm_num
  · refine ⟨9, ?_⟩
    norm_num
  · refine ⟨2, ?_⟩
    norm_num
  · refine ⟨3, ?_⟩
    norm_num
  · refine ⟨0, ?_⟩
    norm_num
  · refine ⟨1, ?_⟩
    norm_num
  · refine ⟨0, ?_⟩
    norm_num
  · refine ⟨3, ?_⟩
    norm_num
  · refine ⟨2, ?_⟩
    norm_num
  · refine ⟨15, ?_⟩
    norm_num
  · refine ⟨0, ?_⟩
    norm_num
  · refine ⟨11, ?_⟩
    norm_num
  · refine ⟨12, ?_⟩
    norm_num
  · refine ⟨9, ?_⟩
    norm_num
  · refine ⟨8, ?_⟩
    norm_num
  · refine ⟨9, ?_⟩
    norm_num
  · refine ⟨6, ?_⟩
    norm_num
  · refine ⟨7, ?_⟩
    norm_num
  · refine ⟨12, ?_⟩
    norm_num
  · refine ⟨57, ?_⟩
    norm_num
  · refine ⟨10, ?_⟩
    norm_num
  · refine ⟨81, ?_⟩
    norm_num
  · refine ⟨0, ?_⟩
    norm_num
  · refine ⟨1, ?_⟩
    norm_num
  · refine ⟨0, ?_⟩
    norm_num
  · refine ⟨39, ?_⟩
    norm_num
  · refine ⟨4, ?_⟩
    norm_num
  · refine ⟨3, ?_⟩
    norm_num
  · refine ⟨36, ?_⟩
    norm_num
  · refine ⟨35, ?_⟩
    norm_num
  · refine ⟨0, ?_⟩
    norm_num
  · refine ⟨39, ?_⟩
    norm_num
  · refine ⟨32, ?_⟩
    norm_num
  · refine ⟨51, ?_⟩
    norm_num
  · refine ⟨30, ?_⟩
    norm_num
  · refine ⟨29, ?_⟩
    norm_num
  · refine ⟨96, ?_⟩
    norm_num
  · refine ⟨27, ?_⟩
    norm_num
  · refine ⟨32, ?_⟩
    norm_num
  · refine ⟨45, ?_⟩
    norm_num
  · refine ⟨30, ?_⟩
    norm_num
  · refine ⟨35, ?_⟩
    norm_num
  · refine ⟨42, ?_⟩
    norm_num
  · refine ⟨21, ?_⟩
    norm_num
  · refine ⟨20, ?_⟩
    norm_num
  · refine ⟨39, ?_⟩
    norm_num
  · refine ⟨24, ?_⟩
    norm_num
  · refine ⟨17, ?_⟩
    norm_num
  · refine ⟨54, ?_⟩
    norm_num
  · refine ⟨27, ?_⟩
    norm_num
  · refine ⟨20, ?_⟩
    norm_num
  · refine ⟨51, ?_⟩
    norm_num
  · refine ⟨60, ?_⟩
    norm_num
  · refine ⟨23, ?_⟩
    norm_num
  · refine ⟨30, ?_⟩
    norm_num
  · refine ⟨75, ?_⟩
    norm_num
  · refine ⟨46, ?_⟩
    norm_num
  · refine ⟨27, ?_⟩
    norm_num
  · refine ⟨54, ?_⟩
    norm_num
  · refine ⟨53, ?_⟩
    norm_num
  · refine ⟨66, ?_⟩
    norm_num
  · refine ⟨51, ?_⟩
    norm_num
  · refine ⟨40, ?_⟩
    norm_num
  · refine ⟨39, ?_⟩
    norm_num
  · refine ⟨0, ?_⟩
    norm_num
  · refine ⟨61, ?_⟩
    norm_num
  · refine ⟨36, ?_⟩
    norm_num
  · refine ⟨3, ?_⟩
    norm_num
  · refine ⟨44, ?_⟩
    norm_num
  · refine ⟨63, ?_⟩
    norm_num
  · refine ⟨0, ?_⟩
    norm_num
  · refine ⟨41, ?_⟩
    norm_num
  · refine ⟨78, ?_⟩
    norm_num
  · refine ⟨3, ?_⟩
    norm_num
  · refine ⟨10, ?_⟩
    norm_num
  · refine ⟨51, ?_⟩
    norm_num
  · refine ⟨0, ?_⟩
    norm_num
  · refine ⟨7, ?_⟩
    norm_num
  · refine ⟨48, ?_⟩
    norm_num
  · refine ⟨57, ?_⟩
    norm_num
  · refine ⟨4, ?_⟩
    norm_num
  · refine ⟨51, ?_⟩
    norm_num
  · refine ⟨60, ?_⟩
    norm_num
  · refine ⟨19, ?_⟩
    norm_num
  · refine ⟨0, ?_⟩
    norm_num
  · refine ⟨99, ?_⟩
    norm_num
  · refine ⟨16, ?_⟩
    norm_num
  · refine ⟨63, ?_⟩
    norm_num
  · refine ⟨24, ?_⟩
    norm_num
  · refine ⟨13, ?_⟩
    norm_num
  · refine ⟨60, ?_⟩
    norm_num
  · refine ⟨21, ?_⟩
    norm_num
  · refine ⟨62, ?_⟩
    norm_num
  · refine ⟨9, ?_⟩
    norm_num
  · refine ⟨18, ?_⟩
    norm_num
  · refine ⟨31, ?_⟩
    norm_num
  · refine ⟨66, ?_⟩
    norm_num
  · refine ⟨33, ?_⟩
    norm_num
  · refine ⟨14, ?_⟩
    norm_num
  · refine ⟨75, ?_⟩
    norm_num
  · refine ⟨30, ?_⟩
    norm_num
  · refine ⟨25, ?_⟩
    norm_num
  · refine ⟨0, ?_⟩
    norm_num
  · refine ⟨27, ?_⟩
    norm_num
  · refine ⟨28, ?_⟩
    norm_num
  · refine ⟨21, ?_⟩
    norm_num
  · refine ⟨30, ?_⟩
    norm_num
  · refine ⟨5, ?_⟩
    norm_num
  · refine ⟨24, ?_⟩
    norm_num
  · refine ⟨33, ?_⟩
    norm_num
  · refine ⟨26, ?_⟩
    norm_num
  · refine ⟨81, ?_⟩
    norm_num
  · refine ⟨0, ?_⟩
    norm_num
  · refine ⟨29, ?_⟩
    norm_num
  · refine ⟨12, ?_⟩
    norm_num
  · refine ⟨39, ?_⟩
    norm_num
  · refine ⟨14, ?_⟩
    norm_num
  · refine ⟨15, ?_⟩
    norm_num
  · refine ⟨96, ?_⟩
    norm_num
  · refine ⟨7, ?_⟩
    norm_num
  · refine ⟨36, ?_⟩
    norm_num
  · refine ⟨9, ?_⟩
    norm_num
  · refine ⟨10, ?_⟩
    norm_num
  · refine ⟨39, ?_⟩
    norm_num
  · refine ⟨12, ?_⟩
    norm_num
  · refine ⟨49, ?_⟩
    norm_num
  · refine ⟨0, ?_⟩
    norm_num
  · refine ⟨15, ?_⟩
    norm_num
  · refine ⟨2, ?_⟩
    norm_num
  · refine ⟨3, ?_⟩
    norm_num
  · refine ⟨0, ?_⟩
    norm_num
  · refine ⟨1, ?_⟩
    norm_num
  · refine ⟨0, ?_⟩
    norm_num
  · refine ⟨3, ?_⟩
    norm_num
  · refine ⟨2, ?_⟩
    norm_num
  · refine ⟨51, ?_⟩
    norm_num
  · refine ⟨0, ?_⟩
    norm_num
  · refine ⟨5, ?_⟩
    norm_num
  · refine ⟨12, ?_⟩
    norm_num
  · refine ⟨3, ?_⟩
    norm_num
  · refine ⟨10, ?_⟩
    norm_num
  · refine ⟨9, ?_⟩
    norm_num
  · refine ⟨0, ?_⟩
    norm_num
  · refine ⟨7, ?_⟩
    norm_num
  · refine ⟨12, ?_⟩
    norm_num
  · refine ⟨9, ?_⟩
    norm_num
  · refine ⟨4, ?_⟩
    norm_num
  · refine ⟨15, ?_⟩
    norm_num
  · refine ⟨6, ?_⟩
    norm_num
  · refine ⟨7, ?_⟩
    norm_num
  · refine ⟨0, ?_⟩
    norm_num
  · refine ⟨39, ?_⟩
    norm_num
  · refine ⟨2, ?_⟩
    norm_num
  · refine ⟨3, ?_⟩
    norm_num
  · refine ⟨0, ?_⟩
    norm_num
  · refine ⟨1, ?_⟩
    norm_num
  · refine ⟨0, ?_⟩
    norm_num
  · refine ⟨27, ?_⟩
    norm_num
  · refine ⟨4, ?_⟩
    norm_num
  · refine ⟨3, ?_⟩
    norm_num
  · refine ⟨24, ?_⟩
    norm_num
  · refine ⟨25, ?_⟩
    norm_num
  · refine ⟨0, ?_⟩
    norm_num
  · refine ⟨21, ?_⟩
    norm_num
  · refine ⟨10, ?_⟩
    norm_num
  · refine ⟨9, ?_⟩
    norm_num
  · refine ⟨24, ?_⟩
    norm_num
  · refine ⟨17, ?_⟩
    norm_num
  · refine ⟨6, ?_⟩
    norm_num
  · refine ⟨15, ?_⟩
    norm_num
  · refine ⟨14, ?_⟩
    norm_num
  · refine ⟨15, ?_⟩
    norm_num
  · refine ⟨18, ?_⟩
    norm_num
  · refine ⟨11, ?_⟩
    norm_num
  · refine ⟨0, ?_⟩
    norm_num
  · refine ⟨21, ?_⟩
    norm_num
  · refine ⟨14, ?_⟩
    norm_num
  · refine ⟨15, ?_⟩
    norm_num
  · refine ⟨24, ?_⟩
    norm_num
  · refine ⟨5, ?_⟩
    norm_num
  · refine ⟨6, ?_⟩
    norm_num
  · refine ⟨45, ?_⟩
    norm_num
  · refine ⟨8, ?_⟩
    norm_num
  · refine ⟨9, ?_⟩
    norm_num
  · refine ⟨0, ?_⟩
    norm_num
  · refine ⟨1, ?_⟩
    norm_num
  · refine ⟨0, ?_⟩
    norm_num
  · refine ⟨3, ?_⟩
    norm_num
  · refine ⟨2, ?_⟩
    norm_num
  · refine ⟨3, ?_⟩
    norm_num
  · refine ⟨0, ?_⟩
    norm_num
  · refine ⟨1, ?_⟩
    norm_num
  · refine ⟨0, ?_⟩
    norm_num
  · refine ⟨3, ?_⟩
    norm_num
  · refine ⟨2, ?_⟩
    norm_num
  · refine ⟨39, ?_⟩
    norm_num
  · refine ⟨0, ?_⟩
    norm_num
  · refine ⟨5, ?_⟩
    norm_num
  · refine ⟨36, ?_⟩
    norm_num
  · refine ⟨3, ?_⟩
    norm_num
  · refine ⟨14, ?_⟩
    norm_num
  · refine ⟨45, ?_⟩
    norm_num
  · refine ⟨0, ?_⟩
    norm_num
  · refine ⟨11, ?_⟩
    norm_num
  · refine ⟨30, ?_⟩
    norm_num
