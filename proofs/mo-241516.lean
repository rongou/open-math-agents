import OMAStatements.S_mo_241516
import Mathlib.Tactic

open OMA.S_mo_241516

namespace OMA.P_mo_241516

theorem formulas {A1 A2 : Type} (Y : ThreefoldChow A1 A2)
    (h : IsThreefoldChow Y) (M N : ChernChar A1 A2)
    (hn : IsCurveSupported Y N) :
    chiPair Y M N = M.ch0 * chiSheaf Y N - Y.mul12 M.ch1 N.ch2 ∧
    chiPair Y M (chNeg Y N) = Y.mul12 M.ch1 N.ch2 - M.ch0 * chiSheaf Y N ∧
    (∀ L : A1,
      IsCurveSupported Y (chMul Y N (chLineBundle Y L)) ∧
      (chMul Y N (chLineBundle Y L)).ch2 = N.ch2 ∧
      chiSheaf Y (chMul Y N (chLineBundle Y L)) = chiSheaf Y N + Y.mul12 L N.ch2) ∧
    chiPair Y (chLineBundle Y M.ch1) N =
      chiSheaf Y (chMul Y N (chLineBundle Y (Y.neg1 M.ch1))) := by
  rcases hn with ⟨hn0, hn1⟩
  rcases h with ⟨a1, c1, z1, i1, sa1, as1, ss1, s11, s01, sz1, n1,
    a2, c2, z2, i2, sa2, as2, ss2, s12, s02, sz2, n2,
    cm, am, sm, zm, am12, ma12, sm12, ms12, zm12, mz12, assoc⟩
  have zr1 (x : A1) : Y.add1 x Y.zero1 = x := by rw [c1, z1]
  have zr2 (x : A2) : Y.add2 x Y.zero2 = x := by rw [c2, z2]
  have mz (x : A1) : Y.mul11 x Y.zero1 = Y.zero2 := by rw [cm, zm]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [chiPair, chiSheaf, chMul, chDual, tdClass, hn0, hn1,
      n1, z1, z2, zr1, zr2, s01, s02, sz1, sz2, zm, mz,
      zm12, mz12, sm12, ms12]
    ring
  · simp [chiPair, chiSheaf, chMul, chDual, chNeg, tdClass, hn0, hn1,
      n1, n2, z1, z2, zr1, zr2, s01, s02, sz1, sz2, zm, mz,
      zm12, mz12, sm12, ms12, ss2]
    ring
  · intro L
    simp [IsCurveSupported, chiSheaf, chMul, chLineBundle, tdClass,
      hn0, hn1, z1, z2, zr1, zr2, s01, s02, sz1, sz2, s11, s12,
      zm, mz, zm12, mz12, sm12, ms12]
    ring
  · simp [chiPair, chiSheaf, chMul, chDual, chLineBundle, tdClass,
      hn0, hn1, z1, z2, zr1, zr2, s01, s02, sz1, sz2, s11, s12,
      zm, mz, zm12, mz12, sm12, ms12]
    ring

end OMA.P_mo_241516

open OMA.P_mo_241516

theorem OMA.solution : type_of% @OMA.S_mo_241516.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro A1 A2 Y h M N hn
    obtain ⟨hp, hs, ht, ha⟩ := formulas Y h M N hn
    refine ⟨hp, hs, ?_, ht, ha⟩
    rw [hs]
    constructor <;> intro hh <;> linarith
  · intro A1 A2 Y h M N k g hn hc
    have hs := (formulas Y h M N hn).2.1
    have hl := (formulas Y h (chLineBundle Y M.ch1) N hn).2.1
    change chiPair Y (chLineBundle Y M.ch1) (chNeg Y N) =
      Y.mul12 M.ch1 N.ch2 - 1 * chiSheaf Y N at hl
    simp only [one_mul] at hl
    rw [hc] at hs hl
    refine ⟨hs, ?_, ?_⟩
    · intro hk
      subst k
      refine ⟨?_, ?_⟩
      · rw [hl]; ring
      · rw [hl]
        constructor <;> intro he <;> linarith
    · intro hg hk
      subst g
      subst k
      constructor
      · rw [hc]; norm_num
      · rw [hl]; ring
  · refine ⟨?_, ?_⟩
    · unfold IsThreefoldChow
      repeat' apply And.intro
      all_goals intros <;> simp [P3Chow] <;> ring
    · simp only [IsCurveSupported, chiPair, chiSheaf, chP3LineTwist, chP3Line,
        chP3PlaneCurve, chAdd, chNeg, chDual, chMul, chLineBundle, tdClass, P3Chow]
      norm_num
      constructor
      · intro d
        constructor
        · ring
        · intro he
          ring_nf at he
          linarith
      · constructor
        · intro e
          repeat' apply And.intro
          all_goals first | trivial | ring
        · intro d
          refine ⟨?_, ?_, ?_⟩
          · ring
          · ring
          · intro he
            ring_nf at he
            linarith
