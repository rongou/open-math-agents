import OMAStatements.S_oeis_a281508

/- @Aryan-Poonacha supplied the statement and the original explicit counterexample.
Here the listed seed itself generates infinitely many larger counterexamples. -/
open OMA.S_oeis_a281508

/-- Decimal reversal commutes with making two disjoint copies of a digit block. -/
private theorem reverse_copies (n k : ℕ) (hn : 0 < n) (hk : (Nat.digits 10 n).length ≤ k) :
    reverseDigits ((10 ^ k + 1) * n) = (10 ^ k + 1) * reverseDigits n := by
  have loop (fuel x acc : ℕ) (h : (Nat.digits 10 x).length ≤ fuel) :
      reverseDigits.loop fuel x acc =
        Nat.ofDigits 10 (Nat.digits 10 x).reverse + 10 ^ (Nat.digits 10 x).length * acc := by
    induction fuel generalizing x acc with
    | zero =>
      have nil := List.length_eq_zero_iff.mp (by omega : (Nat.digits 10 x).length = 0)
      simp [nil, reverseDigits.loop]
    | succ f ih =>
      by_cases hx : x = 0
      · simp [hx, reverseDigits.loop]
      · rw [Nat.digits_eq_cons_digits_div (by decide : 1 < 10) hx] at h ⊢
        simp only [List.length_cons, Nat.ofDigits_reverse_cons, pow_succ]
        rw [reverseDigits.loop, if_neg hx, ih _ _ (by simpa using h)]
        ring
  have rev (x : ℕ) : reverseDigits x = Nat.ofDigits 10 (Nat.digits 10 x).reverse := by
    change reverseDigits.loop _ _ _ = _
    rw [loop, Nat.mul_zero, Nat.add_zero]
    by_cases h : x = 0
    · simp [h]
    · rw [Nat.length_digits 10 x (by decide) h, Nat.log2_eq_log_two]
      exact Nat.add_le_add_right (Nat.log_anti_left (by decide) (by decide)) _
  let l := Nat.digits 10 n
  have length_eq : l.length + (k - l.length) = k := by dsimp [l]; omega
  have split := Nat.digits_append_zeroes_append_digits (b := 10) (m := n) (n := n)
    (k := k-l.length) (by decide) hn
  change l ++ List.replicate (k - l.length) 0 ++ l = _ at split
  rw [length_eq] at split
  rw [rev, rev, show (10^k+1)*n = n + 10^k*n by ring, ← split]
  simp only [List.reverse_append, List.reverse_replicate, Nat.ofDigits_append,
    List.length_reverse, List.length_replicate, Nat.ofDigits_replicate_zero, zero_add]
  change Nat.ofDigits 10 l.reverse + 10^l.length *
    (10^(k-l.length) * Nat.ofDigits 10 l.reverse) = _
  rw [← Nat.mul_assoc, ← pow_add, length_eq]
  ring

/-- Every positive seed has arbitrarily widely spaced copies with the same first-hit time. -/
private theorem persistence (d n : ℕ) (hn : 0 < n) (h : reaches d n) :
    ∃ K : ℕ, ∀ k ≥ K, reaches d ((10 ^ k + 1) * n) := by
  induction d generalizing n with
  | zero =>
    refine ⟨(Nat.digits 10 n).length, fun k hk => ?_⟩
    exact (reverse_copies n k hn hk).trans (congrArg ((10^k+1) * ·) h)
  | succ d ih =>
    obtain ⟨hne, rest⟩ := h
    obtain ⟨K, hK⟩ := ih (n + reverseDigits n) (by omega) rest
    refine ⟨max (Nat.digits 10 n).length K, fun k hk => ?_⟩
    have eqR := reverse_copies n k hn ((le_max_left _ _).trans hk)
    constructor
    · rw [eqR]
      exact fun he => hne (Nat.eq_of_mul_eq_mul_left (by positivity) he)
    · rw [eqR, ← Nat.mul_add]
      exact hK k ((le_max_right _ _).trans hk)

private def advance : ℕ → ℕ → Option ℕ
  | 0, n => some n
  | d + 1, n =>
    let r := reverseDigits n
    if r = n then none else advance d (n + r)

private theorem advance_sound {d k n m : ℕ} (hm : advance d n = some m) (hr : reaches k m) :
    reaches (d + k) n := by
  induction d generalizing n with
  | zero =>
    simp only [advance, Option.some.injEq] at hm
    subst m
    simpa using hr
  | succ d ih =>
    simp only [advance] at hm
    split at hm
    · contradiction
    · rw [Nat.succ_add]
      exact ⟨‹_›, ih hm⟩

/-- The last seed listed by OEIS A281508, checked in short batches. -/
private theorem listed_seed : reaches 261 1999291987030606810 := by
  refine advance_sound (d := 8) (k := 253) (m := 581014717313707510075) ?_ ?_
  · decide +kernel
  refine advance_sound (d := 8) (k := 245) (m := 64682188086868988128636) ?_ ?_
  · decide +kernel
  refine advance_sound (d := 8) (k := 237) (m := 33734446452356315564434822) ?_ ?_
  · decide +kernel
  refine advance_sound (d := 8) (k := 229) (m := 10090686690685555859866870909) ?_ ?_
  · decide +kernel
  refine advance_sound (d := 8) (k := 221) (m := 17056937422662903091661248386517) ?_ ?_
  · decide +kernel
  refine advance_sound (d := 8) (k := 213) (m := 89752287712250666467604122867325788) ?_ ?_
  · decide +kernel
  refine advance_sound (d := 8) (k := 205) (m := 146308195983514681599409642439959081264) ?_ ?_
  · decide +kernel
  refine advance_sound (d := 8) (k := 197) (m := 176393346051256060282028216065115964239476) ?_ ?_
  · decide +kernel
  refine advance_sound (d := 8) (k := 189) (m := 459445393002933431539372945134328200404543854) ?_ ?_
  · decide +kernel
  refine advance_sound (d := 8) (k := 181) (m := 1316539387709810329906373483608824008918773045513) ?_ ?_
  · decide +kernel
  refine advance_sound (d := 8) (k := 173) (m := 4137238074910604318399413223139037233071084807328403) ?_ ?_
  · decide +kernel
  refine advance_sound (d := 8) (k := 165) (m := 1133456961445671452249213172172302052253086554059654440) ?_ ?_
  · decide +kernel
  refine advance_sound (d := 8) (k := 157) (m := 104588564243768615648771195910958226793661577833255499539) ?_ ?_
  · decide +kernel
  refine advance_sound (d := 8) (k := 149) (m := 377270255259572539181021837102202838021072035374962442082772) ?_ ?_
  · decide +kernel
  refine advance_sound (d := 8) (k := 141) (m := 159683379952833361400284450805499350804448200526333715997448595) ?_ ?_
  · decide +kernel
  refine advance_sound (d := 8) (k := 133) (m := 665309342450697162546758351205695607502043967645162687154242913456) ?_ ?_
  · decide +kernel
  refine advance_sound (d := 8) (k := 125) (m := 864056551640675644014902896710016535610017589299510446575937254561457) ?_ ?_
  · decide +kernel
  refine advance_sound (d := 8) (k := 117) (m := 1118877837000021435194936732070962621225379070226640591533129999648787721) ?_ ?_
  · decide +kernel
  refine advance_sound (d := 8) (k := 109) (m := 1782498365075946595675734262766944647929737439777162447467596649471463804296) ?_ ?_
  · decide +kernel
  refine advance_sound (d := 8) (k := 101) (m := 8564491055012439365190680209723011911503151092103170010969914738342215500954647) ?_ ?_
  · decide +kernel
  refine advance_sound (d := 8) (k := 93) (m := 9106813575498803602842471251244227555619889166657124421611831482173077956742196909) ?_ ?_
  · decide +kernel
  refine advance_sound (d := 8) (k := 85) (m := 17941092634763093330719641371878492680713211113180763058770731578080343893774262802596) ?_ ?_
  · decide +kernel
  refine advance_sound (d := 8) (k := 77) (m := 88014573074867728428033035250553983327562974448036571239045495352933972493775847126541088) ?_ ?_
  · decide +kernel
  refine advance_sound (d := 8) (k := 69) (m := 176575480610906406971110086758288055281274696600560736318255988295658100118070350912608357576) ?_ ?_
  · decide +kernel
  refine advance_sound (d := 8) (k := 61) (m := 448771394250719128881647748562519773260800091556655090998162376816364747747178822017152493176744) ?_ ?_
  · decide +kernel
  refine advance_sound (d := 8) (k := 53) (m := 723574024706324029740180895992273414697717257596374695642718786514471200697982047920324596421575217) ?_ ?_
  · decide +kernel
  refine advance_sound (d := 8) (k := 45) (m := 318937279126782482694051100893287688868579162834145541449162974768886793289101149396295177721081640902) ?_ ?_
  · decide +kernel
  refine advance_sound (d := 8) (k := 37) (m := 169847019994455127496383956911299755307253066557642827246755671351712556993110748394693720554500020638961) ?_ ?_
  · decide +kernel
  refine advance_sound (d := 8) (k := 29) (m := 19765239228859295265784991588497340178003705047510160880720146505063018719348947861885975515930688218435678) ?_ ?_
  · decide +kernel
  refine advance_sound (d := 8) (k := 21) (m := 44025777144062417073935837554723404643734248733745661067007754624774244833650323845572863936971336934287642044) ?_ ?_
  · decide +kernel
  refine advance_sound (d := 8) (k := 13) (m := 88579840900631679501086419520091426316812893429991832404830522819993430920860472409101492468910508514600893907488) ?_ ?_
  · decide +kernel
  refine advance_sound (d := 8) (k := 5) (m := 176168011146878291137283083246054468745198346628660226969933996973195791574399144776445074248037273109287973011086276) ?_ ?_
  · decide +kernel
  refine advance_sound (d := 5) (k := 0) (m := 44562665878976437622437848976653870388884783662598425855963436955852489526638748888307835667984873422673467987856626544) ?_ ?_
  · decide +kernel
  change reverseDigits 44562665878976437622437848976653870388884783662598425855963436955852489526638748888307835667984873422673467987856626544 = _
  decide +kernel

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a281508.main) := by
  intro bound
  obtain ⟨K, hK⟩ := persistence 261 1999291987030606810 (by decide) listed_seed
  apply bound _ _ (hK K le_rfl)
  have : 0 < 10^K := pow_pos (by decide) K
  omega
