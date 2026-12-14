import OMAReductions.R_oeis_a067843_R1_H2_R1_H3_R3

namespace OMA.P_oeis_a067843_R1_H2_R1_H3_R3_H2

open Finset

private def P130List : List ℕ :=
  [5, 19, 23, 29, 43, 47, 53, 67, 71, 73, 97, 101, 139, 149, 163, 167, 173, 191, 193, 197, 211, 239, 241, 263, 269, 283, 293, 307, 311, 313, 317, 331, 337, 359, 379, 383, 389, 409, 431, 433, 457, 461, 479, 499, 503, 509, 523, 547, 557, 571, 577, 599, 601, 619, 643, 647, 653, 673, 677, 691, 701, 719, 739, 743, 769, 773, 787, 797, 811, 821, 839, 859, 863, 883, 887, 907, 911, 937, 941, 983, 1009, 1013, 1031, 1033, 1051, 1061, 1103, 1109, 1123, 1129, 1151, 1153, 1171, 1181, 1201, 1223, 1229, 1249, 1277, 1291, 1297, 1301, 1319, 1321, 1367, 1373, 1439, 1459, 1483, 1487, 1489, 1493, 1511, 1531, 1559, 1579, 1583, 1607, 1609, 1613, 1627, 1637, 1657, 1699, 1709, 1723, 1733, 1747, 1753, 1777]

private def P130 : Finset ℕ := P130List.toFinset

private def isStrictInc : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => decide (a < b) && isStrictInc (b :: rest)

private lemma isStrictInc_pairwise :
    ∀ L : List ℕ, isStrictInc L = true → L.Pairwise (· < ·)
  | [], _ => List.Pairwise.nil
  | [_], _ => List.pairwise_singleton _ _
  | a :: b :: rest, h => by
      simp only [isStrictInc, Bool.and_eq_true, decide_eq_true_eq] at h
      have htail := isStrictInc_pairwise (b :: rest) h.2
      refine List.Pairwise.cons ?_ htail
      intro x hx
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact h.1
      · exact lt_trans h.1 ((List.pairwise_cons.mp htail).1 x hx)

private lemma hP_inc : isStrictInc P130List = true := by decide +kernel

private lemma hP_nodup : P130List.Nodup :=
  (isStrictInc_pairwise P130List hP_inc).imp (fun h => ne_of_lt h)

private lemma hP_len : P130List.length = 130 := by decide +kernel

private lemma hP_card : P130.card = 130 := by
  rw [P130, List.toFinset_card_of_nodup hP_nodup, hP_len]

private def allBounds : List ℕ → Bool
  | [] => true
  | q :: rest => decide (2 ≤ q) && decide (q ≤ 1777) && allBounds rest

private lemma allBounds_sound :
    ∀ L : List ℕ, allBounds L = true → ∀ q ∈ L, 2 ≤ q ∧ q ≤ 1777
  | [], _, _, h => by simp at h
  | a :: rest, h, q, hq => by
      simp only [allBounds, Bool.and_eq_true, decide_eq_true_eq] at h
      simp only [List.mem_cons] at hq
      rcases hq with rfl | hq
      · exact h.1
      · exact allBounds_sound rest h.2 q hq

private lemma hP_allBounds : allBounds P130List = true := by decide +kernel

private lemma hP_bounds : ∀ q ∈ P130List, 2 ≤ q ∧ q ≤ 1777 :=
  allBounds_sound P130List hP_allBounds

private def smallDivs : List ℕ := [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41]

private def isAdmissibleMod (k : ℕ) : Bool :=
  let r := k % 24
  r == 1 || r == 5 || r == 19 || r == 23

private def checkOne (k : ℕ) : Bool :=
  decide (k ≤ 1) || !isAdmissibleMod k || decide (k ∈ P130List) ||
    smallDivs.any (fun d => decide (2 ≤ d) && decide (d < k) && decide (k % d = 0))

private def checkRange : ℕ → ℕ → Bool
  | _, 0 => true
  | start, len + 1 => checkOne start && checkRange (start + 1) len

private lemma checkRange_sound :
    ∀ (len start k : ℕ), checkRange start len = true →
      start ≤ k → k < start + len → checkOne k = true
  | 0, _, _, _, hlo, hhi => by omega
  | len + 1, start, k, h, hlo, hhi => by
      simp only [checkRange, Bool.and_eq_true] at h
      by_cases hEq : k = start
      · subst hEq; exact h.1
      · exact checkRange_sound len (start + 1) k h.2 (by omega) (by omega)

private lemma hchk0 : checkRange 0 300 = true := by decide +kernel
private lemma hchk1 : checkRange 300 300 = true := by decide +kernel
private lemma hchk2 : checkRange 600 300 = true := by decide +kernel
private lemma hchk3 : checkRange 900 300 = true := by decide +kernel
private lemma hchk4 : checkRange 1200 300 = true := by decide +kernel
private lemma hchk5 : checkRange 1500 278 = true := by decide +kernel

private lemma hP_complete {p : ℕ} (hp : p.Prime)
    (hmod : p % 24 ∈ ({1, 5, 19, 23} : Finset ℕ)) (hle : p ≤ 1777) :
    p ∈ P130List := by
  have hchk : checkOne p = true := by
    if h0 : p < 300 then exact checkRange_sound 300 0 p hchk0 (by omega) h0
    else if h1 : p < 600 then exact checkRange_sound 300 300 p hchk1 (by omega) h1
    else if h2 : p < 900 then exact checkRange_sound 300 600 p hchk2 (by omega) h2
    else if h3 : p < 1200 then exact checkRange_sound 300 900 p hchk3 (by omega) h3
    else if h4 : p < 1500 then exact checkRange_sound 300 1200 p hchk4 (by omega) h4
    else exact checkRange_sound 278 1500 p hchk5 (by omega) (by omega)
  have hgt1 : ¬ p ≤ 1 := by have := hp.two_le; omega
  have hadm : isAdmissibleMod p = true := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmod
    unfold isAdmissibleMod
    rcases hmod with h | h | h | h <;> simp [h]
  simp only [checkOne, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq,
    List.any_eq_true, Bool.and_eq_true, hgt1, hadm, false_or, Bool.true_eq_false] at hchk
  rcases hchk with hmem | ⟨d, _, ⟨hd2, hdlt⟩, hdmod⟩
  · exact hmem
  · exfalso
    have hdvd : d ∣ p := Nat.dvd_of_mod_eq_zero hdmod
    rcases hp.eq_one_or_self_of_dvd d hdvd with h1 | hself <;> omega

private def predList : List ℕ := P130List.map (fun p : ℕ => p - 1)

private lemma hP_prod_nat : P130List.prod < 2 * predList.prod := by decide +kernel

private def f (p : ℕ) : ℚ := (p : ℚ) / ((p : ℚ) - 1)

private lemma f_ge_one {a : ℕ} (ha : 2 ≤ a) : 1 ≤ f a := by
  unfold f
  have h1 : (0 : ℚ) < (a : ℚ) - 1 := by
    have : (2 : ℚ) ≤ (a : ℚ) := by exact_mod_cast ha
    linarith
  rw [one_le_div h1]
  linarith

private lemma f_antitone {a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) : f b ≤ f a := by
  unfold f
  have haq : (2 : ℚ) ≤ (a : ℚ) := by exact_mod_cast ha
  have habq : (a : ℚ) ≤ (b : ℚ) := by exact_mod_cast hab
  have ha1 : (0 : ℚ) < (a : ℚ) - 1 := by linarith
  have hb1 : (0 : ℚ) < (b : ℚ) - 1 := by linarith
  rw [div_le_div_iff₀ hb1 ha1]
  nlinarith

private lemma prod_P130_lt_two : (∏ q ∈ P130, f q) < 2 := by
  have hnum : (∏ q ∈ P130, (q : ℚ)) = (P130List.prod : ℚ) := by
    rw [P130, List.prod_toFinset (f := fun q : ℕ => (q : ℚ)) hP_nodup]
    exact (Nat.cast_list_prod P130List).symm
  have hden_eq : (∏ q ∈ P130, ((q : ℚ) - 1)) = (predList.prod : ℚ) := by
    have hcongr : (∏ q ∈ P130, ((q : ℚ) - 1)) = ∏ q ∈ P130, ((q - 1 : ℕ) : ℚ) := by
      refine Finset.prod_congr rfl fun q hq => ?_
      have hq2 : 2 ≤ q := (hP_bounds q (List.mem_toFinset.mp hq)).1
      rw [Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]
    rw [hcongr, P130, List.prod_toFinset (f := fun q : ℕ => ((q - 1 : ℕ) : ℚ)) hP_nodup, predList]
    rw [show (fun q : ℕ => ((q - 1 : ℕ) : ℚ)) = (Nat.cast : ℕ → ℚ) ∘ (fun p : ℕ => p - 1) from rfl,
      ← List.map_map]
    exact (Nat.cast_list_prod (P130List.map (fun p : ℕ => p - 1))).symm
  have hden_pos : (0 : ℚ) < (predList.prod : ℚ) := by
    have hpos_nat : 0 < predList.prod := by
      apply List.prod_pos
      intro x hx
      rw [predList, List.mem_map] at hx
      obtain ⟨q, hq, rfl⟩ := hx
      have := (hP_bounds q hq).1
      omega
    exact_mod_cast hpos_nat
  have hprod : (∏ q ∈ P130, f q) = (∏ q ∈ P130, (q : ℚ)) / (∏ q ∈ P130, ((q : ℚ) - 1)) := by
    unfold f
    rw [Finset.prod_div_distrib]
  rw [hprod, hnum, hden_eq, div_lt_iff₀ hden_pos]
  have hnat : (P130List.prod : ℚ) < (2 : ℚ) * (predList.prod : ℚ) := by
    exact_mod_cast hP_prod_nat
  exact hnat

private lemma eq_inter_union_sdiff {α : Type*} [DecidableEq α] (A B : Finset α) :
    A = (A ∩ B) ∪ (A \ B) := by
  ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto

theorem main_proof : OMA.R_oeis_a067843_R1_H2_R1_H3_R3.H2 := by
  intro S hprime hmod hcard
  have hS_split : (∏ p ∈ S, f p) = (∏ p ∈ S ∩ P130, f p) * (∏ p ∈ S \ P130, f p) := by
    rw [← Finset.prod_union (Finset.disjoint_sdiff_inter S P130).symm]
    exact congrArg (fun T => ∏ p ∈ T, f p) (eq_inter_union_sdiff S P130)
  have hP_split : (∏ q ∈ P130, f q) = (∏ q ∈ S ∩ P130, f q) * (∏ q ∈ P130 \ S, f q) := by
    rw [Finset.inter_comm S P130, ← Finset.prod_union (Finset.disjoint_sdiff_inter P130 S).symm]
    exact congrArg (fun T => ∏ q ∈ T, f q) (eq_inter_union_sdiff P130 S)
  have hcard_le : (S \ P130).card ≤ (P130 \ S).card := by
    have h1 : (S ∩ P130).card + (S \ P130).card = S.card :=
      Finset.card_inter_add_card_sdiff S P130
    have h2 : (P130 ∩ S).card + (P130 \ S).card = P130.card :=
      Finset.card_inter_add_card_sdiff P130 S
    rw [Finset.inter_comm P130 S, hP_card] at h2
    linarith only [h1, h2, hcard]
  have hB : (∏ p ∈ S \ P130, f p) ≤ (f 1777) ^ (S \ P130).card := by
    calc (∏ p ∈ S \ P130, f p)
        ≤ ∏ _p ∈ S \ P130, f 1777 := by
          refine Finset.prod_le_prod (fun p hp => ?_) (fun p hp => ?_)
          · exact le_trans zero_le_one (f_ge_one (hprime p (Finset.mem_sdiff.mp hp).1).two_le)
          · have hpS := (Finset.mem_sdiff.mp hp).1
            have hpNot := (Finset.mem_sdiff.mp hp).2
            have hpGt : 1777 < p := by
              by_contra hle
              exact hpNot (List.mem_toFinset.mpr (hP_complete (hprime p hpS) (hmod p hpS) (by omega)))
            exact f_antitone (by decide : 2 ≤ 1777) (by omega)
      _ = (f 1777) ^ (S \ P130).card := by rw [Finset.prod_const]
  have hC : (f 1777) ^ (P130 \ S).card ≤ ∏ q ∈ P130 \ S, f q := by
    calc (f 1777) ^ (P130 \ S).card
        = ∏ _q ∈ P130 \ S, f 1777 := by rw [Finset.prod_const]
      _ ≤ ∏ q ∈ P130 \ S, f q := by
          refine Finset.prod_le_prod (fun _ _ => le_trans zero_le_one (f_ge_one (by decide : 2 ≤ 1777))) (fun q hq => ?_)
          have hqP := List.mem_toFinset.mp (Finset.mem_sdiff.mp hq).1
          have hqb := hP_bounds q hqP
          exact f_antitone hqb.1 hqb.2
  have hpow : (f 1777) ^ (S \ P130).card ≤ (f 1777) ^ (P130 \ S).card :=
    pow_le_pow_right₀ (f_ge_one (by decide : 2 ≤ 1777)) hcard_le
  have hA_nonneg : 0 ≤ ∏ p ∈ S ∩ P130, f p :=
    Finset.prod_nonneg fun p hp =>
      le_trans zero_le_one (f_ge_one (hprime p (Finset.mem_inter.mp hp).1).two_le)
  have hle_P : (∏ p ∈ S, f p) ≤ (∏ q ∈ P130, f q) := by
    rw [hS_split, hP_split]
    exact mul_le_mul_of_nonneg_left (le_trans hB (le_trans hpow hC)) hA_nonneg
  exact lt_of_le_of_lt hle_P prod_P130_lt_two

end OMA.P_oeis_a067843_R1_H2_R1_H3_R3_H2

theorem OMA.solution : OMA.R_oeis_a067843_R1_H2_R1_H3_R3.H2 :=
  OMA.P_oeis_a067843_R1_H2_R1_H3_R3_H2.main_proof
