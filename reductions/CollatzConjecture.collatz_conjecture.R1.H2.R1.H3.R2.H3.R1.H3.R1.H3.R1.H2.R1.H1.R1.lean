import OMAReductions.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R2_H3_R1_H3_R1_H3_R1_H2_R1

-- Reduction CollatzConjecture.collatz_conjecture.R1.H2.R1.H3.R2.H3.R1.H3.R1.H3.R1.H2.R1.H1.R1 of step CollatzConjecture.collatz_conjecture.R1.H2.R1.H3.R2.H3.R1.H3.R1.H3.R1.H2.R1.H1

/-!
# Mod-2^20 affine stopping-time sieve for R1.H2.R1.H3.R2.H3.R1.H3.R1.H3.R1.H2.R1.H1 (18.63% elimination)

The 540 surviving classes modulo `65536 = 2 ^ 16` of `H1` lift to `8640` classes modulo
`2 ^ 20 = 1048576`. A kernel-checked affine descent scan (`affineDesc r0 34 1048576 r0`) proves
that `1610` of the `8640` lifts (`18.63%`) satisfy `collatzStep^[s] n < n` within at most 32
steps for all `q ≥ 0` (`n = 1048576 * q + r0`), closing those classes outright. The `7030`
surviving lifts are packed as bitmasks across four balanced hypotheses `H1`..`H4`
(1789 + 1729 + 1755 + 1757 = 7030).
-/

namespace OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R2_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1

open CollatzConjecture

def H1 : Prop :=
  ∀ n k : ℕ,
    600000 ≤ n →
    let j := ([27,319,927,1127,1583,2047,2751,3099,3631,4095,4583,5055,5479,6143,6767,7271,8039,8295,8679,9063,9287,9775,10311,10943,11291,12135,12315,12911,13247,14183,14695,15387,16063,16487,16943,17407,18247,18503,19055,19455,19815,20383,20703,21319,21531,22375,22847,23551,23911,24479,24799,25063,25535,26159,26727,27247,27583,28007,28575,28743,29295,29695,30055,30719,31131,31591,32063,32671,32871,33471,33791,34351,34919,35303,35687,35943,36711,37087,37703,37991,38591,39015,39783,40295,40863,41031,41519,41887,42055,43007,43419,44031,44391,44991,45543,45927,46183,46783,47463,48127,48539,49151,49471,50023,50203,51015,51559,52039,52327,52927,53471,53951,54271,55143,55399,55919,56679,57191,57371,57831,58215,58439,59207,59711,60263,60519,61039,61439,61927,62311,62567,63423,63847,64359,65215] : List ℕ).idxOf (n % 65536);
    j < 135 →
    Nat.testBit 0xfffff7ffbbb82eee7fffeffffffbfffffffb7ffff7ffff7fbb8bb8bbf7ff5ddcddc5f7ffffffeee2efffffffffffdfffdfffe2eeffffff7ffffebb8bffefffffbb8bffffbbb8f7ff1777dc5dfffffeff8bbbbffffffefbffffffffff7717e2eeee2e771717771777eee2ee2ebb8bfdffbb8bdc5dffffffffffdf7177ffffff7fff7fffffffbfe2ee2eeeeee2bbb8ff7fe2eeffffefff7717dffffffff7ff7177ffbffffffffffdffff7fe2eef7ffffff2eeefff7dffffffbbb8be2eefbffffef71775ddcbfffffffbbb8bbb8ffefdc5dff7f5ddcfeffee2edc5dfffffbffffff5ddcffff7ffffffeddc51777fffebbb8ee2efffdffff7717fffffffdffffdc5dfffdfffffffffffeffefb8bbff7f (j * 16 + n / 65536 % 16) = true →
    5948 ≤ k →
    collatzStep^[k] n = n →
    let e := ((Finset.range k).filter (fun i => collatzStep^[i] n % 2 = 0)).card
    let o := ((Finset.range k).filter (fun i => collatzStep^[i] n % 2 = 1)).card
    2301 ≤ o → 3647 ≤ e → 1054 * o < 665 * e → 1636 * e < 2593 * o →
    3 ^ o < 2 ^ e → 2 ^ e * n ^ o ≤ (3 * n + 1) ^ o → ∃ i : ℕ, collatzStep^[i] n < n

def H2 : Prop :=
  ∀ n k : ℕ,
    600000 ≤ n →
    let j := ([71,487,959,1343,1863,2151,2919,3175,3775,4123,4719,5119,5679,6171,6847,7527,8127,8415,8751,9151,9535,10087,10343,11111,11367,12191,12359,12991,13311,14335,14959,15463,16231,16607,17087,17435,18279,18535,19271,19483,20015,20415,20799,21351,21607,22463,23087,23579,24111,24511,24895,25135,25627,26471,26943,27327,27647,28207,28607,28895,29375,29723,30255,30823,31279,31679,32103,32767,32991,33639,33819,34663,35135,35439,35775,36199,36767,37183,37823,38111,38759,39231,39871,40347,40895,41279,41663,41919,42087,43079,43495,44059,44591,45055,45615,46015,46303,46951,47515,48231,48831,49179,49711,50079,50247,51047,51687,52159,52543,53095,53567,54087,54299,55231,55615,56255,56731,57247,57567,57903,58303,58687,59239,59751,60351,60735,61119,61467,61999,62399,62687,63487,63899,64511,65383] : List ℕ).idxOf (n % 65536);
    j < 135 →
    Nat.testBit 0xfffffffffdffffffdfff77717177ddc5e2eefeff7771ffffffffbb8bffffffff1777fff7ddc5fffdff7f2eeeddc5ffffff7fffffbb8bfffd8bbbb8bb77171777fdffbbb8e2eeefffddc5feffdc5d2eeeee2effffee2ebbb87177feffee2efffff7ffffefbfffbbb8c5ddffff7717bb8bbfffffffffffbfffffff8bbb2eeeffbffffeffffffffffffe2eeb8bbbbb8ddc5ddc51777feffbb8bb8bbddc5ffffff7f2eeeffffffffffeffffffffffff7e2eebbb8feffddc5fffb2eee7717fff7ffff2eeeddc5fffbffffffffbb8bfffbddc57177ffff7771ffeffff7dc5dffeffffebbb8ffffb8bbfefffffe77717717ff7f2eeeff7ffffefffdddc5bb8b2eeeffff8bbbfffdb8bb7717ffbfbbb87fff (j * 16 + n / 65536 % 16) = true →
    5948 ≤ k →
    collatzStep^[k] n = n →
    let e := ((Finset.range k).filter (fun i => collatzStep^[i] n % 2 = 0)).card
    let o := ((Finset.range k).filter (fun i => collatzStep^[i] n % 2 = 1)).card
    2301 ≤ o → 3647 ≤ e → 1054 * o < 665 * e → 1636 * e < 2593 * o →
    3 ^ o < 2 ^ e → 2 ^ e * n ^ o ≤ (3 * n + 1) ^ o → ∃ i : ℕ, collatzStep^[i] n < n

def H3 : Prop :=
  ∀ n k : ℕ,
    600000 ≤ n →
    let j := ([103,703,1023,1383,1895,2459,3007,3391,3943,4167,4935,5147,5991,6367,7167,7579,8191,8511,8895,9215,9575,10143,10599,11199,11583,12223,12607,13127,13415,14559,15039,15679,16319,16703,17255,17895,18335,18791,19303,19559,20159,20479,20967,21439,21863,22527,23151,23655,24255,24575,24935,25279,25919,26623,26983,27463,27751,28271,28671,28991,29511,29799,30399,30943,31343,31743,32447,32795,33127,33695,33895,34719,35175,35519,35839,36399,36863,37351,37887,38247,38911,39323,39935,40639,40959,41319,41799,41983,42543,43327,43711,44135,44655,45127,45759,46079,46439,47103,47727,48447,48999,49223,49855,50111,50279,51199,51823,52223,52583,53151,53735,54119,54631,55295,55655,56319,56879,57279,57663,58047,58367,58727,59391,59803,60415,60775,61287,61511,62063,62463,62823,63711,64111,64615,65471] : List ℕ).idxOf (n % 65536);
    j < 135 →
    Nat.testBit 0x7771fffeffbf1777fff7bfffeee2bffffffffffffffffdffffffbbb8e2ee1777fefffffb7177ffff1777ffffbbb8b8bb5ddcfff7bbb8e2eefffbffff7177fffddfffb8bbffffffeffffbffff1777fbffe2eeffff8bbbfffff7ff7771fdffdc5dbb8be2eeffffdc5dffffbbb8dc5dbfffffffdfffffffff7ffeffdc5de2eedfffee2ee2eedc5d1777feffffffffffff7fbb8bee2e7771ffffffff7177ee2e2eeef7ffffffbfffff7fdc5dffffbb8bffbfefffffdffbfffffffdffffffffefffbf5ddcdc5ddc5dddc5fffbbffffeffc5dd77717771ffef2eeebfff7717c5dd7717ff7fbb8bbb8bfffdffffc5ddfffffbffffff2eee7fffffffbfff5ddcffffb8bbffbfe2eeffff77712eeeffff1777 (j * 16 + n / 65536 % 16) = true →
    5948 ≤ k →
    collatzStep^[k] n = n →
    let e := ((Finset.range k).filter (fun i => collatzStep^[i] n % 2 = 0)).card
    let o := ((Finset.range k).filter (fun i => collatzStep^[i] n % 2 = 1)).card
    2301 ≤ o → 3647 ≤ e → 1054 * o < 665 * e → 1636 * e < 2593 * o →
    3 ^ o < 2 ^ e → 2 ^ e * n ^ o ≤ (3 * n + 1) ^ o → ∃ i : ℕ, collatzStep^[i] n < n

def H4 : Prop :=
  ∀ n k : ℕ,
    600000 ≤ n →
    let j := ([223,871,1051,1511,1951,2535,3071,3431,3999,4415,4967,5223,6079,6463,7195,7727,8219,8603,9031,9243,9703,10239,10651,11263,11623,12287,12847,13159,13871,14655,15359,15719,16383,16795,17343,17967,18431,18843,19391,19775,20327,20551,21183,21503,22063,22631,23487,23871,24423,24603,24987,25447,25959,26695,27035,27495,27967,28519,28699,29159,29543,29919,30567,31039,31423,31847,32615,32839,33327,33727,34279,34815,35227,35655,35867,36463,36935,37567,37915,38447,38939,39471,39963,40807,40987,41371,41831,42011,42855,43367,43879,44351,44903,45375,45895,46107,46639,47131,47975,48487,49087,49375,49991,50175,50735,51303,51903,52251,52783,53247,53807,54207,54831,55323,55855,56423,57023,57343,57703,58183,58395,58927,59495,60095,60443,60975,61343,61759,62143,62491,63167,63807,64191,65071,65535] : List ℕ).idxOf (n % 65536);
    j < 135 →
    Nat.testBit 0xffff71771777dc5ddfffffbfffffffffddc5efffddc517778bbbffffffbfdc5dfffeffffdfff8bbbfdffbbb8fffffffbee2effff7177ffefe2eeefff7177f7ffbb8bdfff2eeefffe77171777fdffbbb8ff7fffffffffffefffff1777fefffffffffffff7fffdfffffffeddc51777ee2efffddc5dfeff7177fffe7771fff7fefffdffffffddc57717ffffffffff7ffffdeee2bb8bffff7177dfffffffffffeee2bbb8eee2fbffeee21777dfffeee2c5ddb8bbddc5ffefffffbb8beee2fff7bfffb8bb1777fffffff7b8bbe2eeffffdc5dffffc5ddbbb85ddcfffeffffffffffffbfffffffbbb8ffffbfffe2eeffff1777dc5defffeee2bbb88bbbeffffefffffffffffff7bb8bbbb8dc5dfffffffb (j * 16 + n / 65536 % 16) = true →
    5948 ≤ k →
    collatzStep^[k] n = n →
    let e := ((Finset.range k).filter (fun i => collatzStep^[i] n % 2 = 0)).card
    let o := ((Finset.range k).filter (fun i => collatzStep^[i] n % 2 = 1)).card
    2301 ≤ o → 3647 ≤ e → 1054 * o < 665 * e → 1636 * e < 2593 * o →
    3 ^ o < 2 ^ e → 2 ^ e * n ^ o ≤ (3 * n + 1) ^ o → ∃ i : ℕ, collatzStep^[i] n < n

section

private def affineDesc (r0 : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, a, b =>
    if a < 1048576 ∧ b < r0 then true
    else if a % 2 = 1 then false
    else if b % 2 = 0 then affineDesc r0 fuel (a / 2) (b / 2)
    else affineDesc r0 fuel (3 * a) (3 * b + 1)

private lemma affineDesc_sound (r0 fuel a b q : ℕ)
    (h : affineDesc r0 fuel a b = true) :
    ∃ s : ℕ, collatzStep^[s] (a * q + b) < 1048576 * q + r0 := by
  induction fuel generalizing a b with
  | zero => simp [affineDesc] at h
  | succ fuel ih =>
    unfold affineDesc at h
    by_cases hwin : a < 1048576 ∧ b < r0
    · refine ⟨0, ?_⟩
      simp only [Function.iterate_zero, id_eq]
      calc a * q + b ≤ 1048576 * q + b := Nat.add_le_add_right (Nat.mul_le_mul_right q (Nat.le_of_lt hwin.1)) b
        _ < 1048576 * q + r0 := Nat.add_lt_add_left hwin.2 _
    · simp only [hwin, ↓reduceIte] at h
      by_cases ha : a % 2 = 1
      · simp [ha] at h
      · simp only [ha, ↓reduceIte] at h
        have ha2 : a = 2 * (a / 2) := by omega
        by_cases hb : b % 2 = 0
        · simp only [hb, ↓reduceIte] at h
          obtain ⟨s, hlt⟩ := ih (a / 2) (b / 2) h
          have hb2 : b = 2 * (b / 2) := by omega
          have hab : a * q + b = 2 * ((a / 2) * q + b / 2) := by
            conv_lhs => rw [ha2, hb2]
            ring
          have hev : Even (a * q + b) := by rw [Nat.even_iff, hab]; omega
          have hdiv : (a * q + b) / 2 = (a / 2) * q + b / 2 := by
            rw [hab, Nat.mul_div_right _ (by norm_num)]
          refine ⟨s + 1, ?_⟩
          rw [Function.iterate_succ_apply, collatzStep, if_pos hev, hdiv]
          exact hlt
        · simp only [hb, ↓reduceIte] at h
          obtain ⟨s, hlt⟩ := ih (3 * a) (3 * b + 1) h
          have hb2 : b = 2 * (b / 2) + 1 := by omega
          have hab : a * q + b = 2 * ((a / 2) * q + b / 2) + 1 := by
            conv_lhs => rw [ha2, hb2]
            ring
          have hnod : ¬ Even (a * q + b) := by rw [Nat.even_iff, hab]; omega
          have hmul : 3 * (a * q + b) + 1 = (3 * a) * q + (3 * b + 1) := by ring
          refine ⟨s + 1, ?_⟩
          rw [Function.iterate_succ_apply, collatzStep, if_neg hnod, hmul]
          exact hlt

private def checkRowAux (mask off r16 : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | rem + 1, q =>
    (mask.testBit (off + q) || affineDesc (r16 + 65536 * q) 34 1048576 (r16 + 65536 * q)) &&
    checkRowAux mask off r16 rem (q + 1)

private lemma checkRowAux_sound (mask off r16 rem q : ℕ)
    (hchk : checkRowAux mask off r16 rem q = true) :
    ∀ k, k < rem → mask.testBit (off + (q + k)) = true ∨
      affineDesc (r16 + 65536 * (q + k)) 34 1048576 (r16 + 65536 * (q + k)) = true := by
  induction rem generalizing q with
  | zero => intro k hk; omega
  | succ rem ih =>
    simp only [checkRowAux, Bool.and_eq_true, Bool.or_eq_true] at hchk
    rcases hchk with ⟨hhead, htail⟩
    intro k hk
    cases k with
    | zero => simpa using hhead
    | succ k =>
      have hres := ih (q + 1) htail k (by omega)
      simpa [Nat.add_assoc, show q + 1 + k = q + (k + 1) by omega] using hres

private def checkBlockAux (mask : ℕ) : List ℕ → ℕ → Bool
  | [], _ => true
  | r16 :: rs, idx =>
    checkRowAux mask (idx * 16) r16 16 0 &&
    checkBlockAux mask rs (idx + 1)

private lemma checkBlockAux_sound (mask : ℕ) (rs : List ℕ) (idx r16 q : ℕ)
    (hchk : checkBlockAux mask rs idx = true)
    (hmem : r16 ∈ rs) (hq : q < 16) :
    mask.testBit ((idx + rs.idxOf r16) * 16 + q) = true ∨
      affineDesc (r16 + 65536 * q) 34 1048576 (r16 + 65536 * q) = true := by
  induction rs generalizing idx with
  | nil => simp at hmem
  | cons x xs ih =>
    simp only [checkBlockAux, Bool.and_eq_true] at hchk
    rcases hchk with ⟨hhead, htail⟩
    by_cases hrx : r16 = x
    · subst hrx
      have hrow := checkRowAux_sound mask (idx * 16) r16 16 0 hhead q hq
      simpa using hrow
    · have hmem' : r16 ∈ xs := by
        rcases List.mem_cons.mp hmem with h | h
        · exact absurd h hrx
        · exact h
      have hidx : (x :: xs).idxOf r16 = xs.idxOf r16 + 1 := by
        simp [Ne.symm hrx]
      have hsub := ih (idx + 1) htail hmem'
      rw [hidx, show idx + (xs.idxOf r16 + 1) = (idx + 1) + xs.idxOf r16 by omega]
      exact hsub

private lemma chk0 : checkBlockAux 0xfffff7ffbbb82eee7fffeffffffbfffffffb7ffff7ffff7fbb8bb8bbf7ff5ddcddc5f7ffffffeee2efffffffffffdfffdfffe2eeffffff7ffffebb8bffefffffbb8bffffbbb8f7ff1777dc5dfffffeff8bbbbffffffefbffffffffff7717e2eeee2e771717771777eee2ee2ebb8bfdffbb8bdc5dffffffffffdf7177ffffff7fff7fffffffbfe2ee2eeeeee2bbb8ff7fe2eeffffefff7717dffffffff7ff7177ffbffffffffffdffff7fe2eef7ffffff2eeefff7dffffffbbb8be2eefbffffef71775ddcbfffffffbbb8bbb8ffefdc5dff7f5ddcfeffee2edc5dfffffbffffff5ddcffff7ffffffeddc51777fffebbb8ee2efffdffff7717fffffffdffffdc5dfffdfffffffffffeffefb8bbff7f ([27,319,927,1127,1583,2047,2751,3099,3631,4095,4583,5055,5479,6143,6767,7271,8039,8295,8679,9063,9287,9775,10311,10943,11291,12135,12315,12911,13247,14183,14695,15387,16063,16487,16943,17407,18247,18503,19055,19455,19815,20383,20703,21319,21531,22375,22847,23551,23911,24479,24799,25063,25535,26159,26727,27247,27583,28007,28575,28743,29295,29695,30055,30719,31131,31591,32063,32671,32871,33471,33791,34351,34919,35303,35687,35943,36711,37087,37703,37991,38591,39015,39783,40295,40863,41031,41519,41887,42055,43007,43419,44031,44391,44991,45543,45927,46183,46783,47463,48127,48539,49151,49471,50023,50203,51015,51559,52039,52327,52927,53471,53951,54271,55143,55399,55919,56679,57191,57371,57831,58215,58439,59207,59711,60263,60519,61039,61439,61927,62311,62567,63423,63847,64359,65215] : List ℕ) 0 = true := by
  decide +kernel

private lemma chk1 : checkBlockAux 0xfffffffffdffffffdfff77717177ddc5e2eefeff7771ffffffffbb8bffffffff1777fff7ddc5fffdff7f2eeeddc5ffffff7fffffbb8bfffd8bbbb8bb77171777fdffbbb8e2eeefffddc5feffdc5d2eeeee2effffee2ebbb87177feffee2efffff7ffffefbfffbbb8c5ddffff7717bb8bbfffffffffffbfffffff8bbb2eeeffbffffeffffffffffffe2eeb8bbbbb8ddc5ddc51777feffbb8bb8bbddc5ffffff7f2eeeffffffffffeffffffffffff7e2eebbb8feffddc5fffb2eee7717fff7ffff2eeeddc5fffbffffffffbb8bfffbddc57177ffff7771ffeffff7dc5dffeffffebbb8ffffb8bbfefffffe77717717ff7f2eeeff7ffffefffdddc5bb8b2eeeffff8bbbfffdb8bb7717ffbfbbb87fff ([71,487,959,1343,1863,2151,2919,3175,3775,4123,4719,5119,5679,6171,6847,7527,8127,8415,8751,9151,9535,10087,10343,11111,11367,12191,12359,12991,13311,14335,14959,15463,16231,16607,17087,17435,18279,18535,19271,19483,20015,20415,20799,21351,21607,22463,23087,23579,24111,24511,24895,25135,25627,26471,26943,27327,27647,28207,28607,28895,29375,29723,30255,30823,31279,31679,32103,32767,32991,33639,33819,34663,35135,35439,35775,36199,36767,37183,37823,38111,38759,39231,39871,40347,40895,41279,41663,41919,42087,43079,43495,44059,44591,45055,45615,46015,46303,46951,47515,48231,48831,49179,49711,50079,50247,51047,51687,52159,52543,53095,53567,54087,54299,55231,55615,56255,56731,57247,57567,57903,58303,58687,59239,59751,60351,60735,61119,61467,61999,62399,62687,63487,63899,64511,65383] : List ℕ) 0 = true := by
  decide +kernel

private lemma chk2 : checkBlockAux 0x7771fffeffbf1777fff7bfffeee2bffffffffffffffffdffffffbbb8e2ee1777fefffffb7177ffff1777ffffbbb8b8bb5ddcfff7bbb8e2eefffbffff7177fffddfffb8bbffffffeffffbffff1777fbffe2eeffff8bbbfffff7ff7771fdffdc5dbb8be2eeffffdc5dffffbbb8dc5dbfffffffdfffffffff7ffeffdc5de2eedfffee2ee2eedc5d1777feffffffffffff7fbb8bee2e7771ffffffff7177ee2e2eeef7ffffffbfffff7fdc5dffffbb8bffbfefffffdffbfffffffdffffffffefffbf5ddcdc5ddc5dddc5fffbbffffeffc5dd77717771ffef2eeebfff7717c5dd7717ff7fbb8bbb8bfffdffffc5ddfffffbffffff2eee7fffffffbfff5ddcffffb8bbffbfe2eeffff77712eeeffff1777 ([103,703,1023,1383,1895,2459,3007,3391,3943,4167,4935,5147,5991,6367,7167,7579,8191,8511,8895,9215,9575,10143,10599,11199,11583,12223,12607,13127,13415,14559,15039,15679,16319,16703,17255,17895,18335,18791,19303,19559,20159,20479,20967,21439,21863,22527,23151,23655,24255,24575,24935,25279,25919,26623,26983,27463,27751,28271,28671,28991,29511,29799,30399,30943,31343,31743,32447,32795,33127,33695,33895,34719,35175,35519,35839,36399,36863,37351,37887,38247,38911,39323,39935,40639,40959,41319,41799,41983,42543,43327,43711,44135,44655,45127,45759,46079,46439,47103,47727,48447,48999,49223,49855,50111,50279,51199,51823,52223,52583,53151,53735,54119,54631,55295,55655,56319,56879,57279,57663,58047,58367,58727,59391,59803,60415,60775,61287,61511,62063,62463,62823,63711,64111,64615,65471] : List ℕ) 0 = true := by
  decide +kernel

private lemma chk3 : checkBlockAux 0xffff71771777dc5ddfffffbfffffffffddc5efffddc517778bbbffffffbfdc5dfffeffffdfff8bbbfdffbbb8fffffffbee2effff7177ffefe2eeefff7177f7ffbb8bdfff2eeefffe77171777fdffbbb8ff7fffffffffffefffff1777fefffffffffffff7fffdfffffffeddc51777ee2efffddc5dfeff7177fffe7771fff7fefffdffffffddc57717ffffffffff7ffffdeee2bb8bffff7177dfffffffffffeee2bbb8eee2fbffeee21777dfffeee2c5ddb8bbddc5ffefffffbb8beee2fff7bfffb8bb1777fffffff7b8bbe2eeffffdc5dffffc5ddbbb85ddcfffeffffffffffffbfffffffbbb8ffffbfffe2eeffff1777dc5defffeee2bbb88bbbeffffefffffffffffff7bb8bbbb8dc5dfffffffb ([223,871,1051,1511,1951,2535,3071,3431,3999,4415,4967,5223,6079,6463,7195,7727,8219,8603,9031,9243,9703,10239,10651,11263,11623,12287,12847,13159,13871,14655,15359,15719,16383,16795,17343,17967,18431,18843,19391,19775,20327,20551,21183,21503,22063,22631,23487,23871,24423,24603,24987,25447,25959,26695,27035,27495,27967,28519,28699,29159,29543,29919,30567,31039,31423,31847,32615,32839,33327,33727,34279,34815,35227,35655,35867,36463,36935,37567,37915,38447,38939,39471,39963,40807,40987,41371,41831,42011,42855,43367,43879,44351,44903,45375,45895,46107,46639,47131,47975,48487,49087,49375,49991,50175,50735,51303,51903,52251,52783,53247,53807,54207,54831,55323,55855,56423,57023,57343,57703,58183,58395,58927,59495,60095,60443,60975,61343,61759,62143,62491,63167,63807,64191,65071,65535] : List ℕ) 0 = true := by
  decide +kernel

private lemma split_surv16 :
    ∀ r ∈ (([27,71,103,223,319,359,411,487,559,623,703,839,871,927,959,1023] : List ℕ).flatMap (fun r10 => (List.range 64).map (fun t => r10 + 1024 * t))),
      r % 8192 ∉ ([623,1247,1435,1647,1727,1983,2075,2271,2607,2975,3143,3295,3483,3559,3911,4199,4455,4507,5023,5191,5439,5531,5607,5743,5959,6047,6215,6631,6983,7071,7239,7391,7655,7791,8007] : List ℕ) → r % 32768 ∉ ([411,839,1095,2119,4031,4655,6503,7487,10055,10863,11079,11967,12511,14271,14439,14895,15295,15919,16287,16743,16871,17727,17767,18751,20079,20507,21103,21727,22207,22751,22939,23231,23399,24647,24679,25503,25703,26087,26527,27111,30747,31771,32155] : List ℕ) → r ∉ ([359,559,2367,2407,2671,2887,3695,4319,4799,5343,5823,6247,6555,6703,7015,7103,7871,8095,8263,8551,9119,9319,10559,10727,11823,11887,12775,13339,13535,13671,14015,14363,14747,15207,15771,16411,16455,17223,17311,17479,17511,18919,19135,21039,22555,22887,23963,25415,25599,25671,26439,27675,28351,29231,29631,30655,31079,32303,32703,33087,33255,34111,34151,34631,36159,36543,36891,37487,37735,38847,39135,39535,39615,40039,40495,41063,41183,41447,42303,42343,42471,42911,43111,43967,44959,45083,45679,47327,47423,47807,48155,49255,49563,50663,51103,51271,51611,52071,53183,53319,54375,56347,56639,57755,59463,60015,60231,61375,61663,62279,63023,63335,63591,64047,64447,64831,64871,65439] : List ℕ) →
      r ∈ ([27,319,927,1127,1583,2047,2751,3099,3631,4095,4583,5055,5479,6143,6767,7271,8039,8295,8679,9063,9287,9775,10311,10943,11291,12135,12315,12911,13247,14183,14695,15387,16063,16487,16943,17407,18247,18503,19055,19455,19815,20383,20703,21319,21531,22375,22847,23551,23911,24479,24799,25063,25535,26159,26727,27247,27583,28007,28575,28743,29295,29695,30055,30719,31131,31591,32063,32671,32871,33471,33791,34351,34919,35303,35687,35943,36711,37087,37703,37991,38591,39015,39783,40295,40863,41031,41519,41887,42055,43007,43419,44031,44391,44991,45543,45927,46183,46783,47463,48127,48539,49151,49471,50023,50203,51015,51559,52039,52327,52927,53471,53951,54271,55143,55399,55919,56679,57191,57371,57831,58215,58439,59207,59711,60263,60519,61039,61439,61927,62311,62567,63423,63847,64359,65215] : List ℕ) ∨ r ∈ ([71,487,959,1343,1863,2151,2919,3175,3775,4123,4719,5119,5679,6171,6847,7527,8127,8415,8751,9151,9535,10087,10343,11111,11367,12191,12359,12991,13311,14335,14959,15463,16231,16607,17087,17435,18279,18535,19271,19483,20015,20415,20799,21351,21607,22463,23087,23579,24111,24511,24895,25135,25627,26471,26943,27327,27647,28207,28607,28895,29375,29723,30255,30823,31279,31679,32103,32767,32991,33639,33819,34663,35135,35439,35775,36199,36767,37183,37823,38111,38759,39231,39871,40347,40895,41279,41663,41919,42087,43079,43495,44059,44591,45055,45615,46015,46303,46951,47515,48231,48831,49179,49711,50079,50247,51047,51687,52159,52543,53095,53567,54087,54299,55231,55615,56255,56731,57247,57567,57903,58303,58687,59239,59751,60351,60735,61119,61467,61999,62399,62687,63487,63899,64511,65383] : List ℕ) ∨
      r ∈ ([103,703,1023,1383,1895,2459,3007,3391,3943,4167,4935,5147,5991,6367,7167,7579,8191,8511,8895,9215,9575,10143,10599,11199,11583,12223,12607,13127,13415,14559,15039,15679,16319,16703,17255,17895,18335,18791,19303,19559,20159,20479,20967,21439,21863,22527,23151,23655,24255,24575,24935,25279,25919,26623,26983,27463,27751,28271,28671,28991,29511,29799,30399,30943,31343,31743,32447,32795,33127,33695,33895,34719,35175,35519,35839,36399,36863,37351,37887,38247,38911,39323,39935,40639,40959,41319,41799,41983,42543,43327,43711,44135,44655,45127,45759,46079,46439,47103,47727,48447,48999,49223,49855,50111,50279,51199,51823,52223,52583,53151,53735,54119,54631,55295,55655,56319,56879,57279,57663,58047,58367,58727,59391,59803,60415,60775,61287,61511,62063,62463,62823,63711,64111,64615,65471] : List ℕ) ∨ r ∈ ([223,871,1051,1511,1951,2535,3071,3431,3999,4415,4967,5223,6079,6463,7195,7727,8219,8603,9031,9243,9703,10239,10651,11263,11623,12287,12847,13159,13871,14655,15359,15719,16383,16795,17343,17967,18431,18843,19391,19775,20327,20551,21183,21503,22063,22631,23487,23871,24423,24603,24987,25447,25959,26695,27035,27495,27967,28519,28699,29159,29543,29919,30567,31039,31423,31847,32615,32839,33327,33727,34279,34815,35227,35655,35867,36463,36935,37567,37915,38447,38939,39471,39963,40807,40987,41371,41831,42011,42855,43367,43879,44351,44903,45375,45895,46107,46639,47131,47975,48487,49087,49375,49991,50175,50735,51303,51903,52251,52783,53247,53807,54207,54831,55323,55855,56423,57023,57343,57703,58183,58395,58927,59495,60095,60443,60975,61343,61759,62143,62491,63167,63807,64191,65071,65535] : List ℕ) := by
  decide +kernel

private lemma desc_of_cert (n : ℕ)
    (hcert : affineDesc (n % 65536 + 65536 * (n / 65536 % 16)) 34 1048576 (n % 65536 + 65536 * (n / 65536 % 16)) = true) :
    ∃ i : ℕ, collatzStep^[i] n < n := by
  set r0 := n % 65536 + 65536 * (n / 65536 % 16)
  have hr0 : r0 = n % 1048576 := by
    have h1 : n % 1048576 % 65536 = n % 65536 := Nat.mod_mod_of_dvd n ⟨16, by norm_num⟩
    have h2 : n % 1048576 / 65536 = n / 65536 % 16 := by
      rw [show (1048576 : ℕ) = 65536 * 16 by norm_num]
      exact Nat.mod_mul_right_div_self n 65536 16
    dsimp only [r0]
    rw [← h1, ← h2, Nat.mod_add_div]
  obtain ⟨s, hlt⟩ := affineDesc_sound r0 34 1048576 r0 (n / 1048576) hcert
  rw [hr0, Nat.div_add_mod] at hlt
  exact ⟨s, hlt⟩

theorem main : H1 → H2 → H3 → H4 → OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R2_H3_R1_H3_R1_H3_R1_H2_R1.H1 := by
  intro h1 h2 h3 h4 n k hn h1024 h8192 h32768 h65536 hk hcyc e o ho he hlo hhi h32 hbd
  have hlifts : n % 65536 ∈ ([27,71,103,223,319,359,411,487,559,623,703,839,871,927,959,1023] : List ℕ).flatMap (fun r10 => (List.range 64).map (fun t => r10 + 1024 * t)) := by
    refine List.mem_flatMap.2 ⟨n % 1024, h1024, List.mem_map.2 ⟨n % 65536 / 1024, List.mem_range.2 (by omega), ?_⟩⟩
    have hm : n % 65536 % 1024 = n % 1024 := Nat.mod_mod_of_dvd n ⟨64, by norm_num⟩
    omega
  have h8192' : n % 65536 % 8192 ∉ ([623,1247,1435,1647,1727,1983,2075,2271,2607,2975,3143,3295,3483,3559,3911,4199,4455,4507,5023,5191,5439,5531,5607,5743,5959,6047,6215,6631,6983,7071,7239,7391,7655,7791,8007] : List ℕ) := by
    rwa [Nat.mod_mod_of_dvd n (by decide : 8192 ∣ 65536)]
  have h32768' : n % 65536 % 32768 ∉ ([411,839,1095,2119,4031,4655,6503,7487,10055,10863,11079,11967,12511,14271,14439,14895,15295,15919,16287,16743,16871,17727,17767,18751,20079,20507,21103,21727,22207,22751,22939,23231,23399,24647,24679,25503,25703,26087,26527,27111,30747,31771,32155] : List ℕ) := by
    rwa [Nat.mod_mod_of_dvd n (by decide : 32768 ∣ 65536)]
  have hq : n / 65536 % 16 < 16 := Nat.mod_lt _ (by norm_num)
  rcases split_surv16 (n % 65536) hlifts h8192' h32768' h65536 with m0 | m1 | m2 | m3
  · rcases checkBlockAux_sound 0xfffff7ffbbb82eee7fffeffffffbfffffffb7ffff7ffff7fbb8bb8bbf7ff5ddcddc5f7ffffffeee2efffffffffffdfffdfffe2eeffffff7ffffebb8bffefffffbb8bffffbbb8f7ff1777dc5dfffffeff8bbbbffffffefbffffffffff7717e2eeee2e771717771777eee2ee2ebb8bfdffbb8bdc5dffffffffffdf7177ffffff7fff7fffffffbfe2ee2eeeeee2bbb8ff7fe2eeffffefff7717dffffffff7ff7177ffbffffffffffdffff7fe2eef7ffffff2eeefff7dffffffbbb8be2eefbffffef71775ddcbfffffffbbb8bbb8ffefdc5dff7f5ddcfeffee2edc5dfffffbffffff5ddcffff7ffffffeddc51777fffebbb8ee2efffdffff7717fffffffdffffdc5dfffdfffffffffffeffefb8bbff7f _ 0 (n % 65536) (n / 65536 % 16) chk0 m0 hq with hbit | hcert
    · rw [Nat.zero_add] at hbit
      exact h1 n k hn (List.idxOf_lt_length_of_mem m0) hbit hk hcyc ho he hlo hhi h32 hbd
    · exact desc_of_cert n hcert
  · rcases checkBlockAux_sound 0xfffffffffdffffffdfff77717177ddc5e2eefeff7771ffffffffbb8bffffffff1777fff7ddc5fffdff7f2eeeddc5ffffff7fffffbb8bfffd8bbbb8bb77171777fdffbbb8e2eeefffddc5feffdc5d2eeeee2effffee2ebbb87177feffee2efffff7ffffefbfffbbb8c5ddffff7717bb8bbfffffffffffbfffffff8bbb2eeeffbffffeffffffffffffe2eeb8bbbbb8ddc5ddc51777feffbb8bb8bbddc5ffffff7f2eeeffffffffffeffffffffffff7e2eebbb8feffddc5fffb2eee7717fff7ffff2eeeddc5fffbffffffffbb8bfffbddc57177ffff7771ffeffff7dc5dffeffffebbb8ffffb8bbfefffffe77717717ff7f2eeeff7ffffefffdddc5bb8b2eeeffff8bbbfffdb8bb7717ffbfbbb87fff _ 0 (n % 65536) (n / 65536 % 16) chk1 m1 hq with hbit | hcert
    · rw [Nat.zero_add] at hbit
      exact h2 n k hn (List.idxOf_lt_length_of_mem m1) hbit hk hcyc ho he hlo hhi h32 hbd
    · exact desc_of_cert n hcert
  · rcases checkBlockAux_sound 0x7771fffeffbf1777fff7bfffeee2bffffffffffffffffdffffffbbb8e2ee1777fefffffb7177ffff1777ffffbbb8b8bb5ddcfff7bbb8e2eefffbffff7177fffddfffb8bbffffffeffffbffff1777fbffe2eeffff8bbbfffff7ff7771fdffdc5dbb8be2eeffffdc5dffffbbb8dc5dbfffffffdfffffffff7ffeffdc5de2eedfffee2ee2eedc5d1777feffffffffffff7fbb8bee2e7771ffffffff7177ee2e2eeef7ffffffbfffff7fdc5dffffbb8bffbfefffffdffbfffffffdffffffffefffbf5ddcdc5ddc5dddc5fffbbffffeffc5dd77717771ffef2eeebfff7717c5dd7717ff7fbb8bbb8bfffdffffc5ddfffffbffffff2eee7fffffffbfff5ddcffffb8bbffbfe2eeffff77712eeeffff1777 _ 0 (n % 65536) (n / 65536 % 16) chk2 m2 hq with hbit | hcert
    · rw [Nat.zero_add] at hbit
      exact h3 n k hn (List.idxOf_lt_length_of_mem m2) hbit hk hcyc ho he hlo hhi h32 hbd
    · exact desc_of_cert n hcert
  · rcases checkBlockAux_sound 0xffff71771777dc5ddfffffbfffffffffddc5efffddc517778bbbffffffbfdc5dfffeffffdfff8bbbfdffbbb8fffffffbee2effff7177ffefe2eeefff7177f7ffbb8bdfff2eeefffe77171777fdffbbb8ff7fffffffffffefffff1777fefffffffffffff7fffdfffffffeddc51777ee2efffddc5dfeff7177fffe7771fff7fefffdffffffddc57717ffffffffff7ffffdeee2bb8bffff7177dfffffffffffeee2bbb8eee2fbffeee21777dfffeee2c5ddb8bbddc5ffefffffbb8beee2fff7bfffb8bb1777fffffff7b8bbe2eeffffdc5dffffc5ddbbb85ddcfffeffffffffffffbfffffffbbb8ffffbfffe2eeffff1777dc5defffeee2bbb88bbbeffffefffffffffffff7bb8bbbb8dc5dfffffffb _ 0 (n % 65536) (n / 65536 % 16) chk3 m3 hq with hbit | hcert
    · rw [Nat.zero_add] at hbit
      exact h4 n k hn (List.idxOf_lt_length_of_mem m3) hbit hk hcyc ho he hlo hhi h32 hbd
    · exact desc_of_cert n hcert

end

end OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R2_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1
