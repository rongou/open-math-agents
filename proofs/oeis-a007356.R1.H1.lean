import OMAReductions.R_oeis_a007356_R1

-- Step oeis-a007356.R1.H1: hypothesis H1 of reduction oeis-a007356.R1
-- Credit: @pankajarm (maha2)
-- Bit-packed decimal-position witnesses (for P k) and unrolled stride-3 divide-and-conquer digit scan (for not P k).

namespace OMA.Maha2_oeis_a007356_R1_H1

open OMA.S_oeis_a007356

private lemma digits_drop_eq : ∀ (j n : ℕ), 0 < n / 10 ^ j →
    (Nat.digits 10 n).drop j = Nat.digits 10 (n / 10 ^ j)
  | 0, n, _ => by simp
  | j + 1, n, h => by
    have hdiv : n / 10 ^ (j + 1) = (n / 10) / 10 ^ j := by
      rw [pow_succ', Nat.div_div_eq_div_mul]
    have hpos : 0 < n := by
      by_contra h0
      have hn0 : n = 0 := by omega
      subst hn0
      simp at h
    rw [Nat.digits_def' (by decide : 1 < 10) hpos, List.drop_succ_cons]
    rw [hdiv] at h ⊢
    exact digits_drop_eq j (n / 10) h

private lemma digits_drop_eq_all : ∀ (j n : ℕ),
    (Nat.digits 10 n).drop j = Nat.digits 10 (n / 10 ^ j)
  | 0, n => by simp
  | j + 1, n => by
    have hdiv : n / 10 ^ (j + 1) = (n / 10) / 10 ^ j := by
      rw [pow_succ', Nat.div_div_eq_div_mul]
    rw [hdiv]
    cases n with
    | zero => simp
    | succ m =>
      rw [Nat.digits_def' (by decide : 1 < 10) (Nat.succ_pos m), List.drop_succ_cons]
      exact digits_drop_eq_all j ((m + 1) / 10)

private lemma has666_of_div_mod {n j : ℕ} (h : (n / 10 ^ j) % 1000 = 666) :
    [6, 6, 6] <:+: Nat.digits 10 n := by
  set m := n / 10 ^ j with hm_def
  have hm_eq : m = 1000 * (m / 1000) + 666 := by
    have := Nat.div_add_mod m 1000
    omega
  have hm_pos : 0 < m := by omega
  have hm1_pos : 0 < m / 10 := by omega
  have hd0 : m % 10 = 6 := by omega
  have hd1 : (m / 10) % 10 = 6 := by omega
  have hd2 : (m / 10 / 10) % 10 = 6 := by omega
  have hdig : Nat.digits 10 m = 6 :: 6 :: 6 :: Nat.digits 10 (m / 10 / 10 / 10) := by
    rw [Nat.digits_def' (by decide : 1 < 10) hm_pos, hd0]
    rw [Nat.digits_def' (by decide : 1 < 10) hm1_pos, hd1]
    rw [Nat.digits_def' (by decide : 1 < 10) (by omega : 0 < m / 10 / 10), hd2]
  refine ⟨(Nat.digits 10 n).take j, Nat.digits 10 (m / 10 / 10 / 10), ?_⟩
  have htd := List.take_append_drop j (Nat.digits 10 n)
  rw [digits_drop_eq j n hm_pos, ← hm_def, hdig] at htd
  change (Nat.digits 10 n).take j ++ [6, 6, 6] ++ Nat.digits 10 (m / 10 / 10 / 10) = Nat.digits 10 n
  rw [List.append_assoc]
  exact htd

private lemma exists_div_mod_of_has666 {n : ℕ} (h : [6, 6, 6] <:+: Nat.digits 10 n) :
    ∃ j : ℕ, (n / 10 ^ j) % 1000 = 666 := by
  rcases h with ⟨s, t, hst⟩
  refine ⟨s.length, ?_⟩
  have hdrop : Nat.digits 10 (n / 10 ^ s.length) = 6 :: 6 :: 6 :: t := by
    rw [← digits_drop_eq_all, ← hst, List.append_assoc, List.drop_left]
    rfl
  have hval : n / 10 ^ s.length = Nat.ofDigits 10 (Nat.digits 10 (n / 10 ^ s.length)) :=
    (Nat.ofDigits_digits 10 _).symm
  rw [hdrop] at hval
  simp only [Nat.ofDigits_cons] at hval
  omega

private def no666Tri (v : ℕ) : Bool :=
  if (v / 100) % 10 != 6 then true
  else (v % 1000 != 666) && ((v / 10) % 1000 != 666) && ((v / 100) % 1000 != 666)

private lemma no666Tri_sound {v : ℕ} (h : no666Tri v = true) :
    ∀ j < 3, (v / 10 ^ j) % 1000 ≠ 666 := by
  unfold no666Tri at h
  by_cases h6 : (v / 100) % 10 = 6
  · have hb : ((v / 100) % 10 != 6) = false := by simp [h6]
    rw [hb] at h
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
    intro j hj
    interval_cases j
    · simpa using h.1.1
    · simpa using h.1.2
    · simpa using h.2
  · intro j hj
    interval_cases j <;> omega

private def no666Chunk18 (w : ℕ) : Bool :=
  no666Tri w &&
  no666Tri (w / 1000) &&
  no666Tri (w / 1000000) &&
  no666Tri (w / 1000000000) &&
  no666Tri (w / 1000000000000) &&
  no666Tri (w / 1000000000000000)

private lemma no666Chunk18_sound {w : ℕ} (h : no666Chunk18 w = true) :
    ∀ j < 18, (w / 10 ^ j) % 1000 ≠ 666 := by
  unfold no666Chunk18 at h
  simp only [Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩
  intro j hj
  have hdiv : ∀ k r : ℕ, w / 10 ^ (k + r) = (w / 10 ^ k) / 10 ^ r := fun k r => by
    rw [Nat.div_div_eq_div_mul, ← pow_add]
  by_cases c0 : j < 3
  · exact no666Tri_sound h0 j c0
  · by_cases c1 : j < 6
    · have := hdiv 3 (j - 3); rw [show 3 + (j - 3) = j by omega] at this
      rw [this]; exact no666Tri_sound h1 (j - 3) (by omega)
    · by_cases c2 : j < 9
      · have := hdiv 6 (j - 6); rw [show 6 + (j - 6) = j by omega] at this
        rw [this]; exact no666Tri_sound h2 (j - 6) (by omega)
      · by_cases c3 : j < 12
        · have := hdiv 9 (j - 9); rw [show 9 + (j - 9) = j by omega] at this
          rw [this]; exact no666Tri_sound h3 (j - 9) (by omega)
        · by_cases c4 : j < 15
          · have := hdiv 12 (j - 12); rw [show 12 + (j - 12) = j by omega] at this
            rw [this]; exact no666Tri_sound h4 (j - 12) (by omega)
          · have := hdiv 15 (j - 15); rw [show 15 + (j - 15) = j by omega] at this
            rw [this]; exact no666Tri_sound h5 (j - 15) (by omega)

private lemma mod_div_mod_eq (n s j : ℕ) (hj : j < s) :
    ((n % (100 * 10 ^ s)) / 10 ^ j) % 1000 = (n / 10 ^ j) % 1000 := by
  have hpow : 10 ^ j * 1000 ∣ 100 * 10 ^ s := by
    have h2 : (100 : ℕ) = 10 ^ 2 := by decide
    have h3 : (1000 : ℕ) = 10 ^ 3 := by decide
    rw [h2, h3, ← pow_add, ← pow_add]
    exact Nat.pow_dvd_pow 10 (by omega)
  rcases hpow with ⟨K, hK⟩
  have h10j : 0 < 10 ^ j := by positivity
  set Q := n / (10 ^ j * 1000 * K)
  set R := n % (10 ^ j * 1000 * K)
  have hn : n = 10 ^ j * 1000 * K * Q + R := (Nat.div_add_mod n (10 ^ j * 1000 * K)).symm
  have hR_eq : n % (100 * 10 ^ s) = R := by rw [hK]
  rw [hR_eq]
  have hdiv : n / 10 ^ j = 1000 * (K * Q) + R / 10 ^ j := by
    have h1 : n = 10 ^ j * (1000 * (K * Q)) + R := by rw [hn]; ring
    rw [h1, Nat.mul_add_div h10j]
  rw [hdiv, Nat.mul_add_mod_self_left]

private def no666Split : ℕ → ℕ → Bool
  | 0, n => decide (n < 100000000000000000000) && no666Chunk18 n
  | d + 1, n =>
    let p := 10 ^ (18 * 2 ^ d)
    if n < p then no666Split d n
    else no666Split d (n % (100 * p)) && no666Split d (n / p)

private lemma no666Split_sound : ∀ (d n : ℕ),
    no666Split d n = true → ∀ j : ℕ, (n / 10 ^ j) % 1000 ≠ 666
  | 0, n, h, j => by
    unfold no666Split at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    by_cases hj : j < 18
    · exact no666Chunk18_sound h.2 j hj
    · have h18 : (100000000000000000000 : ℕ) = 100 * 10 ^ 18 := by decide
      have hle : 10 ^ 18 ≤ 10 ^ j := Nat.pow_le_pow_right (by decide) (by omega)
      have hq : n / 10 ^ j < 100 := by
        rw [Nat.div_lt_iff_lt_mul (by positivity)]
        have : n < 100 * 10 ^ 18 := by rw [← h18]; exact h.1
        nlinarith
      rw [Nat.mod_eq_of_lt (by omega : n / 10 ^ j < 1000)]
      omega
  | d + 1, n, h, j => by
    unfold no666Split at h
    dsimp only at h
    set s := 18 * 2 ^ d
    by_cases hlt : n < 10 ^ s
    · rw [if_pos hlt] at h
      exact no666Split_sound d n h j
    · rw [if_neg hlt] at h
      simp only [Bool.and_eq_true] at h
      by_cases hj : j < s
      · rw [← mod_div_mod_eq n s j hj]
        exact no666Split_sound d (n % (100 * 10 ^ s)) h.1 j
      · have hdiv : n / 10 ^ j = (n / 10 ^ s) / 10 ^ (j - s) := by
          rw [Nat.div_div_eq_div_mul, ← pow_add, show s + (j - s) = j by omega]
        rw [hdiv]
        exact no666Split_sound d (n / 10 ^ s) h.2 (j - s)

private lemma not_P_of_split {d k : ℕ} (h : no666Split d (2 ^ k) = true) : ¬ P k := by
  intro hp
  obtain ⟨j, hj⟩ := exists_div_mod_of_has666 hp
  exact no666Split_sound d (2 ^ k) h j hj

private def checkCountBlock (d : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, target => target == 0
  | m + 1, k, wit, target =>
    if (wit &&& 16383) == 16383 then
      no666Split d (2 ^ k) && checkCountBlock d m (k + 1) (wit >>> 14) target
    else
      target != 0 && ((2 ^ k / 10 ^ (wit &&& 16383)) % 1000 == 666) &&
        checkCountBlock d m (k + 1) (wit >>> 14) (target - 1)

open Classical in
private lemma checkCountBlock_sound (d n k wit target : ℕ) :
    checkCountBlock d n k wit target = true →
    Nat.count P (k + n) = Nat.count P k + target := by
  induction n generalizing k wit target with
  | zero =>
    intro h
    simp only [checkCountBlock, beq_iff_eq] at h
    subst h
    simp
  | succ m ih =>
    intro h
    unfold checkCountBlock at h
    by_cases hv : (wit &&& 16383) = 16383
    · have hbv : ((wit &&& 16383) == 16383) = true := beq_iff_eq.mpr hv
      rw [hbv] at h
      simp only [↓reduceIte, Bool.and_eq_true] at h
      have hnp : ¬ P k := not_P_of_split h.1
      have hih := ih (k + 1) (wit >>> 14) target h.2
      rw [show k + (m + 1) = k + 1 + m by omega, hih, Nat.count_succ]
      simp [hnp]
    · have hbv : ((wit &&& 16383) == 16383) = false := beq_false_of_ne hv
      rw [hbv] at h
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at h
      have hp : P k := has666_of_div_mod h.1.2
      have hih := ih (k + 1) (wit >>> 14) (target - 1) h.2
      rw [show k + (m + 1) = k + 1 + m by omega, hih, Nat.count_succ]
      simp only [hp, ↓reduceIte]
      omega

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private lemma cblock_0 :
    checkCountBlock 4 500 0 0x2bfff0027ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc060fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff01bffffffffffffffffffffffffffffc024fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00a7fffffffffffffffffffffffffffffffffffffffffffffffffffffffc024ffffffffffc064fffffffffffffffffc03dfffc03cffffffffffffffffffffffffffffffffffffffffffffffffffffc032ffffffffffffff0177fffffffffffffffff012fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc036ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00200460023ffffffffffffffffffffc02efffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00ffffffffffff00d3fff00d3fff00cffffffffffffffffffffffffffffffffffffffffffffffffffffffffc03afffc03afffc02dfffc02cfffc038fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc018fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0093fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 29 = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private lemma cblock_1 :
    checkCountBlock 5 500 500 0xfffffffffffffffffc0c1ffffffffffffffffffffffffffff00a7fff02f3fff02f3fff006bfff006bfff0067ffffffc04dfffc04dffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0023fffffffffffffffff01abfff01a408b01a7fff01a0033fffc0fcfffc038fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc0f0ffffffffffc0cafffffffffffffffffffffffffffffffc096fffc096fffffffffffffffffffff014ffff014ffff014bfff014403301440330140005fffffff003bfff003bfff0037ffffffffffffffffffffc006fffc07efffc06afffc069fffc06903a0068fffc067fffc067ffffffffffffffffffffffffc09efffc09efffc09d01d4003fffc0ba0357ffffffffffffffffffffffffffffffffffffff01d3ffffffffffffffffffffc0eeffffffffffffffffffffffffffffffffffffffffff039bfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff015c0c402f3ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0133ffffffc03efffc03effffffffffc036fffffffffffffffffffffffffffffffc020fffc020fffc07bfffffffffffffffffffff0307ffffffffffffffffffffc019fffc04cffffffffffffffffffffffffffffffffffffffffff030bfff008ffff0088095fffc095fffc094fffc094fffffffffffffffffffffffffffffffc002016c0020168098fffffffffffffffffffffffffffffffffff00b7ffffffffffffffffffffffffffffffffffc007ffffffffffc027fffffffffffffffffc012fffc012fffc011fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0030010fffc010fffc00ffffffffffffffffffffffffffffffffffffffffffffffc079fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff01b802601bbfffffffffffffffffffffffffffffff01f003fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc013fffc013fffffffffffffffffffff 96 = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private lemma cblock_2 :
    checkCountBlock 5 500 1000 0xfffff046bfff02b00f005680f0fffc0effffc0ef058ffff058ffff05880a9fffc157fffc176fffffffffffffffffc010fffc12ffffc01d04e001d05541a1ffffffffffffffffffffffffffffffffffffffc17cfffffff045bffffffffffffffffffffffffffffffffffc11dfffffff0100057fffc056fffffff0467fffffffffffffc159fffc1590208158fffc158fffc13c05c7fff0697fff0693ffffffffffffffffffffffff00cfffffffffff059bfffffffffffffc12bfffffffffffffffffffffffffffffffc003fffc043ffffffffffffffffffffffffc0c7fffc0c6ffffffffffffffffffffffffffffffffffffffffff02dfffffffffffffffffffffffff02e7fff02e3fff04b7fff04b3fff00e7fff01240410124040ffffffffffffff01cbffffffffffffffffffffffffffffffffffffff02efffffffc046fffc045ffffffffffc0a4fffc01cffffffffffffff00480c4004bfff0047ffffffc08fffffffffffffffffffffffffc12702c3ffffffc12b0603ffffffffff01bc0cb0183fff05d3fffffffffffffc07b01940acfffffff041bfff0417ffffffffff0103fff0103fff00fffffffffffffffffffffffffffffffff01b401101b7fff016bfff0164145ffffffffffffffffffffffffc0ccfffc069fffffffffffffffffc03bffffffffffffff024bfff02bffffffffffffffc112fffffffffffffffffffffffffffffffc0e3fffc0e204bbfffffffffffffc02bfffc02b047bfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc0ccffffffffffc13dfffc13dfffc13cfffc13bfffc047042ffff042ffffffffffffffffffffffffffffffffffffffffffffff02740c802700d3fffc0d3025ffff0177fffffffffffffc059fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff03c7fff03c4004fffffffffffffffffffffffffffffffc0e1fffc018fffc0170310033ffffffffffffff035c003ffffffffffffff00cffffffffffffffffffffffffffffffff0023ffffffc114fffc11afffc119fffc118ffffffffffffffffffffffffffffffffffffffffffffffffffffc094ffffffffffffffffffffffffffff020ffffffffffffffc0aefffffffffffffffffffff023802bfffffffffffffffffffffffffffffffffffffffffffffc0c0fffc043fffffff 138 = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private lemma cblock_3 :
    checkCountBlock 6 500 1500 0xffffffffffffffffffffffffc16ffffc0dafffffff0543ffffffffffffffffffffc118066bfff0307fffffffffffffc070fffffff03d41d7ffffffffffffff00c7fffffffffffffffff001bffffffc08c05cbfffffffffffffffff02841f6fffc17afffc1f5fffc05bfffffffffffffffffffff07bbffffffffff0493ffffffffff062bfffffffffffffffff05dffff05d8129fffc134fffc133fffc21cfffffffffffffffffffff03d3ffffffffff000bffffffc152021ffff008bfff008bfff0087fff0083fff0080048081403c081003bffffffffffffffffffffffffffff060c17bfffc17bfffc1f3fffc084fffc083fffc1f1fffffff028ffff028bfff07f3fff0173fff00e3fffffffffffffffff02efffffffffff0793fff078fffffffffff009ffff0243fff0243fff023ffff04a3fff04c7fff009c1da054ffff063fffffffffff06a41750347fff083ffff083c0bc08380bc08340bbfffc1cbfffc1cb055ffffffffffffffc0b4fffffffffffffffffffff00980a20097fffffffffffffffff043c03d043803cfffc03cfffffff0757ffffffc0c7ffffffffffc1cdfffc1cdfffc1ccfffffff0327fff0327fff0320146fffffffffffffffffc16905f7ffffffffff0447ffffffffffffffffffffffffffffffffffffffffffffffffffff065c1c1fffffffffffffffffffff0767fff00d3fffffffffffffc0affffc023ffffffffffffff04e7fffffffffffffffff0667ffffffc04dfffc04cfffc01001a7ffffffc1d6fffc1d6fffffff0193fffffffffffffc108ffffffffffc0920683fff06801b301b7fff0453fff03ebffffffc178fffc166fffffff03d40d503d3ffffffffffffffffffffc1adfffc164fffc1ce059c1affffc1affffc1ae039bfff02081a104141a104101a004c3fff04bfffffffffffffffffffffffffffffffffffffff021fffffffffffffffffffffffffffffffffffffffffffffffffc07dffffffffffffff013c01d00d401c00d401cfffc01bfffffffffffffffffc1d4ffffffffffc1abfffc184ffffffffffc0c2fffffff013fffffffc0ef073c0efffffffffffc185ffffffffffc013fffc013ffffffffffc033ffffffffffffff051ffff051fffffffffff04abffffffffffffffffffffffff0387fff02a8040fffc193fffffffffffffffffffff065ffffffffffffffc10cfffffffffffffffffffff0103fff0103fff 176 = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private lemma cblock_4 :
    checkCountBlock 6 500 2000 0xfffffffffffffffffffff038c0d5038c0f002cbfff038bffffffffffffffffffffffff011ffff07abffffffffff041c2dc02e81950a63fff0a5c24bfffc18afffc166fffc089fffffffffffffffffc134fffc11efffffff0b3c0c50b3812003fffff04affffffffffffffffffffffffffffc08dfffc08d01e808cfffc01ffffffff01d3ffffffffffffffffffffffffffffffffffc042ffffffffffc03009ebfff09ebffffffc04304dbfff03cbfff0a780b00a2012d0343fffffffffffffc0a0006c0fb07f8059fffc0590844058ffffffffffc066fffffffffffffffffc23ffffc23ffffc23efffc096018c09f018c09f018809e007409dfffc1c0fffffff062804a0473fff062405f00e8151030c1510ac7ffffffc0f9ffffffffffffff00e7fff03b7fff02d412503b3fff03ac27704fc27704fc00804f808f01ec08e01ec1c301ebffffffffff04e426bfffc26afffc023fffc022020c0a009240a0fffc09ffffc1a0fffc19f01a419f01a028cfffffff0094235009017203fffff0147fff01400050140005013c004013c28d01381240137fff0137fff0133ffffffc201fffc17c08e7fffffffffffffc031fffc0310a2c0bdfffffff02ac0e402dbfff02d400ffffc00f009c26affffffffffc161fffffff045ffff00d3fff00d0257013804300a0256fffffffffffffffffc133fffc132fffc042fffc26cffffffffffc15dfffc267fffc267fffc201ffffffffffffff013bfffffffffffffffff0a33fff0a2c0f90037fffffffffffffc227fffffffffffffffffffffffffffffffc070fffc286ffffffffffffff09c3fff09c0275fffc2740093fff07c3fffffffffffffc16cfffc281ffffffffffffff0827fffffffffffffc172ffffffffffc13300d01330664132ffffffffffffff053ffff0197ffffffc23afffc239096ffff06142610613ffffffffffffffffffffffff049ffff02cffff03a7fff03a3fff012bfff0127ffffffc109ffffffffffffffffffffffffffff063ffff063ffff06380770190076fffc07608ec0220424022021002102400ecfffc1f1ffffffffffffff03b7fff03b7fff03b003403b0209fffffff04bffff04bbfff00f3fff01dfffffffffff0547fffffffffffffc1ec01e8255fffffffffffffffffffff0460089fffffff0527fff0527ffffffffff0207ffffffc213fffffff08c416b08c416b006c1c4fffc1c3032c1c3 245 = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private lemma cblock_5 :
    checkCountBlock 6 500 2500 0xffffffffffc27ffffc2c1fffc268ffffffffffc31a0487fff01942c4fffc2c30544240ffffffffffffff09bbfff023ffff05ffffffffffff0524274fffc274fffc273fffc1f609342720750271075007f0488270fffc27005abfff05a81f305a7fff05a3ffffffc15702affff02ac215014810b0da010b072010afffc10904841c2fffc0a9fffffff0d67ffffffc055ffffffffffc2adfffc08d0618158061418bfffc2c1ffffffffffffff00a02e9023826efffc055fffc05504d7ffffffc0e1fffffff0613ffffffc35307e02510b9428903400b0fffc0b0fffc0affffc287fffc286fffc286fffc1dd01a806301541dc0d4029003481e403f3ffffffc21cfffc15bfffffff01b7fff0c18327028c1ed028c228028bfff0397fff03cffff03cffff05fffffffffffffffc08afffc29dfffc29c0b200660b200f30b1c0e30b180e2fffc0e2fffc0e1fffc0e1062c0e0ffffffffffc135fffffff0403fffffffffffffffff035029c0210247027bfff027bffffffffffffffffffffc21afffc21affffffffffffff0653fffffffffffffc19009a418f09a418f0a70111fffc2a9fffc0c0fffffff01fbfff0103ffffffffff03dfffffffc0a8fffc0a7fffffff07d3fff0707fff07cc2b3fffc135017c134017fffffffc2eefffc263fffc263028c262028bfff028bffffffc065fffc065fffc064ffffffffffc033069bffffffffff044806d044406c044406c070006bffffffffffc0bdfffc2310a1bffffffffff01ebffffffffff00d005400d011a00cc0f200c80f2fffc17effffffffffffff059011efffffff021ffffffffffffffffff0b6ffff0b6ffff00d3fff085fffffffffff0367ffffffc18dfffc0440987fff0983fff098022f0187fff01802c4fffc23ffffc04ffffc1780ae8198fffc198fffc07efffc1b2fffc1caffffffffffc08bfffc175fffc0b200701d00070052006c083006bfffffffffffffffffffffffffffc26b073bfff05e3fff0a2c200fffc136ffffffffffffff0663fff065fffffffc17f0690193fffc00dfffc00c0103ffffffc0b3fffc0b2074bfff0bffffffffffff067fffffffffff00581a700581a70b4c11ffffc1d30b03fff0b03fffffffffffffffff0a57ffffffffff08a028dfffc0a4fffc0a408bfffffffffffffffffffffffffffffffffffffffffffffffffffff01ebffffffffff0197fffffffffffffffff01f01b0 256 = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private lemma cblock_6 :
    checkCountBlock 6 500 3000 0xffffffffffffff015835d015808b01d408bfffc069003408a003008904c3fff028825bfffc149fffffffffffffffffffff00440220293fff0293fff028ffff06f034c06f034c06effffffffffffffc2e9fffc2e9ffffffffffc0e20af406d0d1c06c0d1ffff0d1bfff0e1ffffffffffffffc0e40bb02b3fffc283fffc2830e4c282fffc1d6fffffff05b3fffffffffffffc26cfffc257fffc23bfffffff0c0bfff0c07fff05a3fff0404333fffc01bfffc0d0ffffffffffc1af0b180a60be01a20be01a209a411309a400700d8112024c052024ffff06e82fd06703be0917fff02c80370b480360c440900ccbfff00fffffffffffffffc027fffc0270b80026fffc026fffc025fffc024fffc3c1ffffffffffc25efffc25e006825dfffc25cfffc30908dc39d07b0394087bffffffc05506640d60cd437603e8050fffc050fffc04fffffffffffc0370ce80370ce40360b9403f0664056016c06dfffc06dfffc06c07a03d9029c3d8fffffffffffffffffc183097c25b097c25bfffc25a0bbc1430f50118fffc1170bf000d0bf000dfffc00c034000c00c800b079bfff079bfff07940a0fffc1c00e080a8fffc0a8057bfff00c035c036c300fffc2fffffc201fffc180fffffff03a81dbfffc161fffffff0a8804b009404a009005103b7fff03fbfff03f7fff0c7ffff099bfff0287fff0473fff046ffff0c900a4fffc10f08dbfffffffffffffc16cffffffffffffff0c87fff0c87fff0c801600c8015f0c7c1380c78138fffc0ff08f41ce078ffff078ffff078bfff078bfff0787fff07800d205a7ffffffc0270998027fffc3a7071c04a06500490727fff072426effffffffffc002008c002fffc2a9fffc2110623fff006ffff011ffff011bfffffffffffffc08003dc2b603d82b6fffc2b5fffc2b4fffc2b4fffc25e0e2c32909d41f40e2bfff04a8050fffc111fffc110fffffffffffffffffffff0db024dffffffffffc16bfffc2ebfffffffffffffffffffffffffffffffc0ba0aebfff01600effffc223fffc222054ffff09a836409abfff0cfbfff0793fff07902c4fffc369ffffffffffffff003423207741110777ffffffffff09f009509ec095ffffffffffc08803bc13303241710327fff03bbfff0dd02a70303fff07a3ffffffc368fffc386fffc3860d03fff0d03ffffffc088fffc0230a402f10b300f309d800906f3ffffffc2b3fffffff0bb00a9 301 = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private lemma cblock_7 :
    checkCountBlock 7 500 3500 0xfffc052fffc0b10bf3fff041430202b7fff09bc1ec09b81ecfffffff0ef415c0da82ea0ef02ea0eec146fffc2e906fffff06fc3c106f825c09042290e8bfff0e880480694058060005802fc04d0d1804c0df00850dec084fffc48c0b903ed034c00b019c166019c0a30090421008c3500880350ffffffffffc0cf02e803901bbfff10680ec10680ec10640960e17ffffffffffffffffffffffff090bffffffc2f60ba440101a0400fffc213060421308242120bc8430fffc42f0c041970c04477073c0f30460139045c0550734138fffc19b0b2c220fffc41102080ab04701460473fff04dffffffffffffffc2e8fffc2e700f02060e1006cfffc40afffc4090ec3fff0a47ffffffffff114bffffffffff03541780e741db00e42a40c67fff02a7ffffffc23cfffc124fffc23bfffc11cfffc0e9fffffff065ffffffffffffffc2af0e4c06bfffffff0893fff09a442206d002009a0421ffffffffffc0780ae83ef0aebfff0ae7fffffffffffffc0c80d4c3c40d483c30c2c023fffffff0dcbffffffc025fffc2adfffc333fffc1670bd4167fffc13b10882a40dabffffffc2520583fff058045e064845efffc45dfffc45dfffc11508d3ffffffffff079018c0793fff01e00bb03901e7fffc0a002680d90e6c0d80e6c31d0e6bfff0e6bfff0353ffffffc04b006ffff011814e044c085044c0e004482110c2c2110ff412601282de0477fffffffffffffffff05500cafffc2c3fffffff10b0179057c24d057c24cffffffffffc12efffc12d0df819dfffc19c04a419c0f2ffff04802d30483ffffffc11102f3ffffffc2fbffffffffffffff07a3fff07a02af01a82affffc2ae107410504002adfffc0f90b83ffffffffffffffffffffffffffffffffffffffffffffffffc06906a0068ffffffffffffff04783b9fffc3b903e7fff00503cd0fd002cfffc14e10dc0dd06740dd02d3fff0903ffffffc1f3ffffffffffc37f08e7fff08e4076fffc1dffffc1defffc3cefffc3cd0127fff0127fff01200ef011c35e011c3be011824d0b2fffffffffff0bdbffffffc296ffffffffffc0bcfffffff07abfff0acffff02b3fff06500810f3ffffffffffffffc19fffffffffffc2d3fffc2d3fffc2d2033815408f8299053bfff003829cfffc365fffffff0df02460afc24600ec13209ec131fffc131ffffffffffc1f61063ffffffffff08ffffffffc341011427b01141fe 316 = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private lemma cblock_8 :
    checkCountBlock 7 500 4000 0xfffc43000cffff00cc0b612282e60500318fffc24a0164077fffffffffffffffffffffffffffffffc2e00f402e0fffffff0684352fffc2760e13ffffffc4060ac8406fffc40509c00a610a815f10a40d00f9bfff02d7fff02d3fff0a6fffffffffff06ac1b20478031fffc178fffffff02abfff03effff08e43cbfffc1910a4050f0a402280320199031c0dc0a0824804402aa0443fff0ae009109d412809d04990ab036e0aafffffffffff000ffff0008106fffc3a5fffc3a409944ca0a58443fffc443fffffff05a7fff109c0a3079fffffffc11602382a4ffffffffffc03afffc03afffc039030003803affff03affff03abfff03abfff138ffff0a93ffffffc3a2fffc2bbfffc2bbfffc2ba0aac09804a809805ec1f1023bffffffc085014bfff0583fff0a43fff0663fff02242f00c33fff03a41650a8850e0e4007e0b6007e032bffffffc4b6fffc48cfffc4c2fffc30dfffc5080780266077c499077c323fffc32203d0103fffc1c7007c435017ffff09ac08a02480a00f1c0a001a409f0b2009e0b202260b1ffff0b1c07404741590033fff10bbfff00c00ba01a3fff019c08ffffc052fffc02803f40280390080006007f0063fff005c4db0b883b6fffc1f8fffc41d05543850d83fff053ffff0c77fff05a7fff06e7fff02abfff00a7fff00a431c0b38368068c03612d8279fffc09004482d60377fff02980e20898307fffc486113416b01cc0c201cc20801c820801c81b50aec3ee0aebfff0aebfff0ae42810ae0281fffc1a40f600d7fffc33dfffc0f30d00286ffffffffffc1d9fffffff0383fff02a01a7fffc320fffffff0e63fff04201eb009bffffffc4ad051c40f00f840f09f440e0f4800d06ebffffffc109fffc129fffc0dbfffc214fffc214fffc0abfffc467fffc4660dc7fff0dc7fff01d3fff0f67fff0f67fff0b73fff0b7000dfffffff01304340133fff012ffff0397fff003c1c0003ffff0bb3ffffffffff028c3d90a83fff0bbc368045ffff02d83ef0c8bfff0f9437b090c0f6fffc2dd08a82ddfffc2dc06cbfff06c7fff0023ffffffffff04f02b5fffc2b508680330c6003301d028f07484be0f27fff0f201ce090c0d10e584130024413086c412086ffff052bfff107bfffffffffffffffff057407206c7fff0813fff054bfff0548117fffc1170387fffffffffffffc30b02d8383ffffffffffffffffffffffffc17bfffc053 331 = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private lemma cblock_9 :
    checkCountBlock 7 500 4500 0x16f7fff07a3fff0303fff01c3fff01c3ffffffc14612101e3046022bfffc4780568477ffffffffffc51c10a851c1197fff1197fff07f82ef042ffff042bfff042834bfffc275fffc34a00fbfff08f03a70e04451026bfff0e0053004ec1d3fffc5acfffffff07abfff10a3fff0d5bfff0d5bfff0d57fff0b9c1f80d53fff00d7fff0ebbfff0baffff0eb4589fffc021fffc021fffc020fffffff0523fff0523fff0b47fff0b443910b43fff06542ab0654268065026801a8267fffc0b6fffc0b616980b5169804716940b4169407bfffc07bfffc07a0568091056836c02002c702000eb01fc0b6fffc0ea0074164fffc1301173fff1417fff12e450912e422cfffc22cfffc22b0ac03aa0abc0ff0747fff0747ffffffc3b00307ffffffc088fffc019fffc018fffc018fffffff074429f0497fff0494223049022300d8222fffc221ffffffffffc1a70943fff033c1c706202fc03d00f705e40f705e40340d580f5fffc49f0d33fff11a4402046023810b823802cc217058c0cd058c3b6058bfff058830cfffc519fffffff1363fff069c092035001afffc03f01c04e3fffc1e203d81e11460290fffffff12dffff009c0d600100d5fffc3e20ba41620fd807d00b807d023807c017426e01742b20233fff0683ffffffffff0cfffff0d9c04708d8047fffc046fffc40e10441620c8416210880a7108824908ec2480abc2fd12202fd12201acfffc1ab09d41ab09d046b0e53fff0e502dbfffc4defffc38c03a8373009834b009834b07602b60b742b500d426104e426001301750130175011ffff01182d512840eb0e4ffff0e4bffffffc2380c5c10b0c5c0100c5810a142810a0ce42ee1147fff05bbfff04442c60647fff0647ffffffc00512502dd124c152066c151fffc0e00fc822f01ec05e01ec06afffc06afffc2a01273fff0b6c132065404205b82740a47fff03e7fff0353fff0353fffffffffffffffff00744cdfffc3b002a03b0fffc255016c2490b2c0120b982540b940b10d382520d681bd0d680f4048c0f4fffc0f3139452efffc095fffc04010d803ffffffff13e3ffffffffff027804b10281610b4c2acfffc524fffc524014807d0704181070018106e84870b944390538199026bfff11dfffffffc1e9fffc04dffffffffffc1c3fffc2110a34210fffffff0b47fff0b43fff055450d076c290041016b134825806541a702a409502a42ef070bfff 365 = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private lemma cblock_10 :
    checkCountBlock 7 500 5000 0x15885b40e77fff0687fff06842f106801db01d423c067c2ef04481ed067838406740db04fc51a063053d0efc42e0e4bfff0687fff08d80c915d821e081c594fffc01efffc2690278279027435209643bf09643be09603190960596095c4580f1016211d006f07b030d02680f3fffc13afffc55810c7fff066bfff00645cd14d856508e0127034447508dc47508dbfff08d821108d43811043fff09bc1e509bc02509b84680df3ffffffffff12c815112c411d153411d03f3fff026c303120820106e0225fffffff02941851860184ffffffffffc5dcfffc55dfffc18f00204cb10f002c04ec3650c144fc03184fc09e845a01c3fff01c3fff16b023200f415c040809b021015402100b1020c0b000d00e2fffc22202a437001c8323fffc32305a8322044420afffc20a07ec1aa124837d0d5836809284d5009bfff04fc23f07f7fff08d3fff08d3fff0897fff0b582f60d142f50ed05eb0ed05050ce050512e05040100503010062100fffff14ec609000c609fffc608fffc0960418156fffc156fffc47300103dc0e08102fffc044fffc0f400501a0004fffffffffff0cfffff0038196003401901041950103ffffffc0dd11c05e6fffc02303abfffffffffffffc33dfffc317fffc1d11297fff0f1ffff112ffff086c1f6fffc198fffc39bfffc2afffffffffffffff066814efffc14e165c4da0c23ffffffc183044005afffffff11bffff03d420103d421f03d021f031802a00bc1e507281e507281e40bb81e3fffffff0be45c712ac360fffc36f033c17d04e817d042c32102384aa023441b02fc03e0d9003e0d4c03d10044fc076857608405760840575083ffff0e081420e04030fffc4ccfffc1280558128066443001b05fe0bc05a60bc3fff0bbc1460f03fff09301ae00fc42d00fc5490173fff08affff08abfff08a42bb08a42bb08a0201014826101481d401440ea048c1a5fffffff0ef02c0fffc148fffc1b40a645d8fffc0c0fffc5d6011053301105d5010ffff114449d114411e009811e06f411d0567fff0bcbffffffc0b70b7c1cffffc1cefffc54dfffc08dfffc1280cec1281160127fffc06c021bffffffc527fffc41508a843d0d98188fffc268fffc424fffffff057bfff0577fff0574344ffffffffffffff07282370f845a100c02c0fffc291085c4dcfffc4dcfffffff07b7ffffffc233fffc1c810f4232022849d1657ffffffc2a6fffffff 381 = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private lemma cblock_11 :
    checkCountBlock 7 500 5500 0x16dc1c0fffc050fffffff0d745990c843fc067832e14dc3490c23fff0c201c50ecc15efffc15d05d408c0b1021b0397fff0393fff0b4ffff012ffff07e4181061c39206184eafffc040fffc040fffc03f153811305f83ee07cc3ee1113fff0133ffffffc3d8095801700c446f004407dfffc009fffc07c14a4040ffffffffffc6b810ac46110a8154fffc4a219f7ffffffc413050c5700e645150e603eafffc0ba07900ba09a40b9fffffff18dc39118d858611181c00fcbffffffffff0e1c0ab0e1c0ab0e1804b0e1404b0cf804a023c52619703740773fff076fffffffffff05702f6fffc0e20a9c2f501081ef0c4033afffffff04705ff00a820d045c20dfffc33e0207fff06280e20550363054c1b0054c047054bfff148c24909c4130fffc130fffc12ffffc12effffffffffc50ffffc4500094450007c47d009047d12b02b11460549145c2121797fff1567ffffffffff0cf3fff013804307845d61a0c21600c0111041c1100bd0110fffc10ffffc0ad03b3fff0328157047813f156813efffffff168838005a453c0f684911a1007e11841d41187ffffffc264fffc391172bffffffc011fffc061fffc4900c303d2fffc50d099050c03c422c104c22c04ec2cf071c2cffffc2ce0570274fffc3710e3c08803e800409bc1f810f048ffffc48e0fd40c0fffc173fffc4a00184108fffc0e00bb3fff0be40380a8bffffffc03a04c003a03b8039fffffff06080cf06046590b08043106004319782f803c038afffc69a07b80de0d1c0200d1c0dd00e40dcfffc1d3fffc50f045838b071838b0717ffffffffff083bfff0b23fff0b1ffff0b1c6460b1bfff0e73fff07b7fff1158002115400201cc348ffffffffffc27301f44c6008bffffffc284fffc437028ffff028bfff02884910284560024427f0b1027e094bfff039802afffffff10b3ffffffc355074810d015c14d015c14c015826b00f826b00f4041fffc3d503cc1280a741280a77fff0a73fff09d815201c7fff1978330092c33000dc05a0338022fffc443194451a04b42bf1874129187435dfffc18d0f8418c0ed818c0373fff036c1840c23fff1960291fffc2911154106115008611500ba09940bafffc0b90f942ea069fffffffffff0858312087c49219644910b77fff0a4ffff099ffff099c4b30e4400d02bc00d179c00c0fb400b042bffffffc04a0538041053836dfffc5b616445b612c45b5 381 = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private lemma cblock_12 :
    checkCountBlock 7 500 6000 0xfffc2d50010087fffc08706a408608effff023062b056bfff06d02a70b84068174c07906146d40b4c020fffc248fffc4470ca836900b436800b4368fffc367058c04f1d7c3660ea7fff1713fff0f87fff12844e41284635064bfff0f73fff0fe006801c02e5fffc2e40a4c1b8fffc5c807f42e707f002b103027c00e8144fffc2ef07f81d0ffffffffffc28216f41ca09cc26d001426d0e6c26c174426bfffc076fffc076fffc075fffc15f150815f009815e016821b016821a0164183119c4080bdc3170bdffff0ffc2abfffc07c12d007cfffc0dafffc675fffffff028412c045412c0454229020c384020c3840310611030c3f8030c5aa06a030b08f419e08f03e008f03e0052c563fffc3260c541ca06381c9fffc0b718880b61b4c0d407a423c09202f20c0412a0c0406d04786e6047806304740630e1c0620e1c14d10f814c088c14c10f7fff10f01ec0457ffffffffff185bfff03506280353fff1ce83b21ce7fff0023fff00202cc040811d06ec11d06e80e0195805900c03dcfffc3c813182fd011019501102fcfffc23b0ce009c1ccc6380bf84f21093ffffffffff1287ffffffffff011ffff00202d9fffffff095c46e1097ffffffc171fffc5f416ec6dd16effff16e806503d006b11282330af3fff061c148fffc21d03f3fff03effff14c84e8050425a03bc24215f01d7fffc30f04500a31b4c0a302280a202241c901943defffc3de0b7815107b0052106c15015300f00ac85ea144ffff0a9c0860a9c2880a9bfff037c6ce037c08d037bfff17c84f717cbfff0d3ffff0d3c4260d3bfff183bfff1834534fffc072fffc072fffc07107f7fff090863f0923fff17e410f17e010ffffc10efffc334127bffffffffff0dd86cd03a45770678576067423d09c042afffc429fffc574097812508a406b0267ffffffc37dfffc37d191801000b843c140826711dc6f1143c6f116ec09c07c06ef16e8199177439404c81a20263fff02600a300440a2fffc114fffc61008502f20154044015028b0fb03b013d03b010e053d007853c0a6c5a1012466a012436b012036b011c36a0eb836a16d81a8198c331073bfff073bfff073451201f3fff02d3fff0f186511a4816dffffffffffc1580f8415811c01571797fff004c1791793fff1780268fffc3f506303cdfffc09ffffc2ef18a04c51ba04c5039c011039c34f077c1cffffc50d0cb86cffffc3ebfffc3eb 401 = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private lemma cblock_13 :
    checkCountBlock 7 500 6500 0xfffc311fffc159fffc4e908344e808344ba0833fff03cc14012206f905746f90577ffffffc5af0c9c075018c075018c06a01887d4018408e048826903580af07c008607bc07813780780f3c07700c40f600c40f500c03bc0a33fff0d7bfff0b606d4fffc3bf08883be0db009f037c7740dac7740ac82aa04940e60a403a10b48409fffc493fffc1a5fffc029012002909b4028fffc3fe0bf4646fffc1121218208121879a04e078304e070804dc4ec000843d003c7ee074403e08381ab0837fff0837fff0d17fff169ffff003827efffffff10effff10ebfff02f3fff0d4c1be0d4c74c05a8097100c63e100ffff1008172013c172013c17102e842d0d1c3100d1ffff0c3000f08b0569052022513580c906ebfff06e801706e401706e0016fffc0a1022024202a02411560240fffc67a05d8009fffc009fffc00804080361ea03a20aac3a2165c3a1fffc2b4fffc66f0f5c6a400b035b00affff03a81edfffc1ecfffc1ecfffc1eb11c415efffc1affffc1aefffc1ae1c340bf076c0bf076c0be00606a900606a80abc5e10b202bfffffffffffc4a203447b3034436bfffc36a016c36a17b86890af077214245f514246a011f01f30e301f214b01f214ac1f114ac1f10840354fffc0520c800520384051018c7cb018ffff081878c0a984b017cbffffffc1251da817afffc0081a5430f04a879c04a7fff04a7fff199842308dc35308d829008d829008d407e03a8302fffc3441af434418e031d098c31dfffc26a1bf4408003bffffffffff01f3ffffffc14918ac149086438e19f02ce1e48142fffc18315a80ddfffc02603f04c003f3fff03ec6fa1c001c0fffc1b303082f5fffc4591a483981a481fd02241d81c0006a0ae05b70df43390df01200df02d40dec42d0dec42d0027fff0a942ea0a9419e0a93ffffffc097010c09701080960b3440f0b342620b300bd17183c4140ffff132815506b85f112c7fff12c3fff19bbfff19bbfff0410018ffffffffffc19e0abc19d0f0819d052019c134c77905a418f05a418f1c9c18e00b818e0d3c07b0c0c2c70d382c610c811bfffc4a109ebfff0a2fffffffffff19841f80277fff0dcbfff0d1c1b4172813a058c13904201fe172030bfffc1f201081e6010404b0b37fff18c7fff15e7fff07d46bafffffff095403409ac31a09ac37809a860e0e2025c103437ffffc052fffc37e181002b16a002b00340b600301ad 412 = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private lemma cblock_14 :
    checkCountBlock 7 500 7000 0x60406efffc122fffc121fffc1200a581200a5469ffffc2f9fffc047094433d0b4827b0b446310b2c7d10b287fa082ffff082ffff082bffffffc862fffffff10e059210e002e12b80580f846000f841000e4c3d40b6c4a3068c33e041825b129425b02e82d202e832b0a9c02c1b6022101b411a1b2011907dc40407d840415b419e19140b115280b1120bfff2038438058812007dc57218cc408082c40820440351bc8312065830e0b67ffffffffff06bffff06b84b80b744b708d42420f201660f1c89104fc3a20a4ffff0a4c30d1aa80a21aa80a11aa7fff1677fffffffffffffc21e190001a0fcc01a0760019fffc571186871e18645e9ffffffffffc0ad06e00ad09040ac109ffff04642bcffffffffffffff0e1c5160e1c1a70e183fafffc77d0fd885e0fd834509f86720658522fffc521fffc51409702ea09702ea03882e9038475e031884e03184c2031432a031432a15283e517dc36603c401603c036503c01d103bc10607883a80787fff026044c0b7849b033c1720cd073e0ccc1a811b026308d881e0298714fffc43d1283ffffffffff0c842bd0c843bc0c804e919d421b021c34718200ee01c408013200800e8407f15c007e1ee807e10c407d10c407d052407c0527fff17cc18f17cc18e0fb826306606f50fb41a61e347911fdbfff1fd81d41fd7fff087bfff0874353087452014505a0057bfff0b502200af816301affff01ac11c01abfff01abfff01a432b01a032a15cbfff03d40dc03d3fff1c3bfff0ee4229fffffff037823005b00a30c1c3f9fffc4da0d0c4d9fffc64a0bd40dc05b401911448311d9048e071016e1f47fff13b7fff01ec75001ec75301ebfff0834055083405508300ea21047aa159c18d0c680e41177fff0cac0f60acbfff070400f14501ba0d1042f13847d5024c7d40c683b30ad81670ad82ba1a90295001c294ffffffffffc00e083000e083000d02a41bafffc218035808d035bfff0357fff11e8381017bfff017bfff01747100177fff0e1432efffc796fffc00efffc00d0ba047a098415ffffc15ffffc76d04fc325fffc6a71ff3fff1ff3fff1fec62b10c40d412802f507a7ffffffc0db0b3bfff0b382341ba3fff0cac0fd0ee3fff03441080ed837f0ed837e0ed46aa007021bfffc21bfffc21a11d423afffc15afffc3cc138c3cb08f0255fffc25502201edfffc3681560237fffc2370bfc40014105fd141040f 412 = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private lemma cblock_15 :
    checkCountBlock 8 500 7500 0x8082f309f82f309f80a209f4536218853621880891e4c418038bfff043fffffffffff09a824009a824015b81e8105801c1a0819d1a0819c1a042bf04a42bf1a0051b159051b24a415812341581100157fffc1070a6033d03347a1033408503e7fff07f80e807f84f3fffc0c104200c1013bfff12fbfff0b146811c43fff14745a1026c4240d783fe09ec596188c756fffffff08702a01f100d40e34320214031f231c54c00587800b581bc17d037714f85060bc7fff14f41f00b441f007b3ffffffc0e1fffc00704700070470006046ffff086810408640300ed43890050388116c177116835a11642d201742d214e430222a040022a0400199bfff22981b201441b2014441201403f5013c43afffc2450fc7fff02b7fff08d017e030847506548a5149803612a407b003c2090e682e4fffffff1dd80d0051c41ffffc19e07600610d100290d106b90cc82270583fff1f201b118dc24b07606e2076c18a076c18a07681890768911110c905fffc7ca140838709d88c609d87e9019c1dcfffc1100a2410f0a27fff0a23fff0a1c2a511880d5fffc147102ffffffffffffffc7fe13cc73b04980a501940a5190c0a409e06890c782991ad82990910298fffffff1aa003cfffc084070408405304d90b082480ba4247017424700c4051028bfff028bfff028404bfffffff1cb01931cac15913a4385017c3fb017c0d50178754017469a0477fff0480296048088d047c7c5219c7c521984c21927fff24203ccfffc1081dac10807fc10707fbffffffc81dfffc81dfffc81c079037c179465d159ffff159886f178c1d0007c86e0063fff0d78302133819a038c18b1ef3fff052c0e810e40e814ac1f803741f8fffc1f71f90178229417807580c407546be000c6bd14f023b05f455f0264406fffc290080c28908083e10323fff03b3fff1fb830a02181860427fff04200520c081c40fdc1c4fffc5e00da47590da4047fffc047fffc7990f30798fffc74e036bfff09c800d1c7835714001df1aaffff00b45c900b0146fffc1460b8c2040cf82df190464519040ddfffc2110a600d207340d10b884d7079004cfffc4d605987a8fffc3cffffc8b1fffc13917d81b3fffc2aefffc2ae0b102ad0c084cd0c084cd15bc325fffc78c067c351067c642067823406743d004c04a5147867e1ecc67e220810c0723fff1743fff17403d5169003e13c83d41af446f04c812304c4123 427 = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private lemma cblock_16 :
    checkCountBlock 8 500 8000 0xc243d20c240770978077097807609742f215505c4fffc3d2fffc200fffc0a70b8434404543440e6c4660dec53c0e6bfff14b45660c1c1f50153fff099c3bd0043fff043042618801a7178819efffc335fffc334fffc91a03c4518fffc03f0c0c00407e87a407e45da069025b064c22510640a001ec7c81c97fff051c16e051c253012814d064c14c064ffff0648046241c2be0ea46e8fffffff0a9817e0a9417d15206ce04146ce059c6cd059c985036491a0363fff08789430a805851077fff0bc7fff03e06fc1c78113168c48b020c18b052418a1b5c3b5fffc9d115dc42715dc7110c383bf22883be11b80401b244760d8c07cfffc6d204680f10c9411612982e10b0819b0b081361b20178fffc2131f4c59a019459a04500110070010006c0a100a841503c056dfffc58ffffffff0c2402d0c2402d16d802c16d44601b901d61b8c1d5fffc2dd01c07ae1a1044a0f8c44a07000351d406141d408441d7c0e11d7c0e017d032603ac17d00bbfff13041d2125c5451ad42bf1b8c1c223b81c2fffc1c102dc0c51c7c57118f40e50b303490b30188003418701bc53101b8530053c03924280bf0457fff04548060450205045026f06547d208bc1e21c7bfff1bd44321c744c2183c2c4002c041002c111183422b07a022b0df3fff02181c804e41c704e45c0019c5c00c9c97d0c780b009a00b0094803900bc378146436a1467fff14603da0cbc54400e02a0085045515d09370537fff053403b0498653fffc1290e68063fffc06200b40a0007852d00748920b60214fffffff16e844c081059307ac68f07ac27407a852b07a45012334500017035a09146b101c00880a9406cfffc0021888002042c13906d835506d835403d83a10b1400e009000d0a345ca0ce05ca22dbfff22d409316441950ff028306a828219a006001605a607785a6077833ffffc33f037033e12bc4b424d000409e82ae22202ad18f424c005424b0057ffffffc27a047827a04747820477fff01effff23000af0ea00ae088823d0284513028451319b812503385110a34290020c143020c2bc0c442450c4024408a42440c3c45b0c387001d6c3910e1015a017449804783bb04741ee047054f047029d19b00a302983c805a036b1cac1cc0ce416e1b3014c114812805f014f219008f1c1485f05487841050181032453603207eb04247eb00effff00ec40600e818f0220405021c534080c533 457 = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private lemma cblock_17 :
    checkCountBlock 8 500 8500 0x817fff081439b13e04220d1bfff0d1858d0d141d906100aa06101d8060ca1e060826a1cac26a0d57fff244c08b017085a00ec0b000effff0373fff1158281033007c032c569222c0a401d830b01d84e101d48b51fac7951a50a59128c6b7fffc424186c424fffc8f6fffc51cfffc8f924848f80343fff068bffffffc3d0043bfff0cc828302f474f0c306c50c2c6c503406c4034045222c02d01aec2d0055c45008d42a903cc0fa03cc0fa06e00292478786fffc2a1fffc2b5fffc2b50ca8138fffffff0b8ffff065027302f427302c00a60f6800c1a6c00b07f3fff07f005a1adc53910785380a8c00e048453708187ac147808009b02921320140075bfff05e03e9144c2fe150850217a85010c5820a0c5816c0c542090c507340573fff0ce81090d13fff11b829611b890c0e442dd17602f1033051715e44c206101aa15646be0d982500cc878d14c43a117a02490fb02490f9428d0ca867dfffc4591d381e6088c0ab088c1be0730072fffc3ad26d816d00c001c00bc10401b844102344400f005d80783fff19fffff0a845f809c01e308ac817076c5c51050638104c2a6fffc2a609183e0114c30f16e446913344681337fff133063412a436712a08ce12a0191fffc41326203d526202edfffc77f0f38607fffc079061c0791230078193c077fffc2bbffffffffffc2681b4c5c30f0460a282434a00d83491aa46240900095124bfff1958372fffc1ad0108214fffc5ef0fe4467126c0e000f04bc00f04bb0403fff1aaca04fffc013fffc01310b001210b02290253fff06d3fff00cc2e600cbfff19882ff11fc0f6103c0d00db00cf1d9000f144c0f4fffc0f30cc8858fffc1160134536013453601303ad0130273012c273024bfff02482d902442d9069866bfffffff1ffc4b9161036901cc36901c81cb0dfc1cbfffc21c0fd81af09a83800fd4048fffc85713682900e6c2900f07fff0c400f8075c0f809e00f711846d10264606152855100fc76700fc99b137007a0de404813685adfffc0e5fffc0cb0a9834b15b3fff13dc17820f87450fec0e802500e8024ffff01003b60650180065017f03a848403a82121c004830ba41290ce88300e7874e10100fa0de023408a06250bec593246478e072c58a202bfff1bf88e31a700b115f48e215f4370fffc46f04dfffffffc195fffc054fffc02d017bfff15dffff078c1391c544e80d984e80d984e701ec3d2 435 = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private lemma cblock_18 :
    checkCountBlock 8 500 9000 0x3d86bf013457801340401c84a4708b474b259c65c1150173114c1ab00501fe00508a9004c5cf07382bf019815f01980ed019430c0190448133c690242c68f001835702204b3261c47f01e803a05480c405440c405443a6054086e06b7fff155406c15504e51f77fff1cb8a4c0254a4c0254116143c3d4067411806c411806c471a151474912a87a10db47a102d80eb14e04570a18177276411018b80ce0df01250294124029412412bc37d232c017000818f0b440c8fffc0c8057c1ae057c565057824107943770fb42741cd8131007408c013808c01343291c383cd1b880280b0bfff0b043850b043840b00384fffc1b02457fff245401c00c46df27e46de147847314784f80c843d111a83d1088823707385f50d0c5dd0e08aac008877317c4a060cd0163fffc16208d491c08d44750f88336074847405a808a04d019504d056904cc56804cc40904c823d04c456707f055a11c04cafffc0d9120cada0b200e927348bd0c688bd0c6bfff203bfff2a17fff03f43c003645b703648e403609a0035c2e1200bfff2004256146c03805940371e8ffff1e8ffff17a8700080804dfffc524010c50b22dbfff06c047cfffc3180eeffff0a880b204707760b888d50b883030b4830212282ea1827fff15342d400445491330548004ffff07a7fff07a04c520cc39c20cc61517b03ee24bc3ee20940dd26801d01ee861809cc4be09f01ca0ab402101c802101c804d05fc04c05fbfff05f86e60aabfff0aa41151a14157fffc48309b848325040ad147408a01705380b4c64909701651c740e5fffc0e500c00e400bc0e301b80e301b808501b43f40f043f3023c33b017c2e7017c2f0fffc2f028803e2157014b18f8a1b0b3c3401b9bfff065c9dc065c1ea02c41e918a0a2902e090efffc26318b8262112026203940d303944e3fffc1951d5012315d412217c817414d417306381ee0f3499b06c853606cbffffffc0df0ae88190ae8819fffc8b41f507f803b8a4603b81f303b493e05980321688017fffc080fffc58d02889d302841cf0cd3fff1db00711dac2b7019c5cf148041c147c1e505e837b15c80ce0550302fffc29600d81b208245d008200870a30087fffc08617b408617b043106686eb10d816b22ebfff0c1862c0d6c0381154038115403705c03c0fffc3bf046c8421b63fff0cf8645fffc14c23640e40f544e201842db0187fff003bfff0f4c1f418c4442 457 = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private lemma cblock_19 :
    checkCountBlock 8 500 9500 0x2cbfff02cbfff03cc01bfffffff06ac9e11bac30926a06d213941a607341a6073468407302cb14882cb2a802ca126ffff112c42204a042213644211bd42bb1d0c5e414ec5e3026c0051b5473413f87f01a3c0c10b0028102ec1ec2180280254018d1a7c18c09584f01e081c5fffc098fffc4ee01e3fff0477fff00f07501448176144483104b41460b981460b941450b9410f0a7874707f00881148088069c6b404188d814603b91c541df16b846d16983d614f02f821702f80a4bfff0364a4e05f02c50cb07a80c6c29907902990c682b20fa845a0fa44f20fa46210fa06200ed02c70ed02c60ecc17605140210ec80210ec400d0a7001f1dc401f1fa829608f85190ac80d10380518037c517fffc4b703a04b703a04b6039c4b608344b508344b405e80a111840a101205b701205b6011c5b622884f60f147330f702ef0f7046e0f6c4250f683ec19c02590c506dd0c504e201806fa01806fa0bc841611d08a211d3fff02f7fff02f02aafffc9851f5c0a40d1bfff0b9c6ad0d142a003544d818280f01c280f009681b2047814a228c4ae10c44ad09b8b760da4aa828a0176fffffff1aac4bffffc8d006d87310a2057b271431a098031a098027700a470b0577fff0ac49dd067bfff233c31206d04391f9c18006b7fff06b03d900b42b100b443e00b02900bd82b607fc56d213814420340791dcc3751f842a21b1c0b81a081ca18b01ca18b01b819541b8077c699077c4b507786fd22781c3227811f02bc08002bc07f02b875402b421e15fbfff063c31014887430223fff08a01e910b827110b843b016867301683c10167fff01601ff0ff016b05c01d325f047c25ec34f21f006014bc1ac017036801705c1016c317219455a02b01c0080024a080024900cc32afffc13707bc08c017c3ad017c30a0178037017430328f03020da405914100fa12d02cb078c67f0d4c117159c11615984ea0e6bfff2b5c0c4fffc0c408f404d0b3479b02e884400983390098339047818014b06d50340199059432905942e605902e6058c2e5058ca6c0c28a6cfffca6b122827f0abc4981cc3fff0640aa3063c06b258006a05a40d901dc49301dc14e097414e097414d067861f01447f903bc26b03bc0b900d026a00d00851d3c2631d3c26307642620c88aeefffc079fffc1e502184ff03c04ff03c04fe1f740411fb44fd1ce430803e432d03e418c03e018b03e018b03dc18a 469 = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private lemma cblock_20 :
    checkCountBlock 8 500 10000 0x2a800430b6c0a103ac0a019282460ad45c50ad4348009834820f85521023fff277490e0dcc90e276c41f15f090dfffc2bf00f056b06cc0bc0168151077095105344c4024811b15cffff08542bf267ffff0a1c4a60fd8182011422b033422b03300c7032c0c7032c0c603281f80e40b2e09cc28509cc56f0b1867e10a870e20103fa010460411842120814a5f0810a5e097fffffffc4ce063c0c204701b428e00f300c00f3128829403581220354b9e119037f085837f19d01d904b81d9001c1d8044009f113009f112c09e0fd8089211009d0f680c215280c20860181085c181057805600f805610580551b901db0e381db1a341da1a303a0fffc1df1ea81ee1ea82a01ea444107cc44001bc00c05a400b073481104dc2310fe023016ac46a056c469056c46805681f80fcc1f70aac10b15d410b17acc0323843ca2a13fff0d6c78003f839003345c7fffc88efffffff0a18b660a187090a1480f1893fff080bfff10f00bb0d282e60d282e50d27fff07286b8072408d072408c095808c0aec08b221850824d3fff0658041065849c06545ba06549c4fffc6240e802220c5c0ec10fc0ec1f2401311b40ea062c0fb06283eb001849515e04590b34207fffc4fa2ca0040217404008e043502e021f062c7d0156c0c007a448711c8276070c44c01900f1250c4631d3c0dc0b9002506c02020408065144c16d20281d4041007803b0078040c10a04084d200604d21127fff1f17ffffffc1d7037012e036c12e0cd0091152024405b8243105c243146842702b420a084c11a2a7042d074c2e4074c9cc044ffff10308d610309be0a645a0fffc1011db893208d41a004d41a0020861a01105340dd83850a8405f03281042be41030b047332384041129c520fffc15d03000aefffca1d2bf4312083c100077c1d70e13fff207054916d8a0622e8141027c15701881570884a39105ffff0c301b612c43acfffc104fffc16600684ba0b300a70b300a70b2c0a62c1807911d80791b9c0781dbc0770f3407705ec1bb060080311dc07e16a807d16a8802008c801008c2d6074017804f81780e240d0092c4b620601a0158047f0d40400181c13423fbfff253011b163415004a426a04dc7bd1d8c80c16d811f0cf40db0f0818b0abc18b0ab878b015005b12e485d16bc379fffc82c1b6c5531b686011b6824a1d303181d2c1350a901352c104fd03a06af13946ae12009d402cc39d 470 = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private lemma cblock_21 :
    checkCountBlock 8 500 10500 0x308855b01e42cd01e001008e001008e000f0bc400f0bc000e195c00d0ea41be01341be00781bd01300ee012c0ee04180ed22380edfffc0ecfffc210055c02e05582f21a60180295009902f01b208b02eb08b004801c846501c49441948390032cac40328bef0314a3413b064b142c5abfffc0f400384d400385f200340991bd44c502142641b281f506741f51d201d904101d91ecc1d800f41d802a81d702a809002a40900a6808f0d3801b061c0452f5c37e2f5bfff23cc26c030426c09c84cd09c89b1005816a00548ab00548ab00508d70af402b0af07201cd81e608480fd08480c42d401e11f808192c240a51d8853819100af0a685370d443dc018c108fffffff025052b04741b304701b21b8858601f458501201f501f049d0c9c153147864a086464a1474649147045e04f014d066411a09ec14c20d414b02801b40afc1b30af809a0010099000c1da056445622b889d309426803a0093057c7f2095482300c41270c602860c5c29409941c01ad022d1acc6f626481d9209405b090408604d419304d438704d038607f45cd05d3fff06844e10f1004306343510c6c3510f083500b8c06504600642453fff10242920a300d80a300d80f400d730a40d7fffc0d6fffc0d50cac02201d45a901d461501d01190fc403419941322907fff0f0028818cc5d414bc1780aa417714b83760b6c39219144cf005c55e1ca812b2edbfff2e4840e196040e09fc21b031c3cb036410d1e38048052819212d03490a2c0050a2c0b80a2bffffffc4e9202825b24c060004cffff0d5c58a0eac0781a8c46409340f2070408a11d40bffffc23c0948035146003409ac0772a7c1e900500030050002004c00212741051270a670a442b206dc0fd05b40ed05b0768070039f004039f003c39e2bac39e22c06441588627fffc5a4fffc3f5fffc5a32a3c9c705409c7053c446053c472058c9c50588036276c03607f4035007843000140180974018117435805ac7d309184e109184e01cec3630df00e724ec60b1478113080c0dd2a4c0dd116c0dc0fa008c07540db094c0da072c047fffc008fffc5fb08c427a08c43bb00243ba0944133053413308781320ab02c70aac1551e47fff1bac7dc100841b275408d047c08d047c1c9003c22b1d4c0a712b8056102839610243e019c858101cc58001c858001c889a01c48991c6c405058c3742af836e0697fff2e347b008649cb08640a2 477 = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private lemma cblock_22 :
    checkCountBlock 8 500 11000 0xe642ce1ad8017032c08a05008bb08200ba08201c2068407f06845e0002c0810ff42881214978264867e145c015224851311d0133072c39a05f40c204bc3992a94110096c39800f426b0d9c2610d987780cd457626d419806fc42606fc21e06f861c0ee80c60ee461b01581c61448620031c069031c06803182021b34111028025215e008912f030a048864503c021003c05680038038127c1590fc8c10091c04009181cb091815409140fb09143111688b7c1234101123073519ec0a10c904e41098a41020845004b0a190f4c7cc118c9a3128484704189a2282c47803802880b9428805dcd1b15d00e4135c0e40654246005c7d82d244f42d4c98603c001c03bc01b0d785a30700abe0e301550cd01541c404870c2052f30e807afffc604fffc01d31909d102302ad1b083d61c843d62628200124829619d829503d429405e829800748c1fffc93a20a804d20a804d1698af80d3040f2a67fff1550ca51f0034e0f54012053c012010c0c5010c7720108be9010899101041d60100178010003900fc03900fc05c0440a46043c18e043c191043bfff06a40f106a052b19ec29912c014c04002e122f01d000182e602584451fc044406541b308c871105c836106ec36106e84c621fc0510dcc0510dcc71a095bfff024c58902485890248c8902441dc02446e71a0c0e4031c18906f825406f88f806f4231104023101780b40b705cb26445ca262c1171974299fffc2990f6c236fffc2972cc85de1f305de05944050d4419e020c0fbfffc103015056007a00b4079c0b3079c48313cc26302d42632a8006d20c006d05b43690c2c2f000242f0002465a002065a038c0dd04687e7178c08415886430d4023e0da05270d9c13601b85312d4843029bc1b803980650997fff002c955002807202effff01087dd0e6884215bcb331f0c023057002216b40c70b600c70b5c0c61ba855301e0120195012006dbfff089c3a70f8415421145bd0bd442520580b602c00b6fffc0b51f8c0b40c981430f90165155899103dc7dc10dc128038c6d8146414a0a1047efffc03626ec616023caed19587641218c40fffc1511b7c9f301906b70d24bd60d24573fffc5731dec150194c434194c1e703787a303744d51410048140c0c12243fff0a880100a880210a840200a8001f0a8001f0a7c2de0a782de0a784070a741acfffc52e24681b122dc13826c3fff08586140218614003c613 481 = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private lemma cblock_23 :
    checkCountBlock 8 500 11500 0x370305036c678036ffff03682d606942d608402d511f008e05e808d07ac1ad01287e918c048902b04891ad8aa71ad42a7102807803f42fd09fc144062cd13088810e12a410e13803d504f0ba6061800e05040bd1e800bc14e02e41f604ea0a980d60a984e90a946310a947aafffc28a04e033d01201e20738a740e301340a481340297fff02944e902903011a900140548047090c04605a0407085406f09d003409d000609cc04cfffc04c0a7004b000822a27c455d00b083f00ac426036c426036c5cd0a783ee05003ee1a3417911d803e204803e31dccee00b877b00b477b148468e04301cf117c0bb1ae410703181fe2e901fd1b3c7ba0f4410a003c8b6003c38417780270a800fe0354a36035476d035076d034c76c02e86780b24330271011cfffc5d902d7fff02908dd159073133b461c36540d703e45c90690021034c020068c297024421001a4d1f01a0078128868c12842e824489772fe82c2135438c1350bda038073c349438f06b045f0190238019023b06780070b6c13421c009d21bc0eb31780eb11240ea11241310ea7fff01845c701842ce018097815a09841fb020c048420c1fac23a1670acd19d86b1fffc1580a70b0303fcb0309dc1e40e085fe0d9c5fe0fa4d190fa02790fa04771a3bfff0740a9807402e0007cb21007cb2000781590c1415933301582fbbfff015c31d015c74d12c7fff1860c7a05149c61c9828e13e828d01285e71ea41930da8cf51c049701c001da1bd86b501e860201e436602fc2d801b836504f061c04f020c0c704a804a84500c6c17a0e681dc0e6bfff006ffff01dc05501d86aa0bf86a40bf82610bf42610bf02600bf3fff0a3026909f85461c5c19c009c19c02f042302f0aba02ec9bf02e80710c4806a0c480700e7807006d006f0e9406e0be42511ddc25000302501dd8102005010202882fd27cc03c2e1803c246803b032803a02481a113f40590d00a2c09f03ce181c9c800e42cf00e4b8d16484661648086081c3a71bc0aa81bc08381bbc1031bb82ea208cb371ce817830dc17812e41770ea024306581a10b885110b880ba120c0af28e0c750ac42460ac441206ac25006a89a006106de197010e131c10e131810d142c10d0598003fffc10b155819a2280199137c1b9031414c081c14305bc6fb04c804b04c839204c439105b439009f866009f465f035c0cd03ecb7f1510201fffc1ed10b42680e6818c 484 = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private lemma cblock_24 :
    checkCountBlock 8 500 12000 0x2f830705180c72ed41860cbbfff30a05bf30a02d700b82d604702d601881af0e5c14d0c4c33b2f6413b30f02f30bdc3af09180700914070168c2fc00480220838307083403e069c03e10c01b70f7c4e904e0718321404518f03ac06083fd05843fc008020b1a80152fffc1520e8415121e873a00d473a00d04900240490024048f023c48e0238216054c03c054803c0cc803b0048067004834104f834004f833f04f4bc904f06e105945ee059444905907a00577fff106c12c031018c0fb417303b417203b47b81f987b717e007e087805e087420d18781650c6c1640148164014818200ec40b11c3fff11c0137067067e06703e507301bd11b40a4fffc0a402100a302700a20bb44880c3c20b0c3820b0c341e20c341e20b487dc0cb423e161423e064023d01c402918080aa04b80a9065048b0d4c251228401420641c320641c218341c2fffc1c1168c24bfffce4d0b000400e682e80e681ae04501ae04c852d04c42de04c457405e457325f40f30c300d523e80f216380f100802a602903be0c986af125834a0bf807b002c66c1ed81920514192128867408ecdc529686dc0158a4f0b308460d083ca0e243ca083006b064806b059415e1afc15d2ac071d0a4471c2abc3d709141010914100091010011c00ff02b80ff0b585ca010c79209d802b07dc11409d440413549690bf0974fffc97318288ee182427806842771820b90171468f00fc063089c1c9089c0a7089879718dc7a203707fa278c1bf0a944270b383290febfff13686a423fc10423fc10423f810303bc103187010216701f7003435c191c7601ca86d01a686d0131810603fc5e8fffc6e8018428300cc19500c828204e82e900182e90a301f611141f61de01f506f41ee09f41f409f033200c03cc0c044f80c048cd0c00ba6000c0b0080844821e05e2fffc5e1fffc1e100d01e1191403d2c7013c10641df005404b135004b135001f10e401f06281a510e01a508c01a4090431509043140900017062426116e44aa071c4b7071c123071812c02dc02e02d80a207e863f10bc0da03500ec040425004042aa0ee02980f142980d0818b07c810309840270ce802705dc4c719c839e02004d00a743010be030114703001cb82ff1cb84d519103dd19108ac266c21519cc0230214022016832c016428b19c428a1163fff01e86cc01e87e30bdc23f11584e108c419f115412411500b020940b006cc0af 487 = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private lemma cblock_25 :
    checkCountBlock 8 500 12500 0x45c2bf04584e6045854e0454404045006e077bfff142034f0908c6e104c901104890105f00fa04480fa06640f904a42780660278065c01c242c1d91d500ea068485506848550680c8b067c0b4067c0b41cdc0b31cd80b30e54e370e5413f102c8ec102c09900dc102164010116404b7163c0e7093801417e02bf056c4371a806e307f01a8149047b05a802905a802909ac0280d4c04a0d4804a2520049134075a0ee866f0b94129008c12807303bb07302b80544036063060f062c60f11d05b111d06e3079463b0a5c63b09e03130ae018509f018509f00c010600c021001b203542ae03544b203c0a8006fc25d00d411300d4cac00d053400cc3bc18b835d04e035d0bb84fa1de418129f0181154007b062c07b062807a07000790f2c4391bb00ae289c72b289c39f0a484b40a482250a4414e394c6a011dc668176417d181007301242a70c182a610fc4680d9041c0c043f8028441b02843411d383042ad813606881ad159c1ac16ac1ac05c01ab0f4c11d0aa80ba1a0c1a9087437c087437b05ac86505ac1432c641422070283011c02207e402206740212a4c0200413fff0410702040c4e004080751c144df1c1402313bc14e016408413b83d3020002700f002604740260470025013078201c027901a82001d08200090014909009d008fc2c808fc03f08f801f04d001f04d001e091001d00c801d00c801c00c401c33f000a059c01afffc01a0c200191af45c8055cb8b1af04d300f024725443420b4c8f101708f029908f0068c7aa0830aac14fc649176cb45fffc2a812806b300f0a8d0bd8093195ceb604803ec09c43ec15dc1790ea43ea094c317281c0a00ac83df0d701ef03f069b29b44412f581e72f58459078c10c046c02004680cf01ec1da123844e04a44ed11f80d404782150df8146122c38908f01f119d01f0248c56e079407500241150f5402e21283742127fff238429239482920bfc04b073c076298c138018026a00e826903147b101307b1012c25f05881be0584aae00f86f000f481e00f481e00641e100604fa208c7f310547f310507f20efc3250efc32408200f302fc5d702fc1f3029c1f304c41f204c009d019809d1f1c09c054c01e054c29f04403220d0c25703783b6039013a0e9c7890be45900be0ca421e03271070e9f021bfff1cc497b092c0b40d6c0b308b80b30c685a70e605a60e5c5a6163030915e0309037c308037c307 494 = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private lemma cblock_26 :
    checkCountBlock 8 500 13000 0x26fc3b325b83b31a101271a101271a0c004077011a1a6c11a1a6c28b04183271a684bf1fe8f9923800ea0ddc6b213a84911a0028c018c8eb2ae84dd30c805914b4059fffc05811bc19b0dbc19b1f0c19a07ac435109c14701f0147109814600b414500b42dc00b003e1c74743084422208442220ad43a40ad4c7000f4a2c0b33fff11507db0318b9e1258d4a0dcc68e2e9068e1b8068d1b8019d1b7c3053e17fff0d285b514045930ef02680c540f713945a71b343971d841f401c01f31df8290108829004f874208bc0dc0ba027313b827313b827218fc2cc27886b20a082f00b20b4e0e6c8dd26580f5041c047063cb48040031b0040cf0003c229030840414802ba39042b908ec46c026034602600fb025cdfa003c5950fec11a0fec5940fe81fe079807124981ea02841e90e740040c800040e700030e6c8610270031027006f026c06f0e645703868110268c14e04b4026fffc14d243c55e0814431fffc71017e070f01381ee01341ee168c05b009805b009803021cc05906300590eec3500ee812903882600384c2403844d602644890260028019c355020435430dc4cf1a8409b13ec09b13ec26713e826613e4265021868402144a622440f500502e100509260b447940b443430b405de314c76703a83c903a8204006c2030b7826306601ca053c99d2cd01b310382d104b06a40db89f80d2452c1e808360bc01b20bbcb3c0f7068b0a7c24d0a7c24c0cac4cb0caca690827fff2a486ed1b9bfff0ce451309282b716d82bf16d462e10382a810342a72fac0600d600601cc80b102844b523e019700181d80c4c1d70c4cc151c543a412c4ebd1ad3fff0194219019038206a4002068c00207e022b24e488e027820b0e7044428a844326b44422720442fffc2e801dc25606bc1e606bc503072026109c87770b6c238141c23b03901defffc03122542122ce42110d0021104f07b7024c1ba2a24267146c105065833500f04d526641eb09d81ea155c098002c098002c34b1dc4a5d2e8c7c208c09d116d860631381cb0bc40850bc02782d0c2780a642770a600a0fffc0df2b0c3a324183f629dc3f52cb82361ec04bc0c4823c0c4823c0c442cc0c442cc133c2cb0bf025e1a2810920ac2f731982f7fffc3e604c43c508a83480098348211c1ec01282fd0128432012404f01240090120009011caba011c235011809f080409e24fce7a039c43e070453e045c218 488 = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private lemma cblock_27 :
    checkCountBlock 8 500 13500 0xe7ffff186c0cc0dc4c4811a828000ac60f181876416605e212e05e214a02580f1438a10d006810a41e40f4c4480c340530fb444703b03f505b442505b442505c445702942c71fa800a0c6000a027c19f07e422507e0aa42b1064e0a9cba714342df018c32608bc8e708bbfff08b45d503386bc03380790337fff0337fff03300b5032c43606b816e06b860005a855306b472600c896400c86af2b0839a104846e0d2406f0a3c81a26c4319114c80514a85db11805db0b4c5da0ff851e0410841040c53a1ed86411118003019c82f19ac39705c4864351cf6622dc2a523f829b154c31a084406f08447320078732083c2820d3848a0d3405302d028602cc1d602cc26102c873d045ffff045bfff09b047c168447c0c502980c508b50070ad6320439e08242dd0cb839d0a943c90a942b80a902b817b41cf13e3fff15a3fff26805360b681211660948028425f02841290f5825e018491301840370180362017c36213243610db83610034576023420601380e61cdc0e61f404c42b1c8000e100b814883b10c183800dac6fb03d46480ea033c0b5c00a07cc01707c8016031c015031c24f031824e031424d1fd808b04c478e05785b905745b905705b82458185156820c002c4ca072806509502bf1754412175418918ec57118e81f913ec72f056407404f40730c4416002a0c8e02a01f30313fff0c7c0a00c7809f01bc09f01b812009d4aec02002b4155028329200ba08ec21e08e82aa14042aa14042bf098cbdd00905cd1c507202e8c7bd21848b215c053601d06c400a81e80e801e72b800a0285801119e84eb0c540bb0c540bb3780155fffc1541920154024c29d050c6310508546049c551050447105047e805001e61464b70fffc7bd01bc8f601b88e52c8c5271c244f3012479d1480095069406e0694094075c0931478093147409214f409105e009126c835305bc09f161457116d8b351120179093c17935a426c30b826c384826b1ec070d07345a70ee46141d806130b6ffff0b6c4640b680030a0877506a82cd036041b06a441b06a041a15740ec08545e70854d390850325022c13d084c00d300843f109c43f0ec407f0364a1b036081103601612e8c16006d41601d0815f09144dc17904db03dc3a1030019d06000d41c58880031c88009085ca03548f0176004a1ae00dc002c07d025840e02580ed02540ec025463002506b60f00b170f008720efc8b0 488 = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private lemma cblock_28 :
    checkCountBlock 8 500 14000 0xb8c3fb0c8c3fb109406c07040b5070459b07000c2fffc2d104d42d104d42d008ac0de03b07eb15105980928212092421207342110920567054cbdd054c26005480ca05480ca38c458a068896f070c33b163c4830c5862004780920474cd20b18126055841e1e285911e2405e00f00f40338ddb1170dda13d02a70a44c9f19d49db07c0b260c7413300dce2e00dc51e04704ae1a0009c077849407780e903cc69f07641a40cb01a40cb01c516dc0ae00080ae16d840916803420f00342114806f1c884b71fd040c1fc08641a34445125063b125063a05703cb08fc63910cffff04e4f5504e4d9704e023b00a037536d037534dc2bd0714110071424612bc95116180ac08300ac01f43c907640f207640b107601b41c80b2b00d434a00d4cbd008c2a100880bb006c864006c2bf15189f0151875a151401e01e001e05c434e34e064b04305db0bd85da045072100340e90dec87314c438b16b0ccf14200a40ca419b141c0d20f245e6159cb3d004889a06783e80d3400e0d301b50d307300db00081e501d015e451037481cb10200d91ac80d9295005d0e044c123bc1b1073862a07383bb07344e41ef81ac10743ea051c3e910703e9106cb3c2bdc35d04680e1046816f0464d4b0fa00cf29f036b2264ce51580033158022c02200d4021cce211a0d4b119cd4a127ca851278b8f145c5532e1c55304300a339c41af13f01af038c1ae038849116ec8d1002414b002020d0de8047fffc0461c800461d143b11fa00200f14317004809a004428f17f43152bc8c4526549562f383810094610017c60f017c110017810f2f1838b2f1412c32603f50064c83042c26908f451708f42c408f005b08ec9fb08eca60060ca5f163c4bd040c47200605c816e809f065409f039409e23d816f0e006d70e00548024046808644ae2324ed5348c10c1a7014b13c41f612002640b30491017c21d1b980ab0d6c39d00d0362122039c12205b8126c90e02e82cb096464801a808607c43b209781351c080501088efe084810c109041e0a7c107212010724480ec331c400065c6480bf8647034878703446b7096057909603bd095c5620cbc77a0cb871f09a048f09a0054fffcc2cfffc5d30b3816e00b44da00b03a604180a104180a003240a008a809f2ba409e379c3e31c406b117f461700d848c01f05ea04b85e902245650a780260a74951086c950086cc1a1b0c6301b081460e7c0da 495 = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private lemma cblock_29 :
    checkCountBlock 8 500 14500 0xc1810507344ae0c149a709409a725083c61dbc03605e043902f012c04c412c04c44371a08af11a0835205bc3600198205019880efffc3690e30240136c3880f7035908b8387096427909642c118902c118902cc188c29615d035d065435c0e505140388514038801d038401c0458078045846704544ec04501a805943fa067802b28c002b170c02a012c09a012809a0128099238c9711318971101891a2a6496f0eb815b1a407f20ec00c807e063624bc17702e864c0b3c64b0788a6d034c5e703480b61b00029171c5f509f03e802340c213180c100cc01d00c81201cbc0a825600a82f94fcf2ce0cf30b581160b58116112413c07e809d127413b128ca9e24e830a0f5024a32b01f902b416f02b41f802b08e1222820d084ffff0848f972eb00382eac038272003700840361a448fb043406020305502658550197848d060c299321c0e902c07070f8c24306d024f088c30e0888c050888a9208840ff2c441cd04145c308100290b202990b1c299264c298003c2330c201fa0c1c179fffc59c16c008101b45ab0b743790b746ba0b706b926e44c9125008116243361c0c0fa0a040f9145004e21dc0f80274be8083415a083015906e00a61ad45dc0a387ba0a382970a0c63f0a0c688097868807dc43409c843303803f50e049ee0e046f6030402b03042260300821210066b1cd3fff16a856516a80fe0fb859c0fb83b918cc34c1df42352d74249035021b03502ab034c2ab098043600c432e1774115255c114369806b0aa89f820ec9180ecc42e1a4424808bc627006c8c0044451f04441250440124213c45a06484590644458064408e0b3408e017008d017039c18dc7ab05c46a62b840102ca800f0f5877418bca0d00ec2ab1e887651e8466a0b384500b344501440334014c333014c7eb07c411407c42c907c00be17cc9b91724891077c0e80fb848001d45ff0fb443a0590266058c9761d6c4731d6c343fffc43b2ad843a21f81540ebc0ee016455a0f301f70f904700f8c272068027210902df108c2de09ac68b303883b1b1c07e08482ce11bc06714a860309cc60309cc3cc09c81840db454c0db422c0db00ee078435f0d945200d906141e904c303e01bb00a863d00a43b300a43b30c540fc07900fc1cc80fb089c1fa07041f90704c9d098443a0980439165c4e01881064040055f1dc842203e054403e028d03dc05800542bf132c18d11ac43a138c3fc 495 = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private lemma cblock_30 :
    checkCountBlock 9 500 15000 0xd5000808200080278007205000601e80061a8834429e851d3ca4caf09f82610d6c3270d6c16d0d687cb06c838006c41e118485a42c3c1180d24117061430a20dc89f44780c5fffc0c408ec025086010508e810500601040ae410407bc45b1b9445b0ef02b414300f611740f5117059b00c8a9e3aa088a193c88a12f03b912f01c612ec3b81f04513017c4c901784c8004832b0f180da03e438303e4279220049604c4ff304c405b0ba8213138491b112491bfffc0eb1260d7501502d112ac5be12a8743041841d038cf7103883310e04c92091412e110825210c831e16b045210241ee083c2d913490d4134819504a403004a402f09002f4090018a06a46eb02e45312d705310bf80700bf806f1eb83f404b403404b450802e050702dc6b102dc60b098c60514946041b34bef032454e0b0011f0b2011e1a8455f063c03011748e61be08891bdc17614d02ea0dcc3bc0dc83351ff8106022415d0294a9302946343cd40961b2c2710154061fffc0600fd84a0017001d01706871c801ab304c1ab2cb403b1060c81005812611381e503201e407a510bfffc15018ccd50062459c062059b01cc45601cc1d201c81d2025c0b116940b10ecc17f135417f1354991135025f0e6825f42b0f9330500b020540af146043905b44380a3c10b0cb010b305410a1b400700b800700b808240b7c5f20b78cfd04ac54902c823e0ef0b820a2c22703d403303d40330cfc0320eac0322be0031194403018dcb3b0108198226814522681452264144184c04913cffff133840e110840e2a6018e068418e092018d2f3431d00702120fcc21204c0028063831b19c831a101446a33a47710d7c5ad05847970e004ce0dfc4ce09a012204b012204b084f081c106046c84d0e9c751033c0450b345270b305270b301751504526126c0e60200362004c346004c16200484c800482fc00442fc190886b1f5070006889d809ec9d812347a112347a108f4c121c8c093125cb280908434072c6ee112c260070c4f9131caee0b3806216dc06216d80610b442f93b182f900348cd0887fff36b88460e7422b1bbc6bb08345212c3c0f7177844b0f3824723642c72ae42c7137805e137405e123805d10008c30fd09580ab8f3d176c336028022827088820d683720d6461a06541ac0d60fad01ac7e201a85cd0df8234069079f31781c131746f418743b6187407a17c00b9047409e1554c9b0c18391 494 = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private lemma cblock_31 :
    checkCountBlock 9 500 15500 0x4b4407fffc4071433fff25e40a1169c6bb10c45b11c8c9dc1c8888827b860d0e2060d0e20206053420521803f507f8d8a116c0bf0db80be16bc317047c3d923902e4240c2b91a80237307427418640171ac42731fc40652f20201247897bfffc28931a0830226833522683350828334082804c082407425b8073172410525b46ec3e7447f08c024501dc21a496818d1b3ffff1fc4a7603080fb1cec0fb094c0fa39600f934540f934540f80b4004c0148430377843007603ad075c75f10d864310d41203de44893b5c00e03941a120f838103083810308f46030420203006be05e502d01ac21a182801521e86270810362046cae801ccae701ccb7201c861f09640ef02f40ee02f00ee02f007a02ec0381cac57722883610bec1030c5412517382b40dd02b30720a35052846605281ea06b808006b807f06b41e8310cb051de500022ccb4d12445260164bf60164a7d01602cd015c1da07d015d07780fd0efc21519fc4160f5471b0524b3a052072e05203a604fc1ff04fc34f19d80b919701ac04400cf2a0406b03f0d5b1c7033a03605b1190c14604640630e2032a2e5457327b05731b2829b01d818701d831401d463e01d013f0cdc17b0cd8c9717445a031e42cd0bd4e9f01a81d709681d604dc1d604dc0860a4889c0a4807309206f3091c8f03af81c8fffc6cf11dc47a078c0810e8c0b909ec034033c033011c0331eb417a187415e16d4a7907c40db02bc22b02bc7b802b816202a8288163c7b7279c0fe1d04514075c0d800940d7235839e125439e125043e0e2443e07240cd0de02410fe412701149ff01109ff06fc49306f8469095482b03b85b41b0c2df0d20f120b180020b14002307c7e13a3ffff25a7fff369c91d161ffff10f821906d111517fc1d5077857d17cc09017cc02c194402c19443b919403b80a7c4fd04384fd0438c1b0be822e05080790504079090007807e47ae07e508407e075c248475b2bb40de0d1455911ac30911a803400e48f300e45c200e056d1c2cd471c2858915fcb3b15fc10705e00bd2384bb107b095a141ffff0f082701c6c174115c305064008917882cf2118a8f005843906544391af03601af036013c435f31b035f0238146140493122180b919a833a0e6062a0e5c6ef15c810a00b810a0b6845307d845211a80db01f8090123861d102c1e2102c1e2102850837900e11d701380d8812401b03bc01b03bb01ac084 491 = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private lemma cblock_32 :
    checkCountBlock 9 500 16000 0x12682982d306872d303e415881cb010c3e3101802610141280804218037429423f402f26745dd0a300a2103cf4c0de10ba03e810f054010f0dd82f10dd822624c02a8239503601180fd0ca80fd06543600ca48a10a5899d070815a070418502b02c2fffc2c1fffffff07c048c30540e026301df13441de134464a00b064900b06491ff035c1efc35b22d0b0b3648170333c16f415c305264cf6d01f0058079c41505805ea057c046128066112640eb126426811b05a0131060c0f6c238014039d013c053013c3c20e888462b18d7026b000917f4439028c43802402501e2c4370e744360e741f736d038702243ed48605da1dd40f70514225004c896053c0bc17508451108b0108bc2340e702190a2821911142181278ab1123cc7128d003c0dd0be116585bf07085a9008447b008447600800fc06200fc35806f3177c6aa03480a90348bab0347fff034058403685c60b905c609b85c515885c50ef05c400f46bf14b40b5123808d190c376087c1bd228c0740cf80740ae0073099437f16cc2240cbc41416c80aa03390940338b5903341c3fffc7c2001010b1fd40ec00500861b7805015900500d9406422ec9173f58eaf076852f115c3fc1ec451704e051704dc09004dc76d04d85c110f450b055825d055845905543440dec3430f5c5db145c4890a4c7a9056c37305680c802181270a283710b443710b40050180426411403380f3ca43113c2a609505d411c03c90f803c805d44d813e860912b460913e043d0d781211acc0390e2c03822ec53b17442ad38fc53a16a06332608ee11a3052c1d503b41d5055105ec0290a900290e580283e305b7255c059393005808b40f60af80f60af469b0dc40c20dc07720dc022007489e400a0d7800a07fc009cd7700983790824379082037808202190bb8d3f07f040605bc1460f4829f153429f011029e019c29d11704c9294006313989a630f455c057c9da0c7852030f00141ed401421dc18437a094235144fa151023f0cb023f15440a508500ce085051e00500fc0ac08790ac045b0abc10c0218541125c473125c472003458b0e6c12c0e6c12c054012b103c009103c27610380d616940d6029c0d5029c57d023883002985950a4436a07c4353008c4191b880971b8889f005414512dc14528609a80d8ccf60350cf60cd060214982ff12340e7184c0e718480e60f804940f8021a0b282080b2820804b800b04b8cc2 495 = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private lemma cblock_33 :
    checkCountBlock 9 500 16500 0x1bc51122242aa15b839c01a4083223c0830df84ccfffc3e00930062092c7db10e84bc013c40d1a2032e19808591a1cfea1a18af01a18d6b0cd41360cd411b025855b0ba01410868ba306005c81bc46343c30958022495815842ee158403e042803d157c03d2b542ae33a06d521acca805c845204d472c04d451b01f81fb06c851a04702160470216046c215046c214046828905787a337988300ad48a7099879821447970013fff0010437000ce330008b0c382c70c09ec20b05b400c0b9c04b0a0404b2b3ffff0468234049c2381d30116111c2bb15ec282011828240dc2810b0028104a436f0afd0b900949a200940a714c439f046c64b046c6c804686c72ca40de23741da044922f027049f2ae843a002c63500282e502e04ab01f002001f00d501ec39e05680171ab87f70f5c0b115080b01504b731b03fff1afc1501fb4150134c14f134c6580288592063892bfffc0372eb4037051c0f22d9496915900b903440b803402c635cc35d0adc35c0adc732260073214387311b90132238013206c406606c406620f81301ab012f139c35e3ac92970910a9c287c39c1fdc1591fdc24d01f820b01f820b01f420a01f019c07b01fc08c473903404c803b01ee18602c322701bb28400fa1a302331dc4233087c03a01dc0441d7822c0bfc22c22507900f5087b0ed82bc0ed466c17c81ef12b47c71ae503303fc7a230481e709f412f1bbc37207280e8072846b07240990dd415c09a014811780361178036119c077119cdfa01f0d3c119850001701ca01701c90d480f708440f606e01d808408b7003514c00342b815e45b01c141c809903940bb8e300848e2f036492103f418d06703760d407180434497043432301505350150a2302b436902b43680b9435d00f04fd05d04fc03a49a903a45d5022c175022846101d846604a41a30e441a30857fff04147541134754085c773101820a0641030063c23c07ec40e0d0409f0a5817d026c27d081085f32d44010c985b81f3028b2ab091707a80d807a805907a410f007427506f44b703a44b702e44e601f020901f0209008c1680e58be42e37fff2e341981d14ab312902340a0cbfc0a4c19d04c88b60a444d8178c56303b0165008c1640c501640b5809036947510424750136474f09148a62238338045c3ae0f382570f342570778256020c7c33d30267037c09719d033627d80bb27d855b2c702572d142a907d82a8 493 = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private lemma cblock_34 :
    checkCountBlock 9 500 17000 0x17c6ad41006250f4033f08e06f008dc9311a7c3e60c003a9058c3a9041c02c2c343a702d803b33ac03a264074a0a38824161426d05e85d0090c0fb29d06f71d1014801302ac189011640d40a800944e306944e303784e203784e20b8828f0b885950b84a7922b0f1d02941fd1f5c35a091024d091002f386824c07382ca07382ca02b84b313754661e881ec2cf806f08f006e2dec9fa0de05a50a3c1ef1b7c0df0c6c12c0f504a917c498f1c5cc4109541a00bdc1f50f2407a0f2455d03783df2e8c935009c1730c50625045c64d02cc7b7298c29b332029b08480b6084850d018822006c4220225043b1e8472316050ac086008107c02d913084a913044a815845740a2c41e11cc504091412216581221700444376840837690de011c2dc12c89c53760b7a0e8827c182836315d836204c01c904c02e604bc88704b827d3a6c612227c7e134fc820021464d02153a6018842d037005a0a9405a0e2404d4e88bbf37f87d5132015d36682d902384dc0234111023422802300c503a81b2086811913d4a1b02e83ed02e83d502e414102e014006545820650e38032023421089ba0bdc9b905305b401282c9012421701241a0117409202ec03202ec03200b409002e409002e408f351008f20700ff2fa817c19b059106ac591126c2590268024131402f0d1084d07450b2022cb9d21744de2f884de2f8843d2b1415104c461f059c19311b837400b437300b44a1288c0670040632083c63110981f507700910770213076c66622f437817c8b030a353b2179022b11384621ea8288166805806d0058092ce2b065419f065419f0f9019e0f9044808d8361fffc0980a504f804d81ee17e428d179c31207043110704311122823b343811c2b7c3f734304fb03e02d4084c02425440240c1c0090c1c05326e02f912287cd12248122fa825e143c64304341310c68131143813007883051a804f510e84f510e84f40bc42e608642e502f82e502f81e902f42f900303891edc07a1edc572079410307940d80a10528027475916fc0da16fc13816f81370478137266c136070c13507080dc02a805109cc05103981ed1f2016f29588f8424c68c424c0e11e2810302cc46507b014910cc28915e064d0c18a680c142df0cc000e04e000d13e446b13e486613e0165002416500247cd002035a3d2c348188c3471ccc14206c42030a7c2020b04201109469610909700ba41e002201e0 499 = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private lemma cblock_35 :
    checkCountBlock 9 500 17500 0x3e00e503dc1f712a01f60cc80aa11d80461c4878205301e8053000803480080f240070f204110dac41112bc41024d892e0fc132f02ad21c1234e61056c72f1a6cc5e0e385501ddc55006a854f15e054f15ec0ab0934094025c09307d85a10d2c5a103344940edc49439084930ba04930d5c0d811d000e0918a0e26882c909b4889044488815382251e644b42f3010d1da010d02d010c04881b203082a5030816803042b0fffc5d41107fff13680bc051c3ed13640d613609ec0904d660904350091013312080ca085056908ac0350e180353b40034213c03323fc0331b1403223f83c609740bb08040ba0d9826f2c3c1b8fffc137fffc136041c136041808924f804c12201bf122025e0f285f209d402c05bc02c42280bd154c1f6061021b0974c321af40e208e021022148330400ed90e9c1ee00e45d000e412c00e00bb128c6ea1ee86c30f740b210e4990227098f03e02a503dc2641efc10d0bfd0f20b2c23417f42d50df43e61f7417c1b9417c000c184212418309c00700e940741f280741edc073246c5d4159401d04e801d04e401004e45a604e01b404e01b404dca6723605711888458050c45825b059825ac2fc03f45b102fc5b002f85e602f837808cc6030c746032154602215063d0264139026413900943c51cac3c4fffc1cc1c380d420ac1fb20ac55c0a0855c0a08149033005004b440c04b04280b204420b2029f01b410d0bf815b2338ce9041475f146454c08543e108ac0e407ec62f1d84408097c0b427a00b40280531027c552102466e10204c5008045e008045e007c45d007845d21201ca1ce00a8211c0a80bcc09100440910047fff004045f049045f0490365048c57b2ac413204f40de39c402a1d6c0293a40440032c440123443f0c685d008980d91c301400aec27c0aec14d14e82110d88cc7158c49703f422004405ef0984e0208400590b34058107c78d072528f0140179266c0992e2446c024c14c024c3340248780002c8ec02988eb02988ea029456c2b8056c2b8002b12e01ad12e01ac0c1c1ab178821c083021b1ac428f10d81db1d849b702a0319124422f0eac22f0ea8107283c28402fc49722f41a9049901b1f4446e133446e133046d16b85cb0fe419a0a300e30a2c01e05dc12a29a013317c81320128132050013111dc09f11d809f29dc09e06180e605e8626034893e017d05b130d0971fd09421fd0485112c4850a94484 494 = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private lemma cblock_36 :
    checkCountBlock 9 500 18000 0x14e00d00e900d00e902af05ac85a00e82d4015c33c07d416d07d042a199042927e41231b5812302841093160570316090d02e82ff21b037e08a808700f408717581f71efc35717fc3b30814e8e0814a7d0810e7d0e4c5071f646cd108857f088401a00ec00709d000634b88d518c88d42fe03e20cc85310cc85c70cc45c6070484011c023d11c00bb247c0bb05a45d305a01160fe49a00bdc4ad0bdc7690390c1101943ca02800c6027c295179065a0b2065a0b206590b1c38b0b1838b0b185e3040458b03212a3040023c10ac6920354691397047a135c6900bc01061358081135808111d43b211d052efffc1600e5415f0b70418133826a133826a01982690a0426802b026807940380794267079021307908f5078c2d5078862607f45e7071052a071016b010c52902f852802f46fb074cdb505d407c32c407043388e20cb405717540871a400862cb038516bc0ca0484384048413a0480139047c6f10e88bb3196c41c014003d01400c4013c0c40378a99037823c0374964044c5b810504d8104c023104c37a104837a104437911a077b10e04890fa82334940233128014e127cf32096045005080c605040c50504054023026008143b70660229065c84b065c23a062887402e058402dc11e0e90909102c306102c6e502c41a51cb41a531101a42d9c5721e100cd22ec21d37081fa014c091014c4230e404180f0061904606d4007cbb107949a80ba46ce0334c680ddc14e012414e047c1f603c80c604f00c60cd41f509141f402a01f3091062009100c801040c701005430100794040c05807985920be03700d2859c38c420d147cb17246108f04bcd352d18021174807909a000209a000212040f4001c0f3001c11308509960f60313015c3130d3082b1018059fffc17b2f8c00e10ac00e073800d0bec462283c4831bb85461bf05461bec0fb11b80fa03841d1256cc160944113005011300501120ed05ef08c03d40e98361085813802442f2085474f01a06070acc93907f082807f0aca0cf86f717ec0c213740c211b00c14b8c0c02b740e6142c00f51acb1105993e700fc28a00fc8891ad41e50391201170ca08243c2c724382c621e87b80dd902e0bdc0ce0d24d6801385f202b06f702b03fa169c0d852b00d8326c0d713203e2131c00b187444a18e810723601060ec010606ac0c509140c50910db31698db2066d07c03a8f4b06692bf066450b08580e6 498 = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private lemma cblock_37 :
    checkCountBlock 9 500 18500 0x17d40bc14000bc121417612141751210d87120c28e120c0f000e86d100e840400e452b00e426601cc72305ec1ec1b485bc360072140cc0dd12a40dd12a040612a02860a444b40a444b308c03bd0a3c16e16e016e04c41f5008419f1b5015f0a2803c290c03c128803b146859214647cd19d813e1f982b51ed817f14240941ad484d185084d14f46e307101f31624a0704782a306ec35c1f2820b1a6c20b08f820a14c8b1a1f4459b13a49d309a04590f1c51f008c16228381e602e0635038c9680388a44016021c08f43fa08f45ec181061a15746192a8cb1a1b3c707059083c02bc59614a4b7a00544ef00541dc00848f319e494d0f882740f88273fffc2731e7427213741cc0970742028c299028c281028835024600972f980971f2c0960484654048065408c80d506b430406b412806b01280f5c6d409386d32bb41cc03c868c03c42562c8c4c20488f3c23f002927e802919d09ba0720e70010801e28643340b540921bc029304b829c038429b041c29b14b829a14b80a214b40a12ef0691067427406743b70114259011025907a823108382b7016842709b8ebe036c21b12e41e60cf41e50980171027817104ac1e806543750bb92140ff0174005c4201f4818411ac37d0d3804e344c0ebfffc29b036407512109e012101d41e181d42c801d30ec01d20ec03e4170c6f3115c09c0a582ba0a582b9001c06e145c0961ab009605244a508142b410ac30c10ac4530828350164435010b424c075424c3e5c24b011424b011024a05b8249205c37728445c207686c6101076007846ba0e7458e09202a308c007d21cc07d0af00e007ac3b8028089c107401d16b81fe02081fe331c1fd0088a6c4c480450eb443004903f3048cc8304e47e508f01400d7c14011b013f05d489505b8138262864d18442d616b871b0278277027815912f815803b02ea28182ea005c2e9005c26d09ecf780e143a40d8801805b43a321043a20668fed04a81540cf81540cf43f70cf499c0cf06e109043530bf40b55178373254cbf806880e4190c1a906f01a81ef4471012c0dd01283a8165c1a015942571590446379c22c309022b2a1022b050410e05bc6f305bc054010400d05b81c005b491301fc440038c2b302f8651214c8d602c419325282d5289850b215856201d80951ae44121d3c4642c2c111053011109640af0f6c128045c2eb18a409818a409818a0097192073d02d85a0 498 = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private lemma cblock_38 :
    checkCountBlock 9 500 19000 0x284188019c188019c4a011440e42c980e4071c33119087bc0570f2605fc0481d885a21d84c040eb881d02e0c0202e01b00aa82b405d87bc0fa40560358a433448740047c01a047801007a80f50c2864c080c64b00a41d50b502ce12902cd10fc10b10ec2cc2e003ac06303d308202f90e3456605bc5590fb05650fb00d4045868e19500b0101c5400be002c2a9030803300270478027057802605787a30574abb05704dc1118e8d02141a70ea4158000839f10b065f044857914d44930b401bd03d0f0b40e02aa06580bb1e782ca01c00fc0d8c2c904c022901002770c98a96111c1620d582d104582b816ec0881db4012229c58e02d421002d044200189c0001806c0ec006c124406b1de406a36d43be0d29065171969c04e408822ac3781be495321a04e4219c2e403402c203403d5033c3d50b283d444f83d30260f45025c3cb170416112807af030c06b127cba312781c716b41c60e50d88026830202680070264007108c2dd02bc3041d604350b1472208a84e008a85fd1a8c3b721140e404ac3b604ac3b5224843e07e81490a6c1dc02680220f9c6040f9c126010c04f044804f044804e1fd86c014acab40c786fc0d6c20d378c20c198003906246431efc257028047006e819402b019421e49ca0874475087500f1dc43dd08984ec2b14944072802d021402d314c02c0e4002b13745aa126c84018946b6071048e071083e055000404e027404dc0c31d0c0c31ec40c20b200c201b00c101ac28b194428b20481d742b41281e6428921bc22401f81360bc809512047c10c549c1055c03f17a803f09c01f117a467610dffff022002e037807f0cfc43c0638b250957fff102435403c83e30b203db01f448020706d41bc8d6c1fa85c53a049ee160444f0c309620c303700c2c20a0cd80070424007042400604200061200312021c31202183114648310103c31020dc30f20d86872d3091b01482db0144291097874017a895b119c84d186441018607771bc800d20f41eb20f4c7501f880201f45b7081026e143010b003c4a90ff0054289462e092430432bc536340053503f0744028832215701070bac08c0bac08b01450f316e40b92b4820b1e941713eb42af461c2ae303c2ad3038b2f1368b3d0e300610e2c01c00ac02200bc02124a4020097c4d705187c90518a5305145590510ac911f80500aac05000a004f1348bc101dc21017604a109ec4a129c478a 498 = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private lemma cblock_39 :
    checkCountBlock 0 500 19500 0x27939902783a419c807301f407301f002c011c02c022cc0c1008c0c035c017170001616fc016128c0150a9c6c41dc06c303b4b3c0264fb517e006117dc0611da440916a01270d1038301fc0a4184829c2fec7822af440f03dc08830b80880de48e40120e950ff0e1901089b90ee434415c40a926fc14a0e8521609041a903fc7a80684a9d12bc41009f0e4b07481b608ac09e0ba8336011c335011c0e4011854202143fc11201c0111c1a819042670c8c53b08d486708d4b0108d0dd70910aa4112809100140910448090153846f098c0fe1534398487852a4f182134f145b605005b60eb03280a246b417bc12307a8a9f07a83a61c18d86027c15e1b4c15e1d6015d181c15c311d41a22ac7a0049479f041c23c02b490112088c9117022302ec10a013037100109ce02e8c0104fcb8b0f34b8b16c8b8a0338077161470404ac703031c0420bd924805c854241ec6000d089500c9c9501c2449d0a947b603c08340a90561052459e05206420bc429417e802d08c492d08c492d08c01f900f017d036417d243817c16301b417f820913682ef0444eb80444c91044015e1a7c34810fc0fc1a789150b6c40605a01c612f803818ac80f0254b2116e8b2107206f71514317151022b2f841e0124451b27d45c60310f6500681f506e40b019e413a0c1013a451813900ec1383be01c54114d6416203d2132886a13283db01c407e01c4a9e01c00a91ad80a817000a814642fc06104730f606b003a8222209c619026c4d50738390094c390094c38f0da822b08ec0c219e4be225d851217c00da3be005d221005d02f805c0c8805c238405b2aec05a058805a00640590060af210c055621905011bf40ca0f00dc402c432e0a040150fbc2361a3c2361a3c2ac0930196056016e055c3fd1d20cf80a901311ba12f419785fb24ec0e402680f4043c331445c733063ccd6159469a1de420014ec20009102dd1c2c89819f08282e588280e040ef0c780ef046c0ee03ec28d12848d1128014206ac1410d6c141078808e0dbc0452d90b3d2d8ceaf008cebd048c37e4d90b010eb45360a081510a081500a0417b0a0025d058c07d058c1fa040c9b80248059024805806a00580c2c0573ba8022049c021049c2aa049865a08481be1e3017215302b90d6448517c848519fc484348c4830d8c263050826325288d00b548d00a6c0f92220a993c40e180438506020c2380bfc6c719680a5 500 = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private lemma cblock_40 :
    checkCountBlock 9 500 20000 0x9102ad090c13907482040ca81b9301c72c0dd8aa808b81f60dd41f51e88143056003403880220ee00220edc021058c6f92158226120c2263b3804500fc0f500f821624b421519ec2b0025c33f1c5c0c7111c0221c580c606e40c51f200c50d040c40cd0a7508442562288cb10f780ce04e04373b384363de45c42d14aec01e04e701e0463030846307c01e60150300052c0ab00882bd02d421f184821f180815e19dc5341728268281000638d80051d440f402140f4064098001803370b2c3370b2c20032a020006ac77606ac8b806a8e960ac0e9503f84f61bccefb184062003289eb183c76c122442c0e9c2ea0e9c2e90e980ab084c37511b8375305c45c416816307443ae38d041704c04bf33244bf025c3b30970269096c3b21df443a0b3443a0b349370b309361f0c1360e2c11a02345ca0e287a22cbd25814b07d71ee801009cc42f055442f055042e0de81ea0dd42f20dd03831a4802429b3fff006491c1d9c1d001101d00110b02010c30404043c702043c600501b8004c2e20ae0b220d687fb08e80270d6402704c0026fffc025179487b123473c19ac16201f42130dfc28f09385dd0df84250298372029432f116436d11601b2089840a08986da03d00450fe881e0ac009f0cbc9921f789910f1899103487af00f83fe0c3c113045819a0c3819a0c3446815241a401bc0d702340d7023001c00ec21918140b51810abe220c03c14540bf22083b008749a0035c4aa035c77906a0da6264cc83102803801ec03701ecebb0950411094c0c30da811a0f98119080811809cc1cb04b032604b009a043c09900a80b601c47090a2870908540c71ab4006101c0301a90030091002f092041849dc2b926ac201119c7640a68054001008a0010089000c01a262804f09bc02109b81750e7c0371298036084050413086fa0de045d0f7445d0f7045c0f6c45b1b6c0e900ec0e900ec06600e81a105d01a005cc1a02d1419f040ca0304940d7246c80c1e5808848e027745442771dc405a34c405a33280590678059122d28e386006229a835d003075b003075a002cd8300281e90e941e908641e810241f610240391d601f40ba06d704d00750b9c15b0184aca030519103040a403002c203009bc02fc23102f8320301416f0e2416f02bc9dd02ccfd1091820f3c38026023438826fc02c135c30d135c6c7002c3ff002c8af12908af04d0c3304cc2c502942c510d88b5 498 = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private lemma cblock_41 :
    checkCountBlock 9 500 20500 0x9f07610ee40e90ee00e80ee0ae90fa43fe0fa40c513c42f80a6cbbc0df410d08c01a409204d10df05c30dec5c3043c193043c4c1093c3f0093801507885820220083027c1771b981771b9447f0030240003059d10a45a702186f702182b9058803416e009516e017a19584e20ac01be0ac01df33ec0b012800b007d8604028471007d45e00054460082431318b812616603aa16603a9165c42002d44b900a41ff09fc1f6060447d078466303101d7008c9872c7c20409240480cd038e0cd0131041c326319830f3cc42ea01a89a308341a90830dae003c3d127e018f1a440da34d80da253404e08dc04d04dc04d08a011e089c139011813808b45aa11e05aa15f40bb27744820208481155c11313f065f05c8662153466106d04460210446394c0f5315c4441a811bf29c45eb523037d3c683860c6c00b0c680cb0c6802b0ad4441089000e0cdd0c702849d10dbc9d020001a500c807c00c81a800c48b51e082ca2fb87334e043e15e10091099c09700480960490096048c09511984600ddc8e8119441504c82d0063c2d0063c0690638598094029a093c22a10f80a601300a518dc1e40c28ab10c289710c2462614683700250d2a0398416039816c039441537b801800bc0172c040170e5401646907b4065814606584b80654b36263400e2084207118865c1acc5891ac81210a0476f0a0484228341160f8bfff065c895007836200853a810fc17508e817508e868c182005e0cf005d44dc44c07b8518012c0f71bd844e26f867e5a103270bac16226001621594161004028f20cc23218bc2d00e881f018b86b60640260194c4ee0118a9102300980b9036f07348b004580de0b4c002183c002183896b2d8bfff04dc6ee0a246ad10ac2f80a900a018882cb044c00400741810d083a002883a00284ac4067840b0bf8133013c13317441322e7006d044806c28083b203f86cf194004312301a2252810524d81dd1f9027108103f500340920034615095c151095815110c0a1610bc3620d2c38255305e301d45e3099c35916344940b042180d78a3a389430c1e7030c193830b3e5427313f827201ec40c03f011908b41190e3c0ad03780ac2f280ac07700ab03f00ab03ec0aa001478105282601b2c53c1b2c35c0afc35c008891e0bf422210f80460d842bb02a801e0a701b8021c4140c902750c8c21a297480e5254289fffc3ae09743ad0cc809b0cc80420910093 497 = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private lemma cblock_42 :
    checkCountBlock 9 500 21000 0xe6029530453f122600c508c06e025d815820d415820d4a6e04d026f02102ce04cc0cf04cc0ba03dc0ba03dc0b9072812a145465c0e3454314b09cd1e543f527a03be2bc036d0ab092c02e817d16c417d008017c003812b00341f700341c200301f6268418d0af415a22587ca177c7ca0e2c44f10243f9057c3f9028c6683d5c6680ce892a1a603fb24084eb0a347300b180a902d05e52400a5509c434003a4d700458b57045430d384c4be2c8ca6a144c07e0ff88490be825108c81000d7010005f40ff05f40fe0ee406e08e807110402b70bfc2b713441ba134035113403500cdc350191034f01b426e116426e0f9c26d081c00e032c80607a0281173814d17380bc09cc0c2062014b0138c60083846201ec0a20e405860a1825326c418d107c15e086c06004b024619482e00d3c2df0bcc0ef36c844d00787941588541450854107844d008602c221584cf29b84cf29b44ce556885d01781bf059c0c7189c0c70b6829115d017e15cc087105408715c8812093c0060acc0060acc0050ac8331123c211019cca8082068508200480e6804801c804706703ef066c240066c5f80b941dc2be81dc11b02220d5404602b82212498b9405dc774073c1851d001840d3c1653fdc1e02da84c518084764c280cd23ec0cc1ecd1e710fc7a3137488b083115916604d93ad02a21f100ed31bc0ec00dc2a005f44e111544e010282381150047114c0461ea825702fc64402fc19025ac05701ac22310cc54817c0547018418427fc18427fc18331dc1831034182425c51400941782f343b507f474c0dd424304f839c029841002981910ac50bc16a173d34505151f7c0aa09ec22b01d83cf10d8540256854003e114b2c8c61e177c14626dc1460b501de2c586b70154211015007816f007808d007708cd8b208cc62d05483b8026054a0260147025c12c34e809f10401ae104045916801ef167c2d81cacc341314c7418ecc7329f85703bd02f6118c1e611882f507c42f40f04d400f040290f009860658304086c984144c799fffc2c902cc43608b468d13dc06c3b642be07582be015c2bd015c041257416c0ec06d20dfc1a707343da07343d907303d905f026a3284a0831bc2b533f83db402448324a42461f50a3d2c082f2019d2a01d2c361080c22709c48300ae50751df47bb1df035413a433c05743c405703c3327061d0fb0d6126104c10a044c1104c15810c84fc021c310 499 = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private lemma cblock_43 :
    checkCountBlock 9 500 21500 0xe681120838dc90838b230ff846a0c6c2db047c2db10dc26b4cd85ef35e07f6050425205002520d1c12e132c3f712a43f6209422b0cc422b23ec4de16b4b850ab02040acc2780ac82d90e8c8fa0224833022047f022047f02781b0079cc7716f50bb12487530fc82ef04442fb03b4844044041a08c052124a83c71db4146084418113c81801de00700a1c17f0a1c42003a005f0ec441f22dc0c710ec4cf13a0d9f072c7ee072c7ee07147ed0e4005200080510660098095c097095c79f149c79f068c26902bc06301480630640268015406501501fd0150a4415002d115002d0079c9dd0304f10042803c042820403b405b058405a030c77d0c4814101a4fbf006427b12d027b01587c0015832404b83241e241c70bc02ae03d82ae07cc1a307cc8950094ca4009457024011e602fc57b02fc95701e920304ec3ac16d01cf0f3c08316cc1d322801d215844ac2fdc27c1e3d23619d07051d18f201d140ce23f43f1152926815280920c4024e15245d1152049c11781200754c39117488b3510d8349dc0d1082c0a30828b8b08284b11e2002020a401f350c01f13502c905383a305380da00a00da00a01ba13a41111e8004c0cc40890a44417038c7f40d4c6b507cc51e07c80ad1a585bc311cf2521a00ef005c0ef0c8433c103033c063c31a440811330e4ca5054428a0284ca403b81160be81160be83980be41e31fc463917943a7016cb8705286bd053c359030006b0cb43a20cb0436161c6ae23e06bf14f43ea20e82ff263c2ff08d02fe08f008d024490f43e848803600c103600c1017019a035c36203583610e401790e3c7fe0e04bce10f8989123803e086c52d159025e148425e05c02170988a8609883421ebc341312827a31280273df02b8014c2b8052428703282b70520243178801f0ca801e274c01e1ee002808f427208f420b0bbc20b088010f065410f065010e0e0810d04bc10d26cbfff0ac3fff21c815221c827740e00260cbc017068420e034c0a50e347031094dff3adc00719909fa16d41f90560070035c070038c06a0af03a00af08630aec4e800b414c00b014c00b014b00ac14b08d014a08cc32e05a45cf10e41db19f41da175c41f094c57d27cc0390ec803901580e201580e255c80e10cf80e10cf8920002492023b846c02989ad2560c3611080bd110489d110489c0235202023553c023013d027c13d4a102bf0d142e21ea0a771e9c69a 498 = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private lemma cblock_44 :
    checkCountBlock 9 500 22000 0xd8c16308ac30c08ac30c07b830b0db01f60f200c429040c419fc68e11986591630672162c67143086710a5009b2bcc20209803991158c881be4a9a48c130b4bf479c282cfeb4054af6014ccc314e41330efc40209700970010097fffc096216060b2160271082438401b04d627fc561116c19806cc4210db43c806f518627f1734033d1cb033c20a0e0427d01c827c0b1c15a1a981591a9459501e459401e033c35e4296287c2960eb00f8063d11f0eac37a05740f30574039083414b0e3801200bc76e1d7446c21c04551fe429929cc76c29a44ca329c8052120af32120e73002c7e715a826013f80100f4893c3230062048029b2df03b90d0c61a0804ea2089c3030cd44fb112d02605a4e4d1b200d40c881ca030c1ca03082ca12b82c9141c0c714980eb143440c143422114301040da863609504ea161c82652741a4185c3c610c807a16a019f0ab83c400543c303683c311a43c221585ab0b5cbf90f405f901a83cb15ec3e2191842f2b4c2790f003a013bc4230fdc54d033454d13b40e1071037531b8072177826809102d30e742d21394372139437228dc05102e008d30381fc14290a311b04a6055c0700530070019406f0be806e14f014714ec4f1191c2580ff42931c045e61b6c5e5248855600a023800a0237009c46b009c90b0058483005826702b808505ec47b05e824e0ed48ae0ed07cd2e60076276807601f007501f005d183012b0f1098e0be833e087826039c00d11ac043d1a7050109b822e0a342c50d400b10d4079301cc7921e244bc1d78d6d116c5ee087c08108783c4190876c167876c134c0da1110d7f110cd7e01cc35201ccb6201c847805e015405e032f0df409412243222e4cc5a142805f074010907400580a5457c24b08a303acd140b687c70b641cf12cc1cf12c81ce0f7050602a066d02a066d029c5d80efc00608741d211847810b9cb6e261464626105061258229159c1cd2b081cd27a81cc233810f3d1c13b176c0630d5013a03842341b245a619305a619305a5087c5a4110ca1b02f14c102ecfc703ccfc719ecea1218884b051cb1e051859c2780c3b1714c3b0718e723bd0e721f581dc44cc1db3ad821d0d146b12b7c82113541ac3ab81ac0e5432c16f459c04dc00b01dc25f2ce04c11734088173413d0c001cc09d81cb05741ca0a8c1ca0a8812102b447a04c037001740060ce00060cdc0050fa80bd0dc89b60dd8113 499 = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private lemma cblock_45 :
    checkCountBlock 9 500 22500 0x1ac5531f7c23505a01e305a1759059c3a401942b42a2c83b00d458903b069105e45112fc0da900f092f0c4c0700c4c0700c4806f0c4806f0c4406e01540091070009106cd9405a88c61038bc408842930a181cb0048547178059c123004e035004e00bc6491228d7b11d837305588ff0c2d043105056006a45d806a45d70d84155104830c001030c24183e924d03e81c083850b8d0030790868032823f08802531b987210e48a2b0e483b309c800909c821210e43551d4839e01482b40a686c7050849705040c6050439105000610390b71038c2040dccacf05f0035182095e02800ab011426e01142503e6826d0fec26d1f94bc01d0019f017877f037436c043c36c08980470894046137c1cc137800804c003404bc0fe1a20545009c5db1cd09a104282ae04242690ec02ad13d0a73050c1d81240e0b0d4803402f0034021821c00dc8503e40b103ae840c026840c0ccc13b0ccc2dd02006a1035c535035ce7b03580390800690079074e079045d078c45d1fd845c025c361025c45b02581a2179c52d02b419619d83e903e454f03e43cd013c18810700843d2411f070013505741340ea813e083013e109413d08f07360e2863e2c0035205b035205ac00f0c5000f54644802fbc2d2123c26b07a7fff12383f212380380dd9a0f01042e704182e7041407504101000828100082445b1400090195408f2de8ca30cc846027a851f15b0a1026fc3fb08fccc8041d039370c6ce28903986068a03134868a228813a33240490d40139234c703234c2040d2c6ed2520e0b37040c70494fbb39cc4b60e344b626e44b5103c121103c34210383da07880de3e4c016359851e28c00721de00072104007261c168156c3b5040c3b504083b404bc0cc1b8c3441bd425e202031b0bb02cd00841cb16740ab167062c11a4ea70b250da0110c28011037428441b40b301b405d40ca1aa4ff7186c0313e3c3513050303121068d07b038a1d241c0257835a0cf88200cf8442028496e055400c2cd800c1bd03b51bcc14b193c074038869f034443820102e800e00b500e00e9032c0750328075065c0740b840e70b84c041460368083414b115c2d601cc5491c6c45026b41d45ee81d30ac83060ac822e0ac40140ac04aa101c1fe057406b0570195124877607885b31b40bfb1b60374074804207444d507444d505844d405804d410502d2105010d138410d0bcc2d00bc8c7e0bc8604 499 = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private lemma cblock_46 :
    checkCountBlock 9 500 23000 0x24841b71d381b600c054700bc062025c0620dc80610a305440458f1510605ee185019009cce4509a416e03341c202504a904a93f011083c91104fb3110403b042cc7805a426d0c681ac0c6429a05480b004f07f233cc34312dc7f1087c05d064005d013005c013005b0c8856000b821b00b836504dc316033c36403383640339068033416a0334169374c1f7171c4031718049149023f3c243070578c171108e592a443954d4c9970a0c443203403b152003b118c0c9118c23a118800711845b5094c15e04a85b4102c19602e402c025c137034017d1174b8618505220444522123c4a71ae40fb0f843520180d63017ceb8017c5bc0179062017841e2c7030d39a424e091830c1cb053101b0a5b03d84041ca8116116c11611681150a1c35e0e441ba1e04a730ab4a730518df605181f80aac4b70aac1360aa936c01c49a75a300c40a3452a0a30591000c0f620340c74d9002849181a81abc1a80ab01a70a281a70a241a625a01a525886021eb060102e85861918d7c05e450f05e4965009096505e05490a80963020003f23b039319883931984392375039202d867802d42090c18407239040620a040612d80dcfffc81861683b32e4c8690ff428008a93c706904e8028c15204cc152062c02103e802103e802003e401f04e41ad08884b0055c5640cf058a0cf02440760e6f076011e0efc11e096c11d096cc4607481b80748894074489301640f703280f7041c44a064064614d83f019e43ab19e42eb19e0108139810702081071900dac266464f32d423c278c15704bc05d2c9805d34b405c0ad839d11ec1390de821c0de82610a1c3a10a1c6c01a595f11a2417f1a2400314640021c280020948273182c27304681480468164002c0d710b437e04e03af1b6c103003c2fb0bac5350ba853410bc3c107b05532be403a028455217ac5512f7098512101d5198c1d506bc21a069821906284af06284af005488e005041cfffc8d00294c4302919bc278c3c30ac88c8251822904b490a04b443c19bc99100b81f400b868507703e506bcf292cf0b3506e889d029489c029489c029052500448ae028c60430986811c089c7164c66d0e340d40bfc052006810305c41022a6c41808683ae127026506f40b7077c1ab03a07f6357c77335787721b547720af82ea0af82e91ec82601ec42602d1825f039c1be02b01bd02b03d102ac3d102a80fb1a9c6dc1a984e64a4c40f 498 = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private lemma cblock_47 :
    checkCountBlock 0 500 23500 0x1a08400354cb30354895136402805bc027015c027011802607d42b22e548f915748f809808f816a88f714cc3a30d282b20d283a2162890000581210bf41200bf085b078824607841a30ef499b0ef08a90a2c0b403503f1035029502a89da0348d6a12b8d6a035c97312b43d007b828812b04030c083f212a87120e100a60e100430e0c5cc11f441808fc41704105010b74caf0a4807900342892ce054106e40ff06e09a606e059d06dc59d119459c07286640a986790474d52596800c1b08b651f142603760a1011d827f11d41a51d9c1a506081a421f41a40e441a302e01a20c1c50f0c1c28c0c188320654831115cfa203b060e03ac2ea4ec82ea06b011d29e454e08f43c50ccc1a80ddc1a80f200e70f200e60f1c1650844196113834c1dfc49005ec51d075851c0cb4a980cb07a21e184f618544f622002700e7c02927d80292f4c0e213109fb0ad81070ad410706c4106059c58f24fc5a50cac0dc0ca80060db40db2b2c2522e4c2512e4825008884c004e01622de44bf188c19723a81971c201961c209931c1c8bd1c187a91c187a80844a9329d93333638124149c24009fc0d94334d2724748cd08cc0742f3c4c52db1380058844e0f1c350190c086017408502043ad02043ad02013b301fc9eb11b4255162854f162893d0c444cd0850453064c09d064809d024c06223f81dc092c01005143e1051419705103940510612050c6890508c3b07742ae07741e007705ea00fc1191584118072802c044802c052881734bc7d41b947d40db41b8177c329177c3281660f3f166057c04bcf70050029c0b250bf0b2035c10240f90f3c0f9078c0f803540f808c02650400137338813631cc0c1115c262014c26215984b609a429c091429b00b40063b241d705801d713e81d60c2003b09a40cb1e2438e337c0ea20e01db15201f815208312bdc8302bd818b1b0482f042c4831fc841e095c44021d400721d092a084c8a0084c8a00da019a197874105282d105242d1081c2d011d02d069d033d3f7cb7500a81b407541b4329c0c632748ac07e432d07e420007e032c07dd4e8293082e03d009b055809a18809c318801f70bb894101543bb385870c160070c3698282420c187011424706cc17006f024606ec24518e00fe01d42ae03e82ae0b142ad0b1466c0b103c22070343040c63e09302ff43503ce04a01cf0b1c1980b18198048c19719001b819801b8197c1b7 500 = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private lemma cblock_48 :
    checkCountBlock 9 500 24000 0x49809b011c06100f02970e289e00e5c1220e5c122065c1211e701140da856b0a5434f0a5456a2308fab105c180105c98419cc01a19c825c0d6425c03842ee0310341129427e023c27d023c0d102380a819749fb345c6ab113411709d802600641f40bd8500fffc4ff01c001a00440a400405b50780fb1004c982004c62636f46261988b2e12dbfff05b83500dd40770dd40cd0dd03bd0dcc2fe085822502f015300405c04eb05bf02805bf1f48303000899b274056b06f456a4f5856a0fa005e1dcc05e26884a900882380084679004c65a375c43b15e03e1051410d03a810d035cb7e012025f284824f284824e24c046507580b411540b40cd096b03483bd114c0f90b481530b488060b448050ae8267245c20400d41cb00d443c00d085205c809710700970f181d70044029140c2ab228042501b835001b821401b462001b407d2aac61f4fa82f81a302be0e34a320e305cc150c11f150c46c0a7cd4d0a78274039c2330ff823307b02721058c3d02fc38d0f3423e26bc10342ec21e0ac4b9c0ac552d048010724d885d01f05e508b800d012400d27a4c6213804241b241a30bd034b0bd13e50bcc77e11cc6ec1998117199811700640503e6804f0238521023825b02340a2177c0a22bd80a1113437d10045ff108c0d200acd6f00a8be816f01e216ec1230614005063c12215a8007046000726bd0e60be80f4145458c05e4341145128706a426d06a444e16602240be02141c182fc1c14ab617c005804d8cbc086cab9237d0220aa4d6d04f4521016058b18407ea00e84f2065c4e53b3c21b1bcc1ca0c147e704204e000104e002804df0280c4c027c2ee065c41d065c369065828806586891b740fb18b0393073879d014524308001e811346760b7418709ec94709ec9c409e86b210506b20d606351c2001d0c4c4be03b4acc29340f5109c35d138835d13f035c01ec35b01e822e158028915f846102cc04d0d2091e2be40d754e00d7056c04318780d60b440d50b400d4094c235054842f0548c26054450d054493505402970e0004b1ce885217047ee17000f515442e0315800a29d800a0a306a70a3067a0fd953709c853b09c80aa09c40a900f4404026440302645da0260777150800315049b51500423009c3b20c48a590c9ca59360c0160df06bc01d46bb08b084709a42280520228015c25c051c121051810d0cc02dc0cc04f30390995167c9950450841 498 = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private lemma cblock_49 :
    checkCountBlock 0 500 24500 0x126006a0a003770f1028e1cc41800294180029417f02903490290242028c0bb02880ba04a00ba0d3ca4012d064804a856304a807704a414504a058307cc4624a6824a02748534a3c54f0fa440a241404c0ff86a20ff831f332c28d03984645b8832702388ba11e01940a188db04900a00ae004901a429d024851e024851e12ec02f0058a6c1c048250870453107006310701750ee01750ad416006082370ad05920d207ba0dd840319acbd215945e501bc924108865609ac8a20168752016881501648fb016050006952a106940ae0b44a8b2fb00b117082fa1c784ec09e81de1c741de08b035a0bd80810bd80810bd40800bd04a70bd09f41454c561971a5c03f0ca203f0c362798c35038cbe3038c85811445b305f811338e0112207c7fa0d987f906cc6702510210250c6bd34c061006908e906908e91f4845f026c5900a4140a199430d02c81410dc014027442271b74227028402c0170173016c25f018d25103e083b286848611e031512f06e5028403312eca5207103a20710601070c91d133c02a227062d1a5c73a2e9d0f0147c1bb18981ba0f1c2481d7424823c824723c82b2045c52c10ac67d024068b023c2d0026c689026c2d602682d60a743cd0a7407f14b007f081c023081c07d0ae81270cb412612e838f099838f099862709947251a9814a24b04a300542fd005470500504d2127c77412780b612786df3b08d600de8a3610cc05526f845315b93a704e003108ac01f14704f709c40ca146c36f012410406e421d1d8406c00ec06c017c18e017cc0b0e2c1b805086780e0c23811043370ed4337262441522806020b0c1bc0b0c3cf04c013e04c0a3d04bc316084c00a05043150504332050024d04fc1d837bc36716202072a941cd0ec07ed0ebce0511f816300102ef0010271000c2702f8c2ed05200500ed40500ed404f060006a060087404dc38e0f2c8731de0ce130404414398a453af42621ce8d530af8dcb147cae8147c4e309441a71a78657092cd75048906704880f606d0a5110c451c05b041c232041c3b915c006a8238002c62c002cc0711203a1112058a155c58a1478300155430008cc0e1130011512fc11507a01a000547df038c2ee44642160a2c2ed0f1005b01bc2ec05681100da81e315001e220a426f20a05aa08dc5580710682043483e06e086000441a900401a812a81a8161c9b9161c0294044029053c0281b1c027008405c 500 = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private lemma cblock_50 :
    checkCountBlock 9 500 25000 0x37401d0374179037017807a017810bc177176817700f417f09dc17e1cb42d6227c18314901b12b08532107899105d80390cd03740720374071c947071ccc407180e619700e60ed00e512cc0750a7c20827357dc039cabb0b940b73a5415b090442109e09c509dc20901a824203dc3b903d82c203d83b806b43b70df09fd0df05ec0aecb140288cc9028862a0704190070413b07005e031ec05f190055017a80b6181c0b5041800f128045b12811d3028c7ae0f10ccd27102380f2c1190e7823723cc7242208afd2a8470f08189391e9c3350b7020203a420222742012f9cb7928eca01032c1330de84cd252c34b081034b0078082007458afffc665098005a1eec2fa1f3459f1f3059e02a4a1402a0554183035f1f286dd1f5472c03e097603e00d303040d306b43c906c8356158408203c009b0ea809b09d41d3016c32105180161d400154594fee171c2d3282449b0c5c73c1a345641a3473b0c40b5318ec0f705c53f305c09410d7c0670bc03750bc037004f815820f832b0b5832a013815d1fa420d0ff054f03b074f120478b005821712880e428940e40a2050d221838a16b0a0804b047d04b054402a89e10f4458b02b00df134817b062000712c80071a180061a1826a06ac1550b302580b2c27f16bc0a203c80a203c82c11bd81613a0551f0a780c30da04d502884d4081c2fe12e0a7100c031401ac31307881420b405080f805071a78034114c0342d342320cb42820468e410100c470100c4600fc0e10f70ff135140612d101173d3c1170ad811610c011517dc1e4030014c030014b17d42c808e82c117d04ed07288bf2f586a419c419e19c00a1127819207ac0aa268c8b10aa022105406721f8c09c0fec3302b4497c0e4c90f0db0d2305fc3d6172c0e500ac0e407c42cc1f64373744816b49f496f29b8bf60db040e45dc5250a9c52519d03db02646df020c36f29786de033c825471891319048f90a0803e1f0c1c812a81560c70156012c155032c076032c1540a801c70a7c2330a7c2330e103ae0e0c3ae0e083ad02444b602445fa016840d1d9058009d05ca030434403043440300343030069707101903c3070a0ba4c890ba45900ba03ef0ba007011e886211e40d90f403fa14e415914e41640db8585079c6ec079c144079bfff07941d10418ad4041951b044417d015034a01500b00ef80b006e429b06e44181d6c12810d81271d640d8081c0d8 498 = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private lemma cblock_51 :
    checkCountBlock 9 500 25500 0x79421d0b6407012a41f112a40d90c984500c983ca15943ca15945090e04fc10fcc6b40fc951b0fc87c12794c0900ac85d00ac59201b436e368008a027c181027c1800a0015a0a0034a09fc73e015849f009412d009434008cc12f08cc1a406ec1a406ec1a301b41a33e188144b883fa270c1570b303300970046223406d16a406d16a406c295c06c1858f9102a429d04a80fa1cc40f90c1c9af1cbc9a41ff455710f89a3270855a1bcc3540c6835305245a70527fff1b1c3cc31d4177062820d0958c45095814a12e80800b88057263007f354007e18750174198169050864c16d815022fc52c0ed00a904a01db11341da033c1d9033c06a033806a0334438033424a03303e01c441bb09c81bb03ac1e209c4647102c0ed10282d91acc14f12c826a4a9cc6e03a099e35f860e0b041920b001972bd80032bd80e412a005009b00e3042c178042c178031417701d405c03105c403105c4030c0230d140ac1e903c51e9011f1e8c19740d01970a74196048019504801642ab8163119816320e4602054c0b001b46f004046ef064090206403030618953063895306d895206d84cd0e0c036120c0350fe43b50fe02f4068c06030181ce406c25915903aa06283a90dd46dc0948b66097c3ae0e183ae087802800800c800800c7007c21f01b057f01ad7950f8c13100ac77300ac49328f00e920e00e800680ae006402f006430c28e4e1906d8e9415782b801142b808dc0e70c0803f067c03e172864e14d0bfe0c0cbfe24c0080165407f1c1c0522128052234c62a13746f126dc1d127081d4270418410405731040e87103cee21068eb722f810022f824e22f50aa033c640033c0c5033800205980020594296059002e04b41c20d18a030e407ec0494cf603241f511241f511201f411587681fc4227145826d00c426c08643e406b03e3017846902807440810b8102b4b800decef10dec5180de858b0d2c1c51e900600a081c40a0470e0d304f901284de25306701280056127c055127c0d41278280101027f39641310c4407f22e43883cf803e2b68aef173c4da23280e523282a0101829f01c029701c05270ca40260ca00261664b7409803f7564c5db01d41a512b81a512b401808a84d10364303188823b01500220c88022029008d11700d411800751c2c05a0364c7801486f61ee047d111c0a100c80b617ac19f1bdc19f02382710274270258c7492978749037817a 499 = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private lemma cblock_52 :
    checkCountBlock 9 500 26000 0x15417904706ce047002b046c1ec04681eb0f406f20f40bb5053416f191c16f509816e1f58146029c3a402983a3029929f1b8445e1e441b71a91699228804c1e885a902242710224400022055202202cf021ce5d01c002606700ba066c0ba1c2c13714e04fa06ac4fa04484f914d8004013c30d0ef849b110849b194ca56194c24813d446d13d403a268835d1b1c35c1a2435c1a202a708b447a0fa82d1066ca56202460701683ff1d8866503a837a03a834f06ac0361a500b61cf834e1a640ae1a60c6c1b143f90a1c0030e1405108100581bcc3680e244f5020057f020020e0a3c6ef194408506882dd0688053032005314402dc03f0062220006213f008002e44e2017020348f46e401406e308cc539075c0e901900e9075825e07543e005e868305e505505e466d05e04900c7449e11100bd18640e9203065420182c31b441be15d81bd0c608450c5c1330d000ef0d000ef00b80ee00b835d00b400c00c8a25009c1c4029037e06fcde706fc4262650545001402700100273c501fb073427d06bc214166c0630b4018b054c18a03b471a0b385f308c4541017c5f2017c7550a6810e0a68108028010708381c011e00590fd002d1d0c24a056815413901540b7ce9108246370a643dd077816707781fc05bc09307700932350092135809211b421d05d067910b43e3087c1b6003464c00340a80d7079b0d6cbd90cf4bd821d00411c5cd02197409207c01291aa4805091828a0fd0119040c170040c16f208816f1c4c1120bcc0bc1b2016d14a016c14a068f0770187149c187094479107000c70f0417b0f004140f003300f2c1d7068837d1a10277060c36a0e080b72cbc65d459401e0148887014402a13e409913e0099181c396181813d06f41c4096c0ad1e840ad14c4a711bb00730a9c39f0a9c733006804603544b506e418006e0be60a90912085809b3abc09b4c0c09a0e703fc0cbc2470be494e0be40840be06a707c8c54045c1802d701cd25b81820cd818203e847a03e807403e432a17fc003120c2ad10885c11d9c34022c067c00a45e805c85e730a06a3464c6a3315c01d03b00f72ce87af068047a068077e0b580cffffc54e1b6839c011c39c011c17b034455305dc32b05dc56f070c4ab017432e063c32d063855e283849300d4493019cb0b05d837a0d582d90d542eb13b43412f64f3403ac8c42ee809b034009b033c09a5ce0f353e6509e0798153 499 = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private lemma cblock_53 :
    checkCountBlock 9 500 26500 0x6882ac08e011c08e00d1239011b00f444b00f40f100f002b0be402b0be402a0be002916c05ec1fd0cc4075c17721149dc004c14703ccaf203c838403c523108742d612fd24808b4af81b0c45b158c1ed0d4c02912141ec05b4059073805840f822d09900b409380c9180cd4b063476b1cf808f06c4100066c0ff06540190a1cb930a1d10109e42dc09e02dc0cfc2db00e42da00e42da00e022e008031f172014517204de171c0402ccc0120120444000943c122814019241401ca43c202f43c11a006d7100c6d719f861d16c016e16e835714c029114282911c1c2901c185a0099065624d0656040865531985ac268455a029055a04c40f8043c23522f853643e4bcf056c041056c01005681dc05644334e2c1c31130205168c313004c313029c426053842502e4425003435903b08a101848a0179833221bc332216427000541b9146547c08080c647dc10624785c804485c71410c8942ac57638803f307f401b13083f21308289111c289102828810248e10d900490efc048102049b101c6600b2c5d4080492c055c32034f432034f031f0d40317017431e48f45a7206c0d11abce93151c136199c0cb15d40cb15d40ca1574375081819901cc0e818440e820c40e71c342650da84770da8202014c6660f1c66506706180670286074828505d89f305d807e05d48c81d6c5c31d6c34a1d6823b1a2823b382423a21d81fe02d414303045910660e0d09e0828048c68124d89fe24d952124d44a4020017007001943c4c30410300d20f043034a982833b7028217200ba0a502c012442c017902bf0b542abfffca045eac21d054c00a0f801d80f801d705881d6058435704a85844f988c443f08c309f8c4209f4bf00fa8615059016c058c4a30bf80ca0bf438a036c3cb0bf000e017000d2a2814c115014b03e412507e8125126c442284c44111c08002154380216c03804004851e481970edd24509a02630b7c090051012c051031a050c31a36a820f077c33842f433726048960f11413017c11501783ef01781500054150034410803401311a64130081c2b606d42b606d02b54244ce53b2450708c841e0c8c8dc07c030704ac849367c180042817f0e7417f0e7017e0238dad4cfc22727144a00fe813a00f42f3094056412446390a44917055c47205584710558471055447005542770550695200086a342c0d90b902f83c844611bb4191153c065444817a0540179 499 = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private lemma cblock_54 :
    checkCountBlock 0 500 27000 0x6b001222201590c8815901b81580c8421119980372b1c44703903180a5007708b807607f85430a4c62103f032420dc76e02241ad070018d0d9c18d0d9818c04d027228ec1840070270006ce4c272c65f03489250344cc7104ca451048abb196c2d3110c2d2110c42c08c804b110852305ed2470a5c0460e18045016442e0fbc5c0018c79201a479201a43730f300770f3007719a412116282f7115005f162405f1b540cb24301ca2ce81c93d4c616055461605542bc05502bc11140870338613043888005b81640bc04b00a2cce70e681783bc03220db450103880390db01fb0418077073402f07304972d0019901841980d582fc0d542b50b7818b0d5018b050418a008c05e008c42000889c50084bf403c8bf40a141b30df0d2f041809703a409603a409617300950a7c6ea0a7c8ba121820b116420b012020a10a82286b7c37907483781088f6a00d107903347b10df47a5019072a019058a0e705890e6c0a402c813602c8136334404d0a5029a01e439e13ac1a813ac1a80ca41a700e858313a43f913a051216e00361abc04c01bc499084c0f8306442408a030c00604f20ab42e402cc4b513a84b40438ecd1f6046a188cd340808325066452406641c806601060c1c1050c1c09f0db0a270394a2709f4cdf09f003309ec9b5216c9b4155001125e01311db813103481300b3c12f02301ec02304c005a04c012583ab4e6837128f40372594847016884701681f70ad004c0ad004c0acc371046c2051b6407214180641ffc69d143469c1024117137c117011416401141641374bbb13740bf1370546219853700f83b904543b801187521a002ac191008f0ac825902204cd372008036100d211b417f0adc53b008425b008025b17204e30028b6307b096f2e5821506302140630254062c9b62a1006a029406a16800691d8c08e1d8c828090c1c60b4c04717dc1c529a406d152825a067c259067c2590840ac20c60f121188425118890411844442b7c3831388383073c2f61e202f6068464e23343e401406fa031842d75e842d0aa8aa8023047806dc01006dc0830084aff05cc19b05c850405c82c814a0f2d18785580be85570abc26611e432711e05330cac18615bca622ea06dd174c2a131080080214007096c116096c11509680f507bc0ec00840ec098c0eb0ca00ea00d81f800d819500d40be00d41ee00d059d0ba8ba30ba45cf0d0007001140700cfc47f 500 = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private lemma cblock_55 :
    checkCountBlock 0 500 27500 0xa587c80a542ef09ac02d250002d17884430c8c00c1130166120038012001d6148837f093078607800ef15b0b471b2c01f0a580170ad40170ad0c0815042483208248231499e296c4515a98450092408959a4091061809100f40900b602780b603540b5cb7c223815029342c540e070d158444e00203950b0420350ac49d0aec15f04384721a183a615643484d9814e0d9421d0e6c21c31184bf2e700061e6c1ab13141aa1a24262026819303a419214c026c07e42b107e07d807e05f21300244152824415242432ed48ba2ed40880f340871b1c3a01948120194801d0230264022c7f01c941a603001a6034470f034445200102a4033c9b5033c04603385580a0425503b02550a003b71bf410600584b40c804b30c7c51e1c040f208880f207508240750518074c6e92b3c0f622e83071e6830600786f503f80e400109da14d01b147e452616ec673048808b073c08b073c20e19680ad10b4fde051c09213b000c162c00b26ac00b157870f007c42401a502e15344e20ad02ce0acc0d70acc0d70ac81bc13fc0bb07ac9640ab029a0ab0bc00cd465f129c00b129c00b076400a05d40090ecc0090ddc008130c0070c241cd0030219003018d002c2180f64bf905240841238f680e3c3620e3800c056803d05ac1e205a842a179808e0b1002f0b0c02f0b0c5c82e8c5c80b286da07d42fe02ac4ca02ac3af02a868502a49fb02a4fce02a0016243025e062425d05b0ea205ac1cf05ac1fe02dc461052447605247491704521072c2de33b01250d604eb0d5c87a0dec87a0dec13d0de819d015419c139819c139403c1394752139036004983600d003242f6048109b070509c88990310899049852c04d83d904d83d904d42720090dd41d4c1df1a101df22f01bb22ec1dd1b3c6dd05d80c32b94a7c09a8a7b05b049d172432709f826409f828d171c3253d6c32910f409204b4bf910c804606f83320020cf403684d803644bb022011802205e6021c5e5021c54f1a681992d701990c1c23117a439900d005310c029a2a7409743343523b741a206e06891ab46891ab44890c0c141070814105401a30c0808c0c0414b031c63b031835e06c435d0b1c1f403d41f3180406801d8068079006711285620798b47079848d07945d90e88ff60b546c20c9c6c10c9c7d60c983683dac2ad062822406240c608c85c8007025506a425503805822338581196858002f05801ae857f 500 = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private lemma cblock_56 :
    checkCountBlock 0 500 28000 0x6d093c06d0bf20a84bf20780bc5077c42615c875d02b8c0b42a022a07440bc28b80bb094c98f035c2c80948d0f094405c02f02b94f28679382c18205344810cbc5d60cb8099317c76a1b6803300f81b002d011c2b9c1af19e00e701940e709880e62b840e61ddc17a13b879307194ab1d9086f2f30d75089d6a115887731a9425504d468404d477f04d077704cc7760ad10790618c2c034414509a847b0b8c0730b8c0831c0008202845a304e440c00447040948aca095c63f095cc3c05581610914161091120c0a2120b0a1c1680a1c55a020864002086400b7443214b12871eb4eee041166e1dccc84092c682092c1f6221015c0fd015c132038b1320166131c0c011240c011240bf01942fa18201900a7430102d810002d86341750574020419d1e68952222801d18447572ec84052ec957c1a29b09023c16800741d026f41d025701cf12101cf07282ac4fb42ac4fb4a540128f8d08d4dea0289335028406002843050280144113c3dd043814d0bc03750bc00490bbc1310bb893d117010511cc73901943c20ac83c22f7428e035c1f7015804f015447e0f9808607500c7083c10e145c09b1e400550c20e2a08152442eec63e126063e126010d034c331034889701b01c009d81c01a701bf16d008b16cc08a2d0c110193807f091810f091803e049c6f504044c403a08a706848a611202ac1ea42ac05e82ab05e82ab05e45c40b783ae023c82d023ceef02380b4070042807000a906fc39706fc24606f824606f40fe06f48af2bf86d511d012700e8d7300e475600e4b9d00e0c8e24fcd441694d162b2058f00403ae003c3ae1c5014b00dc14a25055310ed03cc0d243f501a00020168002002c1b601983d504782870d2c3380d2c3370f983363ea46691be42a015ac72e1fd049302ac7cf13b41f100cc42400cc1eb00c810200c44c0052465e166065d055815d08901ef0c089490400949040094817a4047047145d170058f11ac58f0e9044c07a458d151001a0e6401a0910e0806cc6f9090c65b149c15d03401031a4c18d10b018c0a5c4b91ea4741044ca430448e400ac44c6187c4b1110433f11042ce081c14b11000aa0ab0c2005001d15de419c02ac19c443419b652ca8b56f0112152427901502340cd09fa06004b5131c5121f9c51219941a401781a322480952a700950388094038407e0b548b30b54aca026035132d403b16c854f03641bf09e81c8 500 = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private lemma cblock_57 :
    checkCountBlock 0 500 28500 0x173c4350be03e530203140324042032411303fc11207b82100e9c21000780a200780a10d8c3ea0708359070466702a010807006660274a6e027428e0270502026c7f71214560169865304c0652049c21409203ec07f03ad0e248122f685d3057420a39d80251eec20947d420813185290c245360438536143861708c0427077ce4308bc96508b80f40c3416d09340d602985ce029811111ac2b003482af0f342af0e9c0240b182850768285076801804c028304c00f303dc0f20b387bb0b340e1083482d08342d51748b5c13087c00088929233445001a06c918b478803dc2c917302c90b641380b64404259027f05f42e0053c2df19a02de03e832803e83280e4c82f0a285910730308045c30702885cb0e641ee3c202c41d2462f0bdc06c162406c030c1c104b41ab04b053407f853307f853307f54710d5861a0d588e5087048f07d4b68154061b056019c05602c42a64436064043557f02060b7097f0b701fe1eac2d31a682d31ea81cd2cf4574176825d165001601c447301c0b150638afe0634bd80078261045c13613f01320a8c25f035412c0354021051868005181d725781d7059c049059815d0a9c21804044d70e844d60e8059b0e7c3b203183b21a983b109f000c1a948b734448b604c89a902d459a1b601821ce052d332452d0b8c2690a2426830f803b010803b12bc01b0e4c4690f7c01e1ab43142550288023807010f87b810f47b8037883e0374222131437e08c837e130c0d61bc40d51b5009801241860ad032b0d504950c7c4951cfc44a34e8c9c0ff41ac00bc2e0490ca9d06306900fd40312ff00312ff0330045c4061a181272d2879b1eec07f01cc35218d40b518d035118cc3c901ec3c904883c8066416906e4b37011c01303c833b039c7e3039856c01b8b300024db605a103300580b62e3811200881200dfc571014848c01440704efc0700450b77108429a2c84b570fa84930cf04930cec492201006e20100e00900633090095d1bf44a727242ed0aa82ed0aa42ec21ec1202c3c12013a411f09603960adc396005815f0ad815e1bec1cd137841d075c41c075c41c18f441b10b455b10b01433b141c70ae81c70c6017b0a641a209581a102d84b10de43f90de119c039409d1b888a70d081940c4465e0c440c006e041306e0760016c1091000b7c0ffc68511f040411ec0e71ea4afb01ecaac046008c263c2b806d84fa06d84f906d4020 500 = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private lemma cblock_58 :
    checkCountBlock 0 500 29000 0x112c4c004404bf08d413208d01da040817e08cc1dd14a8b151dd8b1405ac1eb08506e300906aa0fbc4f20fbc1920fb86062a3c1f91f4c1f8207829b08fc29b103829a48382e41fdc0aa1fdc7ac05bc7351660666166019e057019e16900ee168c0a5168802c16b083516b02bd11044e4148805102c52862d781c90e440363e8426d138c04403843aa00283f829a015c04d4b4904d02c40a686931a3c06102b40530f701c315e452020f419c000c19c000819b1f08d3f2a540830d701780d701230d6c18d047c65800b82e60b5c1b80f680790f6840f200c32426c83240d9c32322d83222bec0650208065020848f020445e00a810400402281b202520cd470926d07092a3470828b011f0de44200f404200f3c31e17c09df17bc79d1f308542c449c128484c909344c9202c15820040430ab82860f20a1411083e734495f811305c418d8cca040003a040055e03fc24603f824603f89131d00e7f302c2131c4407c0b1807c122064600882ad02ac3fb04fc6a312786a3127811201301ea06adc362ac01860e7003f390029604442960fd03f80fcc84c0fc818d04b002933ec0290e3c028025c027025c97502584380d94079190407903cc031002c6ca036c2fb03a05f21c9009701b04380b5455d06983232dd879000c078f012878e01256b61ac442518180f801e86920e8469224f410e073825e2d7025d02749d70a989d6143c105143c0ac04800ac04807893a9c1101b9011011a81ff004c1fe1d1489e019cb2d09ac15701180730098dc90094576011437119b037700a8fda0d48bf90cccca40920a811588e285a58148313437e0dd01520dd015117240c01b000c020d813c2a7813c09c413b06cc13b06c841f06c8e322a5417601380a3013828f01340292b2c9310e800ee12b458b22f496c481c03a0270e0918d0d3822d03e80dbc00c094414607140cb0710366056c50e005003b04a01bc04a0ddc049c1e8065473e0adc2960ad8296276429509640a10070941006c8cb14482321b9859003380ff4b780ff01a40fe33a00fe33900fd06d80fc14d00eb15300ea011005e1db405e1dcc05d10cc05c0f94c61334cc6025888ab0b4883c0c9824b0c980430cb0042593c1b610f013b180c55602285c1022829a022429900a82cd108829115d89ca15d8b230ccc407199076506508cc17f0136139417702f01772c84084009c251009802f16146060f7003b174073a 500 = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private lemma cblock_59 :
    checkCountBlock 9 285 29500 0x3fff048c99d0cf08e411f86e82030a2215240b30ae061931b861807f40be3124333224433207a059b07a0347079c09c007071c3d5408d3c140d50e8403262f00d4256c2d6024c0e81ddc3461ddcb330798ad9079851e0d78ba20be455c01581530564152056416207000a40700d0906fcc9706fcb5b06f96ac06f41b61c7002411541b511542190810396036044435ac2520a54448030401a007c0a10b6c0a0044c0a01c1009f004009e05041de05042e41024d581020410102025a106418b10602593a207c808a025c08a01040ab01040ab01030aac1ff0aa81d30f801d21f2c1d218301ba1c2c01b06001ef06001ee4264183031c18316b018262c418205bc09d491c09c7af4a8a09d896603c06c903bc0751574075166c15d0af015d103834c39c8264028c264028c3a90ad82510b982500b986a20b946a119186e20afc2091630460163112309646c609601001ea84e713244e729c09f0079454c0e6c5611a3c5610e382a50e3833504dc03a05b86f8044808504480e604440e536f845e1668b7912d8b7910744a513c052d25b40740ff407407345c302ec77930e41ab11743ea11e474d11e4404045c40411e04036a507b71cc417414fc1740cac2692180adf02008c101d835301d4aae30dc70a0cf807114652ca434c1a827280f41d44a5c0c6017a0c5c17a0e0c1681c0c38813ac388 284 = true := by
  decide +kernel

open Classical in
private lemma main_proof : Nat.count P 29785 = 26069 := by
  have h0 : Nat.count P 0 = 0 := by simp
  have h1 : Nat.count P 500 = 29 := by
    have hs := checkCountBlock_sound 4 500 0 _ 29 cblock_0
    rw [h0] at hs
    simpa using hs
  have h2 : Nat.count P 1000 = 125 := by
    have hs := checkCountBlock_sound 5 500 500 _ 96 cblock_1
    rw [h1] at hs
    simpa using hs
  have h3 : Nat.count P 1500 = 263 := by
    have hs := checkCountBlock_sound 5 500 1000 _ 138 cblock_2
    rw [h2] at hs
    simpa using hs
  have h4 : Nat.count P 2000 = 439 := by
    have hs := checkCountBlock_sound 6 500 1500 _ 176 cblock_3
    rw [h3] at hs
    simpa using hs
  have h5 : Nat.count P 2500 = 684 := by
    have hs := checkCountBlock_sound 6 500 2000 _ 245 cblock_4
    rw [h4] at hs
    simpa using hs
  have h6 : Nat.count P 3000 = 940 := by
    have hs := checkCountBlock_sound 6 500 2500 _ 256 cblock_5
    rw [h5] at hs
    simpa using hs
  have h7 : Nat.count P 3500 = 1241 := by
    have hs := checkCountBlock_sound 6 500 3000 _ 301 cblock_6
    rw [h6] at hs
    simpa using hs
  have h8 : Nat.count P 4000 = 1557 := by
    have hs := checkCountBlock_sound 7 500 3500 _ 316 cblock_7
    rw [h7] at hs
    simpa using hs
  have h9 : Nat.count P 4500 = 1888 := by
    have hs := checkCountBlock_sound 7 500 4000 _ 331 cblock_8
    rw [h8] at hs
    simpa using hs
  have h10 : Nat.count P 5000 = 2253 := by
    have hs := checkCountBlock_sound 7 500 4500 _ 365 cblock_9
    rw [h9] at hs
    simpa using hs
  have h11 : Nat.count P 5500 = 2634 := by
    have hs := checkCountBlock_sound 7 500 5000 _ 381 cblock_10
    rw [h10] at hs
    simpa using hs
  have h12 : Nat.count P 6000 = 3015 := by
    have hs := checkCountBlock_sound 7 500 5500 _ 381 cblock_11
    rw [h11] at hs
    simpa using hs
  have h13 : Nat.count P 6500 = 3416 := by
    have hs := checkCountBlock_sound 7 500 6000 _ 401 cblock_12
    rw [h12] at hs
    simpa using hs
  have h14 : Nat.count P 7000 = 3828 := by
    have hs := checkCountBlock_sound 7 500 6500 _ 412 cblock_13
    rw [h13] at hs
    simpa using hs
  have h15 : Nat.count P 7500 = 4240 := by
    have hs := checkCountBlock_sound 7 500 7000 _ 412 cblock_14
    rw [h14] at hs
    simpa using hs
  have h16 : Nat.count P 8000 = 4667 := by
    have hs := checkCountBlock_sound 8 500 7500 _ 427 cblock_15
    rw [h15] at hs
    simpa using hs
  have h17 : Nat.count P 8500 = 5124 := by
    have hs := checkCountBlock_sound 8 500 8000 _ 457 cblock_16
    rw [h16] at hs
    simpa using hs
  have h18 : Nat.count P 9000 = 5559 := by
    have hs := checkCountBlock_sound 8 500 8500 _ 435 cblock_17
    rw [h17] at hs
    simpa using hs
  have h19 : Nat.count P 9500 = 6016 := by
    have hs := checkCountBlock_sound 8 500 9000 _ 457 cblock_18
    rw [h18] at hs
    simpa using hs
  have h20 : Nat.count P 10000 = 6485 := by
    have hs := checkCountBlock_sound 8 500 9500 _ 469 cblock_19
    rw [h19] at hs
    simpa using hs
  have h21 : Nat.count P 10500 = 6955 := by
    have hs := checkCountBlock_sound 8 500 10000 _ 470 cblock_20
    rw [h20] at hs
    simpa using hs
  have h22 : Nat.count P 11000 = 7432 := by
    have hs := checkCountBlock_sound 8 500 10500 _ 477 cblock_21
    rw [h21] at hs
    simpa using hs
  have h23 : Nat.count P 11500 = 7913 := by
    have hs := checkCountBlock_sound 8 500 11000 _ 481 cblock_22
    rw [h22] at hs
    simpa using hs
  have h24 : Nat.count P 12000 = 8397 := by
    have hs := checkCountBlock_sound 8 500 11500 _ 484 cblock_23
    rw [h23] at hs
    simpa using hs
  have h25 : Nat.count P 12500 = 8884 := by
    have hs := checkCountBlock_sound 8 500 12000 _ 487 cblock_24
    rw [h24] at hs
    simpa using hs
  have h26 : Nat.count P 13000 = 9378 := by
    have hs := checkCountBlock_sound 8 500 12500 _ 494 cblock_25
    rw [h25] at hs
    simpa using hs
  have h27 : Nat.count P 13500 = 9866 := by
    have hs := checkCountBlock_sound 8 500 13000 _ 488 cblock_26
    rw [h26] at hs
    simpa using hs
  have h28 : Nat.count P 14000 = 10354 := by
    have hs := checkCountBlock_sound 8 500 13500 _ 488 cblock_27
    rw [h27] at hs
    simpa using hs
  have h29 : Nat.count P 14500 = 10849 := by
    have hs := checkCountBlock_sound 8 500 14000 _ 495 cblock_28
    rw [h28] at hs
    simpa using hs
  have h30 : Nat.count P 15000 = 11344 := by
    have hs := checkCountBlock_sound 8 500 14500 _ 495 cblock_29
    rw [h29] at hs
    simpa using hs
  have h31 : Nat.count P 15500 = 11838 := by
    have hs := checkCountBlock_sound 9 500 15000 _ 494 cblock_30
    rw [h30] at hs
    simpa using hs
  have h32 : Nat.count P 16000 = 12329 := by
    have hs := checkCountBlock_sound 9 500 15500 _ 491 cblock_31
    rw [h31] at hs
    simpa using hs
  have h33 : Nat.count P 16500 = 12824 := by
    have hs := checkCountBlock_sound 9 500 16000 _ 495 cblock_32
    rw [h32] at hs
    simpa using hs
  have h34 : Nat.count P 17000 = 13317 := by
    have hs := checkCountBlock_sound 9 500 16500 _ 493 cblock_33
    rw [h33] at hs
    simpa using hs
  have h35 : Nat.count P 17500 = 13816 := by
    have hs := checkCountBlock_sound 9 500 17000 _ 499 cblock_34
    rw [h34] at hs
    simpa using hs
  have h36 : Nat.count P 18000 = 14310 := by
    have hs := checkCountBlock_sound 9 500 17500 _ 494 cblock_35
    rw [h35] at hs
    simpa using hs
  have h37 : Nat.count P 18500 = 14808 := by
    have hs := checkCountBlock_sound 9 500 18000 _ 498 cblock_36
    rw [h36] at hs
    simpa using hs
  have h38 : Nat.count P 19000 = 15306 := by
    have hs := checkCountBlock_sound 9 500 18500 _ 498 cblock_37
    rw [h37] at hs
    simpa using hs
  have h39 : Nat.count P 19500 = 15804 := by
    have hs := checkCountBlock_sound 9 500 19000 _ 498 cblock_38
    rw [h38] at hs
    simpa using hs
  have h40 : Nat.count P 20000 = 16304 := by
    have hs := checkCountBlock_sound 0 500 19500 _ 500 cblock_39
    rw [h39] at hs
    simpa using hs
  have h41 : Nat.count P 20500 = 16802 := by
    have hs := checkCountBlock_sound 9 500 20000 _ 498 cblock_40
    rw [h40] at hs
    simpa using hs
  have h42 : Nat.count P 21000 = 17299 := by
    have hs := checkCountBlock_sound 9 500 20500 _ 497 cblock_41
    rw [h41] at hs
    simpa using hs
  have h43 : Nat.count P 21500 = 17798 := by
    have hs := checkCountBlock_sound 9 500 21000 _ 499 cblock_42
    rw [h42] at hs
    simpa using hs
  have h44 : Nat.count P 22000 = 18296 := by
    have hs := checkCountBlock_sound 9 500 21500 _ 498 cblock_43
    rw [h43] at hs
    simpa using hs
  have h45 : Nat.count P 22500 = 18795 := by
    have hs := checkCountBlock_sound 9 500 22000 _ 499 cblock_44
    rw [h44] at hs
    simpa using hs
  have h46 : Nat.count P 23000 = 19294 := by
    have hs := checkCountBlock_sound 9 500 22500 _ 499 cblock_45
    rw [h45] at hs
    simpa using hs
  have h47 : Nat.count P 23500 = 19792 := by
    have hs := checkCountBlock_sound 9 500 23000 _ 498 cblock_46
    rw [h46] at hs
    simpa using hs
  have h48 : Nat.count P 24000 = 20292 := by
    have hs := checkCountBlock_sound 0 500 23500 _ 500 cblock_47
    rw [h47] at hs
    simpa using hs
  have h49 : Nat.count P 24500 = 20790 := by
    have hs := checkCountBlock_sound 9 500 24000 _ 498 cblock_48
    rw [h48] at hs
    simpa using hs
  have h50 : Nat.count P 25000 = 21290 := by
    have hs := checkCountBlock_sound 0 500 24500 _ 500 cblock_49
    rw [h49] at hs
    simpa using hs
  have h51 : Nat.count P 25500 = 21788 := by
    have hs := checkCountBlock_sound 9 500 25000 _ 498 cblock_50
    rw [h50] at hs
    simpa using hs
  have h52 : Nat.count P 26000 = 22287 := by
    have hs := checkCountBlock_sound 9 500 25500 _ 499 cblock_51
    rw [h51] at hs
    simpa using hs
  have h53 : Nat.count P 26500 = 22786 := by
    have hs := checkCountBlock_sound 9 500 26000 _ 499 cblock_52
    rw [h52] at hs
    simpa using hs
  have h54 : Nat.count P 27000 = 23285 := by
    have hs := checkCountBlock_sound 9 500 26500 _ 499 cblock_53
    rw [h53] at hs
    simpa using hs
  have h55 : Nat.count P 27500 = 23785 := by
    have hs := checkCountBlock_sound 0 500 27000 _ 500 cblock_54
    rw [h54] at hs
    simpa using hs
  have h56 : Nat.count P 28000 = 24285 := by
    have hs := checkCountBlock_sound 0 500 27500 _ 500 cblock_55
    rw [h55] at hs
    simpa using hs
  have h57 : Nat.count P 28500 = 24785 := by
    have hs := checkCountBlock_sound 0 500 28000 _ 500 cblock_56
    rw [h56] at hs
    simpa using hs
  have h58 : Nat.count P 29000 = 25285 := by
    have hs := checkCountBlock_sound 0 500 28500 _ 500 cblock_57
    rw [h57] at hs
    simpa using hs
  have h59 : Nat.count P 29500 = 25785 := by
    have hs := checkCountBlock_sound 0 500 29000 _ 500 cblock_58
    rw [h58] at hs
    simpa using hs
  have h60 : Nat.count P 29785 = 26069 := by
    have hs := checkCountBlock_sound 9 285 29500 _ 284 cblock_59
    rw [h59] at hs
    simpa using hs
  exact h60

end OMA.Maha2_oeis_a007356_R1_H1

theorem OMA.solution : OMA.R_oeis_a007356_R1.H1 :=
  OMA.Maha2_oeis_a007356_R1_H1.main_proof
