import OMAReductions.R_oeis_a344620_R1

private def K : ℕ := 500000
private def fullMask : ℕ := (1 <<< K) - 1
private def loMask : ℕ := fullMask ^^^ ((1 <<< 414) - 1)

private def maskGe (kmin : ℕ) : ℕ := fullMask ^^^ ((1 <<< kmin) - 1)

private def jacFast : ℕ → ℕ → ℕ → ℤ
  | 0, _, _ => 0
  | fuel + 1, a, b =>
    if b = 1 then 1
    else
      let a' := a % b
      if a' = 0 then 0
      else if a' % 2 = 0 then
        let s : ℤ := if b % 8 = 1 ∨ b % 8 = 7 then 1 else -1
        s * jacFast fuel (a' / 2) b
      else
        let s : ℤ := if a' % 4 = 3 ∧ b % 4 = 3 then -1 else 1
        s * jacFast fuel b a'

private def repMask (pat per : ℕ) : ℕ → ℕ
  | 0 => pat &&& fullMask
  | d + 1 =>
    let m := repMask pat per d
    let s := per * 2 ^ d
    if K ≤ s then m else (m ||| (m <<< s)) &&& fullMask

private def sievePrimes : List ℕ :=
  [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997]

private def compOne (q : ℕ) : ℕ :=
  ((repMask 1 q 18) <<< ((q * q - 1) / 2)) &&& fullMask

private def compList : List ℕ → ℕ
  | [] => 0
  | q :: qs => compOne q ||| compList qs

private def compMask : ℕ := compList sievePrimes

private def usedPrimes : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 89, 97, 101, 109, 113, 137, 149, 157, 181, 197, 241, 257, 277, 281]

private def qrPatAux (q : ℕ) : ℕ → ℕ
  | 0 => 0
  | r + 1 => (if jacFast 40 q (2 * r + 1) == 1 then 1 <<< r else 0) ||| qrPatAux q r

private def qrPat (q : ℕ) : ℕ := qrPatAux q (2 * q)

private def usedPats : List (ℕ × ℕ) := [
  (2, 9),
  (3, 33),
  (5, 561),
  (7, 12819),
  (11, 3019293),
  (13, 52590867),
  (17, 9355597521),
  (19, 250773287319),
  (23, 43785097597689),
  (29, 209526284643145821),
  (31, 4271421959024228535),
  (37, 16245971881616863212603),
  (41, 3177688824048672316431381),
  (43, 66165191958980103442544475),
  (47, 10984739927664367267742654385),
  (53, 50560128671479705422125248827897),
  (59, 224217595840150640733460393212042549),
  (61, 4886933625233971617653811799177835223),
  (67, 18773897771109087967613824107933138810171),
  (71, 4096612847326654119008804260795602697115709),
  (73, 69815608833829915932615950543826679141644819),
  (89, 258393939819161857532894407244347503053335340515857717),
  (97, 20013538168143739674374032483443979047078242029883160244275),
  (101, 4292915203116372938412192372732602601223546321967591360667477),
  (109, 410034509573284038505860820323174736212057239727487301906646365343),
  (113, 66993484368140189218249468870033820321056837552300081338572759666937),
  (137, 18708384076768031384296041243752538667914663076582437291115638598861976115339858873),
  (149, 367614744584590573327843174424654592371643652959132309554996333557313331869274211030651677),
  (157, 26961161382082185501547822406842222790643384106895628435330229119492338858234613935427445306227),
  (181, 8772447752690229147069588737102915581686824520224276219013002719857885410187458757049009651740934262823416055),
  (197, 24169893716034050794009161686913639473070259749899206003787783579418297058477469772577412600520667490262246583003077273),
  (241, 11367791996289811668374104346080380758352856423731371740931220372696158276018728503290250425152521592399749329543597993219887339191858523377004695),
  (257, 30111308218037701924202876056214535501643898042246163175823160912073986099528699739538573499891420465128810380642699310297976120260695511038876900026146289),
  (277, 50328538868079992154032520453007382265816523204328501086242984206352595307313883371200600147166878800910067857549493262279936936753698648123719760575249736251496496731),
  (281, 10882353003083325399872242640100351506042090070754167583557413647113606436555459376697538686385886352932272531887140972316473368176993778321251989452822089312639960994077)
]

private def qrMaskFast (q pat : ℕ) : ℕ := (repMask pat (2 * q) 17) &&& fullMask

private def qrMask (q : ℕ) : ℕ := (repMask (qrPat q) (2 * q) 17) &&& fullMask

private def qrTable : List (ℕ × ℕ) := usedPats.map (fun e => (e.1, qrMaskFast e.1 e.2))

private def usedPatsOK : Bool :=
  (usedPats.map Prod.fst == usedPrimes) && usedPats.all (fun e => qrPat e.1 == e.2)

private def lookupMask : List (ℕ × ℕ) → ℕ → ℕ
  | [], _ => 0
  | (k, v) :: rest, q => if q == k then v else lookupMask rest q

private def xnorList (tbl : List (ℕ × ℕ)) : List ℕ → ℕ
  | [] => fullMask
  | q :: qs => fullMask ^^^ (lookupMask tbl q ^^^ xnorList tbl qs)

private def Witness := ℕ × ℕ × List ℕ × ℕ × List ℕ × ℕ × List ℕ

private def witnessList : List Witness := [
  (2, 2, [], 1, [3], 1, [5]),
  (3, 1, [2, 3], 2, [2], 1, [2, 5]),
  (4, 2, [2], 1, [3, 5], 1, [17]),
  (5, 1, [2, 5], 2, [2, 3], 1, [2, 13]),
  (6, 2, [3], 1, [5, 7], 1, [37]),
  (7, 1, [2, 7], 4, [3], 5, [2]),
  (8, 4, [], 3, [7], 1, [5, 13]),
  (9, 3, [2], 4, [5], 1, [2, 41]),
  (10, 2, [5], 3, [11], 1, [101]),
  (11, 1, [2, 11], 2, [2, 3, 5], 1, [2, 61]),
  (12, 2, [2, 3], 1, [11, 13], 1, [5, 29]),
  (13, 1, [2, 13], 2, [2, 3, 7], 1, [2, 5, 17]),
  (14, 2, [7], 1, [3, 5, 13], 1, [197]),
  (15, 1, [2, 3, 5], 4, [2, 7], 1, [2, 113]),
  (16, 4, [2], 1, [3, 5, 17], 1, [257]),
  (17, 1, [2, 17], 12, [2], 1, [2, 5, 29]),
  (18, 6, [], 1, [17, 19], 5, [13]),
  (19, 1, [2, 19], 6, [2, 5], 1, [2, 181]),
  (21, 1, [2, 3, 7], 2, [2, 5, 11], 1, [2, 13, 17]),
  (22, 2, [11], 1, [3, 7, 23], 1, [5, 97]),
  (23, 1, [2, 23], 4, [3, 11], 1, [2, 5, 53]),
  (27, 3, [2, 3], 2, [2, 7, 13], 1, [2, 5, 73]),
  (28, 2, [2, 7], 3, [3, 29], 1, [5, 157]),
  (30, 2, [3, 5], 1, [29, 31], 1, [17, 53]),
  (31, 1, [2, 31], 8, [3, 5], 1, [2, 13, 37]),
  (32, 8, [], 1, [3, 11, 31], 5, [41]),
  (33, 1, [2, 3, 11], 8, [17], 1, [2, 5, 109]),
  (34, 2, [17], 1, [3, 5, 7, 11], 1, [13, 89]),
  (37, 1, [2, 37], 6, [2, 19], 1, [2, 5, 137]),
  (38, 2, [19], 1, [3, 13, 37], 17, [5]),
  (41, 1, [2, 41], 4, [3, 5, 7], 29, [2]),
  (43, 1, [2, 43], 2, [2, 3, 7, 11], 5, [2, 37]),
  (44, 2, [2, 11], 3, [5, 43], 1, [13, 149]),
  (46, 2, [23], 3, [5, 47], 1, [29, 73]),
  (47, 1, [2, 47], 4, [2, 3, 23], 1, [2, 5, 13, 17]),
  (50, 10, [], 7, [3, 17], 1, [41, 61]),
  (53, 1, [2, 53], 6, [2, 3, 13], 1, [2, 5, 281]),
  (55, 1, [2, 5, 11], 12, [3, 7], 1, [2, 17, 89]),
  (57, 1, [2, 3, 19], 4, [7, 29], 5, [2, 5, 13]),
  (60, 2, [2, 3, 5], 1, [59, 61], 1, [13, 277]),
  (64, 8, [2], 3, [5, 7, 13], 1, [17, 241]),
  (68, 2, [2, 17], 1, [3, 23, 67], 5, [5, 37]),
  (70, 2, [5, 7], 1, [3, 23, 71], 13, [29]),
  (72, 12, [], 1, [71, 73], 1, [5, 17, 61]),
  (73, 1, [2, 73], 12, [37], 1, [2, 5, 13, 41]),
  (75, 5, [2, 3], 2, [2, 19, 37], 1, [2, 29, 97]),
  (76, 2, [2, 19], 5, [3, 7, 11], 1, [53, 109])
]

private def witnessMask (tbl : List (ℕ × ℕ)) (w : Witness) : ℕ :=
  let a := w.1
  let p1 := w.2.2.1
  let p2 := w.2.2.2.2.1
  let p3 := w.2.2.2.2.2.2
  xnorList tbl p1 &&& xnorList tbl p2 &&& xnorList tbl p3 &&& maskGe ((a * a + 2) / 2)

private def covList (tbl : List (ℕ × ℕ)) : List Witness → ℕ
  | [] => 0
  | w :: ws => witnessMask tbl w ||| covList tbl ws

private def allWitnessMask : ℕ := covList qrTable witnessList

private def excList : List (ℕ × ℕ) :=
  [(853, 24), (907, 29), (991, 29), (2671, 45), (12511, 25), (17791, 25), (19237, 20), (30271, 20), (31307, 20), (39799, 20), (67427, 26), (97463, 35), (109541, 39), (128201, 59), (137239, 36), (138587, 20), (144167, 26), (200437, 54), (201337, 24), (208907, 20), (213253, 58), (215843, 56), (219767, 29), (231923, 24), (260609, 20), (268883, 20), (271597, 29), (272533, 54), (281191, 20), (284369, 45), (306437, 20), (321617, 29), (329317, 24), (337957, 20), (349409, 20), (362293, 42), (381287, 26), (393079, 25), (394721, 36), (401321, 20), (406093, 26), (412651, 35), (416693, 61), (429509, 52), (443077, 51), (444443, 24), (454417, 24), (457229, 35), (467783, 25), (470837, 20), (473173, 20), (483407, 29), (504877, 20), (509963, 20), (534341, 58), (547171, 48), (555707, 78), (571001, 61), (588767, 26), (599857, 62), (601949, 59), (614561, 20), (628547, 20), (645521, 20), (648019, 66), (661481, 20), (676763, 20), (681631, 20), (685753, 24), (701627, 35), (712357, 20), (719267, 26), (744493, 20), (746129, 59), (795979, 35), (803867, 24), (805403, 65), (828809, 20), (829121, 25), (843397, 20), (852323, 20), (859051, 35), (930773, 45), (934547, 24), (939193, 29), (993689, 20), (998243, 24), (998681, 36)]

private def listMask : List ℕ → ℕ
  | [] => 0
  | x :: xs => (1 <<< x) ||| listMask xs

private def excMask : ℕ := listMask (excList.map (fun e => (e.1 - 1) / 2))

private def sieveOK : Bool :=
  sievePrimes.all (fun q => decide (3 ≤ q ∧ q % 2 = 1))

private def qrPatOK (q : ℕ) : Bool :=
  (List.range (2 * q)).all (fun r => decide (q.gcd (2 * r + 1) ≠ 1) || (jacFast 40 q (2 * r + 1) != 0))

private def usedOK : Bool :=
  usedPrimes.all (fun q => decide (2 ≤ q ∧ q < 828) && qrPatOK q)

private def witnessOK (w : Witness) : Bool :=
  let a := w.1
  let s1 := w.2.1
  let p1 := w.2.2.1
  let s2 := w.2.2.2.1
  let p2 := w.2.2.2.2.1
  let s3 := w.2.2.2.2.2.1
  let p3 := w.2.2.2.2.2.2
  decide (2 ≤ a ∧ (a * a + 2) / 2 ≤ K ∧ 0 < s1 ∧ s1 < 828 ∧ 0 < s2 ∧ s2 < 828 ∧ 0 < s3 ∧ s3 < 828) &&
  decide (2 * a = s1 ^ 2 * p1.prod ∧ a ^ 2 - 1 = s2 ^ 2 * p2.prod ∧ a ^ 2 + 1 = s3 ^ 2 * p3.prod) &&
  p1.all (fun q => decide (q ∈ usedPrimes)) &&
  p2.all (fun q => decide (q ∈ usedPrimes)) &&
  p3.all (fun q => decide (q ∈ usedPrimes))

private def witnessesOK : Bool := witnessList.all witnessOK

private def excOK : Bool :=
  excList.all (fun e =>
    let p := e.1
    let a := e.2
    decide (p % 2 = 1 ∧ 2 ≤ a ∧ a * a + 2 ≤ p) &&
    (jacFast 60 (2 * a) p == 1) &&
    (jacFast 60 (a ^ 2 - 1) p == 1) &&
    (jacFast 60 (a ^ 2 + 1) p == 1))

private theorem h_sieveOK : sieveOK = true := by decide +kernel
set_option maxRecDepth 4000 in
private theorem h_usedOK : usedOK = true := by decide +kernel
private theorem h_witnessesOK : witnessesOK = true := by decide +kernel
private theorem h_excOK : excOK = true := by decide +kernel
set_option maxRecDepth 4000 in
private theorem h_usedPatsOK : usedPatsOK = true := by decide +kernel

private theorem h_checks : sieveOK = true ∧ usedOK = true ∧ witnessesOK = true ∧ excOK = true ∧ usedPatsOK = true :=
  ⟨h_sieveOK, h_usedOK, h_witnessesOK, h_excOK, h_usedPatsOK⟩

set_option maxRecDepth 4000 in
private theorem h_cover : (compMask ||| allWitnessMask ||| excMask) &&& loMask = loMask := by
  decide +kernel

private lemma testBit_fullMask (k : ℕ) : fullMask.testBit k = decide (k < K) := by
  unfold fullMask K
  rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one]

private lemma testBit_loMask (k : ℕ) : loMask.testBit k = decide (414 ≤ k ∧ k < K) := by
  unfold loMask fullMask K
  rw [Nat.testBit_xor, Nat.shiftLeft_eq, Nat.shiftLeft_eq, one_mul, one_mul,
      Nat.testBit_two_pow_sub_one, Nat.testBit_two_pow_sub_one]
  by_cases h1 : k < 500000 <;> by_cases h2 : k < 414 <;> simp [h1, h2] <;> omega

private lemma testBit_maskGe {kmin : ℕ} (hkm : kmin ≤ K) (k : ℕ) :
    (maskGe kmin).testBit k = decide (kmin ≤ k ∧ k < K) := by
  unfold maskGe fullMask K at *
  rw [Nat.testBit_xor, Nat.shiftLeft_eq, Nat.shiftLeft_eq, one_mul, one_mul,
      Nat.testBit_two_pow_sub_one, Nat.testBit_two_pow_sub_one]
  by_cases h1 : k < 500000 <;> by_cases h2 : k < kmin <;> simp [h1, h2] <;> omega

private lemma testBit_one_shiftLeft (x n : ℕ) : ((1 : ℕ) <<< x).testBit n = true ↔ n = x := by
  rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq,
      Nat.testBit_one_eq_true_iff_self_eq_zero]
  omega

private lemma listMask_testBit (xs : List ℕ) (n : ℕ) :
    (listMask xs).testBit n = true ↔ n ∈ xs := by
  induction xs with
  | nil => simp [listMask]
  | cons x xs ih =>
    simp only [listMask, Nat.testBit_lor, Bool.or_eq_true, testBit_one_shiftLeft, ih,
      List.mem_cons]

private lemma jacFast_eq : ∀ (fuel a b : ℕ), b % 2 = 1 → jacFast fuel a b ≠ 0 →
    jacFast fuel a b = jacobiSym (a : ℤ) b
  | 0, _, _, _, h => (h rfl).elim
  | fuel + 1, a, b, hb, h => by
    unfold jacFast at h ⊢
    by_cases hb1 : b = 1
    · simp [hb1]
    · simp only [hb1, ↓reduceIte] at h ⊢
      set a' := a % b
      have hmod : jacobiSym (a : ℤ) b = jacobiSym (a' : ℤ) b := by
        rw [jacobiSym.mod_left (a : ℤ) b]
        congr 1
      rw [hmod]
      by_cases ha0 : a' = 0
      · simp [ha0] at h
      · simp only [ha0, ↓reduceIte] at h ⊢
        by_cases ha2 : a' % 2 = 0
        · simp only [ha2, ↓reduceIte] at h ⊢
          have hmul : (a' : ℤ) = (2 : ℤ) * ((a' / 2 : ℕ) : ℤ) := by
            have : a' = 2 * (a' / 2) := by omega
            exact_mod_cast this
          rw [hmul, jacobiSym.mul_left, jacobiSym.at_two (Nat.odd_iff.mpr hb),
              ZMod.χ₈_nat_eq_if_mod_eight]
          have hne2 : b % 2 ≠ 0 := by omega
          simp only [hne2, ↓reduceIte]
          have hjne : jacFast fuel (a' / 2) b ≠ 0 := fun hz => h (by simp [hz])
          rw [jacFast_eq fuel (a' / 2) b hb hjne]
        · simp only [ha2, ↓reduceIte] at h ⊢
          have haodd : Odd a' := Nat.odd_iff.mpr (by omega)
          have hbodd : Odd b := Nat.odd_iff.mpr hb
          rw [jacobiSym.quadratic_reciprocity haodd hbodd]
          have hjne : jacFast fuel b a' ≠ 0 := fun hz => h (by simp [hz])
          rw [jacFast_eq fuel b a' (by omega) hjne]
          congr 1
          have h1 : a' % 4 = 1 ∨ a' % 4 = 3 := by omega
          have h2 : b % 4 = 1 ∨ b % 4 = 3 := by omega
          rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
          · have hev : Even (a' / 2 * (b / 2)) := Even.mul_right ⟨a' / 4, by omega⟩ _
            simp [h1, h2, hev.neg_one_pow]
          · have hev : Even (a' / 2 * (b / 2)) := Even.mul_right ⟨a' / 4, by omega⟩ _
            simp [h1, h2, hev.neg_one_pow]
          · have hev : Even (a' / 2 * (b / 2)) := Even.mul_left ⟨b / 4, by omega⟩ _
            simp [h1, h2, hev.neg_one_pow]
          · have hodd' : Odd (a' / 2 * (b / 2)) :=
              Odd.mul ⟨a' / 4, by omega⟩ ⟨b / 4, by omega⟩
            simp [h1, h2, hodd'.neg_one_pow]

private lemma repMask_spec (pat per : ℕ) (hper : 0 < per)
    (hpat : ∀ j, per ≤ j → pat.testBit j = false) :
    ∀ (d k : ℕ),
      (k < K → k < per * 2 ^ d → (repMask pat per d).testBit k = pat.testBit (k % per)) ∧
      (per * 2 ^ d ≤ k → (repMask pat per d).testBit k = false) := by
  intro d
  induction d with
  | zero =>
    intro k
    simp only [repMask, pow_zero, mul_one, Nat.testBit_land, testBit_fullMask]
    constructor
    · intro hkK hk
      rw [decide_eq_true hkK, Bool.and_true, Nat.mod_eq_of_lt hk]
    · intro hk
      rw [hpat k hk, Bool.false_and]
  | succ d ih =>
    intro k
    set s := per * 2 ^ d
    have hs2 : per * 2 ^ (d + 1) = s + s := by
      simp only [s, pow_succ]
      ring
    simp only [repMask]
    split_ifs with hKs
    · constructor
      · intro hkK _
        exact (ih k).1 hkK (by omega)
      · intro hk
        exact (ih k).2 (by omega)
    · simp only [Nat.testBit_land, testBit_fullMask, Nat.testBit_lor, Nat.testBit_shiftLeft]
      constructor
      · intro hkK hk
        rw [decide_eq_true hkK, Bool.and_true]
        rw [hs2] at hk
        change ((repMask pat per d).testBit k || (decide (k ≥ s) && (repMask pat per d).testBit (k - s))) = _
        by_cases hks : k < s
        · have hnot : decide (k ≥ s) = false := decide_eq_false (by omega)
          simp only [hnot, Bool.false_and, Bool.or_false]
          exact (ih k).1 hkK hks
        · have hle : s ≤ k := by omega
          have hm0 : (repMask pat per d).testBit k = false := (ih k).2 hle
          have hdec : decide (k ≥ s) = true := decide_eq_true hle
          simp only [hm0, hdec, Bool.true_and, Bool.false_or]
          rw [(ih (k - s)).1 (by omega) (by omega)]
          have hkeq : k = (k - s) + per * 2 ^ d := by omega
          conv_rhs => rw [hkeq]
          rw [Nat.add_mul_mod_self_left]
      · intro hk
        rw [hs2] at hk
        change (((repMask pat per d).testBit k || (decide (k ≥ s) && (repMask pat per d).testBit (k - s))) && decide (k < K)) = false
        have hm0 : (repMask pat per d).testBit k = false := (ih k).2 (by omega)
        have hm1 : (repMask pat per d).testBit (k - s) = false := (ih (k - s)).2 (by omega)
        simp [hm0, hm1]

private lemma compOne_sound {q k : ℕ} (hq3 : 3 ≤ q) (hqo : q % 2 = 1) (hk : k < K)
    (h : (compOne q).testBit k = true) : ¬ (2 * k + 1).Prime := by
  unfold compOne at h
  simp only [Nat.testBit_land, Bool.and_eq_true, Nat.testBit_shiftLeft, decide_eq_true_eq] at h
  rcases h with ⟨⟨htle, hrep⟩, _⟩
  have h1bit : ∀ j, q ≤ j → (1 : ℕ).testBit j = false := by
    intro j hj
    cases htb : (1 : ℕ).testBit j
    · rfl
    · have := Nat.testBit_one_eq_true_iff_self_eq_zero.mp htb
      omega
  have hbound : k - (q * q - 1) / 2 < q * 2 ^ 18 := by
    have : 3 * 2 ^ 18 ≤ q * 2 ^ 18 := Nat.mul_le_mul_right _ hq3
    unfold K at hk
    omega
  rw [(repMask_spec 1 q (by omega) h1bit 18 (k - (q * q - 1) / 2)).1 (by omega) hbound] at hrep
  have hmod0 : (k - (q * q - 1) / 2) % q = 0 :=
    Nat.testBit_one_eq_true_iff_self_eq_zero.mp hrep
  have hqq_odd : q * q % 2 = 1 := by
    rw [Nat.mul_mod, hqo]
  have h2t : 2 * ((q * q - 1) / 2) + 1 = q * q := by omega
  have hqdiv : q ∣ (k - (q * q - 1) / 2) := Nat.dvd_of_mod_eq_zero hmod0
  obtain ⟨m, hm⟩ := hqdiv
  have hp_eq : 2 * k + 1 = q * (q + 2 * m) := by
    have : 2 * k + 1 = (2 * ((q * q - 1) / 2) + 1) + 2 * (k - (q * q - 1) / 2) := by omega
    rw [this, h2t, hm]
    ring
  intro hp
  have hdvd : q ∣ 2 * k + 1 := ⟨q + 2 * m, hp_eq⟩
  rcases hp.eq_one_or_self_of_dvd q hdvd with h1 | hself
  · omega
  · have hqlt : q < q * q := by nlinarith
    have hle : q * q ≤ 2 * k + 1 := by omega
    omega

private lemma compList_sound (qs : List ℕ) (hqs : ∀ q ∈ qs, 3 ≤ q ∧ q % 2 = 1)
    {k : ℕ} (hk : k < K) (h : (compList qs).testBit k = true) : ¬ (2 * k + 1).Prime := by
  induction qs with
  | nil => simp [compList] at h
  | cons q qs ih =>
    simp only [compList, Nat.testBit_lor, Bool.or_eq_true] at h
    rcases h with h1 | h2
    · have hq := hqs q List.mem_cons_self
      exact compOne_sound hq.1 hq.2 hk h1
    · exact ih (fun x hx => hqs x (List.mem_cons_of_mem _ hx)) h2

private lemma qrPatAux_spec (q : ℕ) :
    ∀ (n j : ℕ),
      (n ≤ j → (qrPatAux q n).testBit j = false) ∧
      (j < n → (qrPatAux q n).testBit j = (jacFast 40 q (2 * j + 1) == 1)) := by
  intro n
  induction n with
  | zero =>
    intro j
    exact ⟨fun _ => by simp [qrPatAux], fun hj => by omega⟩
  | succ n ih =>
    intro j
    simp only [qrPatAux, Nat.testBit_lor]
    constructor
    · intro hj
      have h1 : (if jacFast 40 q (2 * n + 1) == 1 then (1 : ℕ) <<< n else 0).testBit j = false := by
        split
        · cases htb : ((1 : ℕ) <<< n).testBit j
          · rfl
          · have := (testBit_one_shiftLeft n j).mp htb
            omega
        · simp
      rw [h1, (ih j).1 (by omega)]
      rfl
    · intro hj
      rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hj) with rfl | hlt
      · rw [(ih j).1 (le_refl j), Bool.or_false]
        split
        · rename_i hbeq
          rw [hbeq]
          exact (testBit_one_shiftLeft j j).mpr rfl
        · rename_i hbeq
          have hf : (jacFast 40 q (2 * j + 1) == 1) = false := Bool.eq_false_iff.mpr hbeq
          rw [hf]
          simp
      · have h1 : (if jacFast 40 q (2 * n + 1) == 1 then (1 : ℕ) <<< n else 0).testBit j = false := by
          split
          · cases htb : ((1 : ℕ) <<< n).testBit j
            · rfl
            · have := (testBit_one_shiftLeft n j).mp htb
              omega
          · simp
        rw [h1, Bool.false_or, (ih j).2 hlt]

private lemma lookupMask_map (qs : List ℕ) (f : ℕ → ℕ) {q : ℕ} (hq : q ∈ qs) :
    lookupMask (qs.map (fun x => (x, f x))) q = f q := by
  induction qs with
  | nil => exact nomatch hq
  | cons x xs ih =>
    simp only [List.map_cons, lookupMask]
    by_cases h : q = x
    · subst h; simp
    · have hne : (q == x) = false := beq_false_of_ne h
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      exact ih ((List.mem_cons.mp hq).resolve_left h)

private lemma qrMask_spec {q k : ℕ} (hq : q ∈ usedPrimes) (hk : k < K)
    (hp : (2 * k + 1).Prime) (hlo : 828 < 2 * k + 1) :
    jacobiSym (q : ℤ) (2 * k + 1) = if (qrMask q).testBit k then 1 else -1 := by
  have hu := List.all_eq_true.mp h_checks.2.1 q hq
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hu
  rcases hu with ⟨⟨hq2, hq828⟩, hpatok⟩
  set p := 2 * k + 1
  have hp_odd : Odd p := ⟨k, by omega⟩
  have hqp : Nat.Coprime q p :=
    ((hp.coprime_iff_not_dvd).mpr (Nat.not_dvd_of_pos_of_lt (by omega : 0 < q) (by omega : q < p))).symm
  set r := k % (2 * q)
  have hrlt : r < 2 * q := Nat.mod_lt k (by omega)
  have hpeq : p = (2 * r + 1) + (4 * q) * (k / (2 * q)) := by
    have hdm : 2 * q * (k / (2 * q)) + r = k := Nat.div_add_mod k (2 * q)
    calc p = 2 * k + 1 := rfl
      _ = 2 * (2 * q * (k / (2 * q)) + r) + 1 := by rw [hdm]
      _ = (2 * r + 1) + (4 * q) * (k / (2 * q)) := by ring
  have hmod : p % (4 * q) = 2 * r + 1 := by
    rw [hpeq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  have hcop_r : q.gcd (2 * r + 1) = 1 := by
    have hd : q.gcd (2 * r + 1) ∣ p := by
      rw [hpeq]
      exact dvd_add (Nat.gcd_dvd_right _ _)
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (Nat.gcd_dvd_left _ _) 4) _)
    have h3 : q.gcd (2 * r + 1) ∣ q.gcd p := Nat.dvd_gcd (Nat.gcd_dvd_left _ _) hd
    rw [hqp.gcd_eq_one, Nat.dvd_one] at h3
    exact h3
  have hjne : jacFast 40 q (2 * r + 1) ≠ 0 := by
    have hok := List.all_eq_true.mp hpatok r (List.mem_range.mpr hrlt)
    simp only [Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at hok
    rcases hok with hbad | hgood
    · exact (hbad hcop_r).elim
    · exact hgood
  have hjeq : jacFast 40 q (2 * r + 1) = jacobiSym (q : ℤ) p := by
    rw [jacFast_eq 40 q (2 * r + 1) (by omega) hjne, ← hmod, ← jacobiSym.mod_right' q hp_odd]
  have hbit : (qrMask q).testBit k = (jacFast 40 q (2 * r + 1) == 1) := by
    unfold qrMask qrPat
    rw [Nat.testBit_land, testBit_fullMask, decide_eq_true hk, Bool.and_true]
    have hbound : k < (2 * q) * 2 ^ 17 := by
      have : 4 * 2 ^ 17 ≤ (2 * q) * 2 ^ 17 := Nat.mul_le_mul_right _ (by omega)
      unfold K at hk
      omega
    rw [(repMask_spec (qrPatAux q (2 * q)) (2 * q) (by omega) (fun j hj => (qrPatAux_spec q (2 * q) j).1 hj) 17 k).1 hk hbound]
    exact (qrPatAux_spec q (2 * q) r).2 hrlt
  have hpm := (@OMA.R_oeis_a344620_R1.symbols p q hp (by omega) (by omega)).2
  rw [hbit, hjeq]
  rcases hpm with h1 | hm1
  · rw [h1]; rfl
  · rw [hm1]; rfl

private lemma xnorList_spec (qs : List ℕ) (hqs : ∀ q ∈ qs, q ∈ usedPrimes)
    {k : ℕ} (hk : k < K) (hp : (2 * k + 1).Prime) (hlo : 828 < 2 * k + 1) :
    jacobiSym ((qs.prod : ℕ) : ℤ) (2 * k + 1) =
      if (xnorList qrTable qs).testBit k then 1 else -1 := by
  induction qs with
  | nil =>
    simp only [List.prod_nil, Nat.cast_one, jacobiSym.one_left, xnorList, testBit_fullMask,
      decide_eq_true hk, ↓reduceIte]
  | cons q qs ih =>
    have hq : q ∈ usedPrimes := hqs q List.mem_cons_self
    have hqs' : ∀ x ∈ qs, x ∈ usedPrimes := fun x hx => hqs x (List.mem_cons_of_mem _ hx)
    simp only [List.prod_cons, Nat.cast_mul, jacobiSym.mul_left, xnorList, Nat.testBit_xor,
      testBit_fullMask, decide_eq_true hk]
    rw [qrMask_spec hq hk hp hlo, ih hqs']
    have hlu : lookupMask qrTable q = qrMask q := by
      have hup := h_checks.2.2.2.2
      simp only [usedPatsOK, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hup
      have hmap : qrTable = usedPrimes.map (fun x => (x, qrMask x)) := by
        unfold qrTable
        rw [← hup.1, List.map_map]
        apply List.map_congr_left
        intro e he
        simp only [Function.comp_apply, qrMaskFast, qrMask, hup.2 e he]
      rw [hmap]
      exact lookupMask_map usedPrimes qrMask hq
    rw [hlu]
    cases (qrMask q).testBit k <;> cases (xnorList qrTable qs).testBit k <;> rfl

private lemma sq_mul_jacobi {s m p : ℕ} (hs0 : 0 < s) (hs828 : s < 828)
    (hp : p.Prime) (hlo : 828 < p) :
    jacobiSym ((s ^ 2 * m : ℕ) : ℤ) p = jacobiSym (m : ℤ) p := by
  have hcop : Nat.Coprime s p :=
    ((hp.coprime_iff_not_dvd).mpr (Nat.not_dvd_of_pos_of_lt hs0 (by omega))).symm
  have hg : (s : ℤ).gcd p = 1 := hcop
  push_cast
  rw [jacobiSym.mul_left, jacobiSym.sq_one' hg, one_mul]

private lemma witnessMask_sound {w : Witness} (hw : witnessOK w = true)
    {k : ℕ} (hk : k < K) (hp : (2 * k + 1).Prime) (hlo : 828 < 2 * k + 1)
    (hbit : (witnessMask qrTable w).testBit k = true) :
    ∃ a ∈ Finset.Icc 2 ((2 * k + 1) - 2).sqrt,
      jacobiSym (2 * a : ℕ) (2 * k + 1) + jacobiSym (a ^ 2 - 1 : ℕ) (2 * k + 1) +
        jacobiSym (a ^ 2 + 1 : ℕ) (2 * k + 1) = 3 := by
  rcases w with ⟨a, s1, p1, s2, p2, s3, p3⟩
  simp only [witnessOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hw
  obtain ⟨⟨⟨⟨⟨ha2, hkmin, hs10, hs1lt, hs20, hs2lt, hs30, hs3lt⟩, he1, he2, he3⟩, hp1⟩, hp2⟩, hp3⟩ := hw
  unfold witnessMask at hbit
  dsimp only at hbit
  simp only [Nat.testBit_land, Bool.and_eq_true, testBit_maskGe hkmin, decide_eq_true_eq] at hbit
  obtain ⟨⟨⟨hb1, hb2⟩, hb3⟩, hge, _⟩ := hbit
  have hj1 : jacobiSym (2 * a : ℕ) (2 * k + 1) = 1 := by
    rw [he1, sq_mul_jacobi hs10 hs1lt hp hlo, xnorList_spec p1 hp1 hk hp hlo, hb1]
    rfl
  have hj2 : jacobiSym (a ^ 2 - 1 : ℕ) (2 * k + 1) = 1 := by
    rw [he2, sq_mul_jacobi hs20 hs2lt hp hlo, xnorList_spec p2 hp2 hk hp hlo, hb2]
    rfl
  have hj3 : jacobiSym (a ^ 2 + 1 : ℕ) (2 * k + 1) = 1 := by
    rw [he3, sq_mul_jacobi hs30 hs3lt hp hlo, xnorList_spec p3 hp3 hk hp hlo, hb3]
    rfl
  refine ⟨a, Finset.mem_Icc.mpr ⟨ha2, Nat.le_sqrt'.mpr ?_⟩, ?_⟩
  · have : a ^ 2 = a * a := sq a
    omega
  · rw [hj1, hj2, hj3]
    rfl

private lemma covList_sound (ws : List Witness) (hws : ∀ w ∈ ws, witnessOK w = true)
    {k : ℕ} (hk : k < K) (hp : (2 * k + 1).Prime) (hlo : 828 < 2 * k + 1)
    (hbit : (covList qrTable ws).testBit k = true) :
    ∃ a ∈ Finset.Icc 2 ((2 * k + 1) - 2).sqrt,
      jacobiSym (2 * a : ℕ) (2 * k + 1) + jacobiSym (a ^ 2 - 1 : ℕ) (2 * k + 1) +
        jacobiSym (a ^ 2 + 1 : ℕ) (2 * k + 1) = 3 := by
  induction ws with
  | nil => simp [covList] at hbit
  | cons w ws ih =>
    simp only [covList, Nat.testBit_lor, Bool.or_eq_true] at hbit
    rcases hbit with h1 | h2
    · exact witnessMask_sound (hws w List.mem_cons_self) hk hp hlo h1
    · exact ih (fun x hx => hws x (List.mem_cons_of_mem _ hx)) h2

theorem OMA.solution : OMA.R_oeis_a344620_R1.H1 := by
  intro p hp hlo hhi
  have hp_odd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with rfl | hodd
    · omega
    · exact hodd
  set k := (p - 1) / 2
  have hpk : p = 2 * k + 1 := by omega
  have hk_lo : 414 ≤ k := by omega
  have hk_hi : k < K := by unfold K; omega
  have hcov := congrArg (fun x => x.testBit k) h_cover
  have hlo_bit : loMask.testBit k = true := by
    rw [testBit_loMask]
    exact decide_eq_true ⟨hk_lo, hk_hi⟩
  simp only [Nat.testBit_land, Nat.testBit_lor, hlo_bit, Bool.and_true] at hcov
  rw [Bool.or_eq_true, Bool.or_eq_true] at hcov
  rw [hpk] at hp hlo ⊢
  rcases hcov with (hcomp | hwit) | hexc
  · exfalso
    exact compList_sound sievePrimes
      (fun q hq => of_decide_eq_true (List.all_eq_true.mp h_checks.1 q hq)) hk_hi hcomp hp
  · exact covList_sound witnessList
      (fun w hw => List.all_eq_true.mp h_checks.2.2.1 w hw) hk_hi hp hlo hwit
  · unfold excMask at hexc
    rw [listMask_testBit, List.mem_map] at hexc
    rcases hexc with ⟨⟨p', a⟩, hmem, hkeq⟩
    have hok := List.all_eq_true.mp h_checks.2.2.2.1 (p', a) hmem
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok
    obtain ⟨⟨⟨⟨hp'o, ha2, hale⟩, hj1⟩, hj2⟩, hj3⟩ := hok
    have hp'eq : p' = 2 * k + 1 := by omega
    subst hp'eq
    have he1 : jacobiSym (2 * a : ℕ) (2 * k + 1) = 1 :=
      (jacFast_eq 60 (2 * a) (2 * k + 1) hp'o (by rw [hj1]; decide)).symm.trans hj1
    have he2 : jacobiSym (a ^ 2 - 1 : ℕ) (2 * k + 1) = 1 :=
      (jacFast_eq 60 (a ^ 2 - 1) (2 * k + 1) hp'o (by rw [hj2]; decide)).symm.trans hj2
    have he3 : jacobiSym (a ^ 2 + 1 : ℕ) (2 * k + 1) = 1 :=
      (jacFast_eq 60 (a ^ 2 + 1) (2 * k + 1) hp'o (by rw [hj3]; decide)).symm.trans hj3
    refine ⟨a, Finset.mem_Icc.mpr ⟨ha2, Nat.le_sqrt'.mpr ?_⟩, ?_⟩
    · have : a ^ 2 = a * a := sq a
      omega
    · rw [he1, he2, he3]
      rfl
