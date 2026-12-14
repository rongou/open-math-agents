import OMAReductions.R_oeis_a338566_R1_H1_R1

-- Credit: @Ethant35

/-!
# OEIS A338566, even quotient windows

Write g = q-p, b = r-q, m = 2k+1. The equation becomes
(g+b)b = 2(mr+1). Equal gaps would give a nontrivial square root of 1 modulo r.
Also 3 cannot divide m, since the three primes above 3 would occupy three
different residues modulo 3.

If g < b, then b divides mr+1 and mr+1 < b² < 2(mr+1).
If b < g, then mq+1 < g² and (g+2m)²+8(mp+1) = (g+2b-2m)².
Each remaining question asks for an interior prime using only the endpoints
of one interval and an arithmetic test. The third prime disappears.

The finite range uses a sparse chain of prime witnesses. Every edge u,v
satisfies (v-u)² ≤ v except three small edges. This inequality passes to
each consecutive prime pair x,y inside the edge. The kernel checks primality
of each witness v via gcd(v, floor(sqrt(v))!) = 1.
-/

namespace OMA.R_oeis_a338566_R1_H1_R1_H2_R1

open OMA.S_oeis_a338566

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/reductions/oeis-a338566.R1.H1.R1.lean#L13-L16 (via LTS Wiki)
private theorem next_spec (n : ℕ) : n < nextPrime n ∧ (nextPrime n).Prime := by
  apply Nat.sInf_mem (s := {q : ℕ | n < q ∧ q.Prime})
  obtain ⟨q, hq, hp⟩ := Nat.exists_infinite_primes (n + 1)
  exact ⟨q, hq, hp⟩

private theorem gap_cover {x y : ℕ} (hx : x.Prime) (hy : y.Prime) (hxy : x < y)
    (hn : ∀ t : ℕ, x < t → t.Prime → y ≤ t) (hb : y < (y-x)^2)
    (u : ℕ) (l : List ℕ) (hu : u ≤ x) (hl : x < l.getLastD u)
    (hc : (u :: l).IsChain (fun i j : ℕ => 2 ≤ j ∧ j.gcd j.sqrt.factorial = 1 ∧
        ((j-i)^2 ≤ j ∨ (i = 7 ∧ j = 11) ∨ (i = 23 ∧ j = 29) ∨ (i = 113 ∧ j = 127)))) :
    (x = 7 ∧ y = 11) ∨ (x = 23 ∧ y = 29) ∨ (x = 113 ∧ y = 127) := by
  induction l generalizing u with
  | nil => exact (not_lt.mpr hu hl).elim
  | cons v l ih =>
    rw [List.getLastD_cons] at hl
    obtain ⟨⟨hv2, hcpr, hbound⟩, htail⟩ := List.isChain_cons_cons.mp hc
    by_cases hvx : v ≤ x
    · exact ih v hvx hl htail
    have hv : v.Prime := by
      have hm := (Nat.coprime_factorial_iff (show v ≠ 1 by omega)).mp
        (Nat.coprime_iff_gcd_eq_one.mpr hcpr)
      exact Nat.prime_def_le_sqrt.mpr ⟨hv2, fun z hz hs hd =>
        (not_le.mpr hm) ((Nat.minFac_le_of_dvd hz hd).trans hs)⟩
    have hyv := hn v (by omega) hv
    let d := y - x
    have hd : 0 < d := by unfold d; omega
    have hsum : x + d = y := by unfold d; omega
    change y < d ^ 2 at hb
    rcases hbound with hh | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have hle : d + (v-y) ≤ v-u := by omega
      have hz := Nat.pow_le_pow_left hle 2
      have hdv : v = y+(v-y) := by omega
      have hpos : v-y ≤ (v-y)*d := by simpa using Nat.mul_le_mul_left (v-y) hd
      nlinarith
    · have : 4 ≤ d := by
        by_contra! h
        nlinarith
      omega
    · have : 6 ≤ d := by
        by_contra! h
        nlinarith
      omega
    · have : 12 ≤ d := by
        by_contra! h
        nlinarith
      have xx : x = 113 := by
        have xb : x ≤ 115 := by omega
        interval_cases x <;> first | rfl | norm_num at hx
      have yy : y = 127 := by
        have yb : 125 ≤ y := by omega
        interval_cases y <;> first | rfl | norm_num at hy
      exact .inr (.inr ⟨xx, yy⟩)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem cover_from_2 {x y : ℕ} (hu : 2 ≤ x) (hx : x.Prime) (hy : y.Prime) (hxy : x < y)
    (hn : ∀ t : ℕ, x < t → t.Prime → y ≤ t) (hb : y < (y-x)^2) :
    20947 ≤ x ∨ (x = 7 ∧ y = 11) ∨ (x = 23 ∧ y = 29) ∨ (x = 113 ∧ y = 127) := by
  by_cases hx' : 20947 ≤ x
  · exact .inl hx'
  right
  apply gap_cover hx hy hxy hn hb 2
    [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 43,
     47, 53, 59, 67, 73, 79, 83, 89, 97, 107, 113, 127,
     137, 149, 157, 167, 179, 191, 199, 211, 223, 233, 241, 257,
     271, 283, 293, 307, 317, 331, 349, 367, 383, 401, 421, 439,
     457, 467, 487, 509, 523, 541, 563, 587, 607, 631, 653, 677,
     701, 727, 751, 773, 797, 823, 839, 863, 887, 911, 941, 971,
     997, 1021, 1051, 1069, 1097, 1129, 1163, 1193, 1223, 1249, 1283, 1319,
     1327, 1361, 1381, 1409, 1447, 1483, 1511, 1549, 1583, 1621, 1657, 1697,
     1733, 1759, 1801, 1831, 1873, 1913, 1951, 1993, 2029, 2069, 2113, 2153,
     2179, 2221, 2267, 2311, 2357, 2399, 2447, 2477, 2521, 2557, 2593, 2633,
     2683, 2731, 2777, 2819, 2861, 2909, 2963, 3011, 3061, 3109, 3163, 3217,
     3271, 3323, 3373, 3413, 3469, 3527, 3583, 3643, 3701, 3761, 3821, 3881,
     3943, 4003, 4057, 4111, 4159, 4219, 4283, 4339, 4397, 4463, 4523, 4583,
     4651, 4703, 4759, 4817, 4877, 4943, 5011, 5081, 5147, 5209, 5281, 5351,
     5419, 5483, 5557, 5623, 5693, 5749, 5821, 5897, 5953, 6029, 6101, 6173,
     6247, 6323, 6397, 6473, 6553, 6619, 6691, 6763, 6841, 6917, 6997, 7079,
     7159, 7243, 7321, 7393, 7477, 7561, 7643, 7727, 7793, 7879, 7963, 8039,
     8123, 8209, 8297, 8387, 8467, 8543, 8629, 8719, 8807, 8893, 8971, 9059,
     9151, 9241, 9337, 9433, 9521, 9619, 9697, 9791, 9887, 9973, 10069, 10169,
     10267, 10357, 10459, 10559, 10657, 10753, 10853, 10957, 11059, 11161, 11261, 11353,
     11447, 11551, 11657, 11743, 11839, 11941, 12049, 12157, 12263, 12373, 12479, 12589,
     12697, 12809, 12919, 13033, 13147, 13259, 13367, 13477, 13591, 13697, 13807, 13921,
     14033, 14149, 14251, 14369, 14489, 14593, 14713, 14831, 14951, 15073, 15193, 15313,
     15427, 15551, 15671, 15791, 15913, 16033, 16141, 16267, 16381, 16493, 16619, 16747,
     16871, 16993, 17123, 17239, 17359, 17491, 17623, 17749, 17881, 18013, 18143, 18269,
     18401, 18523, 18637, 18773, 18899, 19031, 19163, 19301, 19433, 19571, 19709, 19843,
     19979, 20117, 20249, 20389, 20521, 20663, 20807, 20947] hu
  · exact Nat.lt_of_not_ge hx'
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem cover_from_20947 {x y : ℕ} (hu : 20947 ≤ x) (hx : x.Prime) (hy : y.Prime) (hxy : x < y)
    (hn : ∀ t : ℕ, x < t → t.Prime → y ≤ t) (hb : y < (y-x)^2) :
    89113 ≤ x ∨ (x = 7 ∧ y = 11) ∨ (x = 23 ∧ y = 29) ∨ (x = 113 ∧ y = 127) := by
  by_cases hx' : 89113 ≤ x
  · exact .inl hx'
  right
  apply gap_cover hx hy hxy hn hb 20947
    [21089, 21227, 21347, 21493, 21617, 21757, 21893, 22039, 22171, 22307, 22453, 22573,
     22721, 22871, 23021, 23173, 23321, 23473, 23623, 23773, 23917, 24071, 24223, 24379,
     24533, 24683, 24821, 24979, 25127, 25261, 25411, 25561, 25717, 25873, 26029, 26189,
     26347, 26501, 26647, 26801, 26959, 27109, 27271, 27431, 27583, 27749, 27901, 28057,
     28219, 28387, 28549, 28711, 28879, 29033, 29201, 29363, 29531, 29683, 29851, 30013,
     30181, 30347, 30517, 30689, 30859, 31033, 31193, 31357, 31531, 31699, 31873, 32051,
     32213, 32381, 32561, 32719, 32887, 33053, 33223, 33403, 33581, 33757, 33941, 34123,
     34303, 34487, 34673, 34849, 35027, 35201, 35381, 35569, 35753, 35933, 36109, 36299,
     36479, 36653, 36833, 37021, 37201, 37379, 37571, 37747, 37907, 38083, 38273, 38461,
     38653, 38839, 39023, 39217, 39409, 39607, 39799, 39989, 40189, 40387, 40583, 40771,
     40973, 41161, 41357, 41549, 41737, 41941, 42139, 42337, 42533, 42737, 42943, 43133,
     43331, 43517, 43721, 43913, 44123, 44293, 44501, 44711, 44917, 45127, 45337, 45541,
     45751, 45959, 46171, 46381, 46591, 46807, 47017, 47221, 47431, 47639, 47857, 48073,
     48281, 48497, 48679, 48889, 49109, 49331, 49549, 49757, 49957, 50177, 50387, 50599,
     50821, 51043, 51263, 51487, 51713, 51929, 52153, 52379, 52583, 52807, 53017, 53239,
     53453, 53681, 53899, 54121, 54347, 54577, 54799, 55021, 55249, 55469, 55697, 55933,
     56167, 56401, 56633, 56857, 57089, 57301, 57529, 57751, 57991, 58231, 58453, 58693,
     58921, 59159, 59399, 59629, 59863, 60107, 60343, 60589, 60821, 61057, 61297, 61543,
     61781, 62017, 62233, 62477, 62723, 62971, 63211, 63443, 63691, 63929, 64171, 64403,
     64633, 64879, 65129, 65381, 65633, 65881, 66137, 66383, 66629, 66883, 67141, 67399,
     67651, 67901, 68161, 68399, 68659, 68917, 69163, 69403, 69661, 69911, 70163, 70423,
     70687, 70951, 71209, 71473, 71719, 71987, 72253, 72503, 72767, 73037, 73303, 73571,
     73823, 74093, 74363, 74623, 74891, 75161, 75431, 75703, 75967, 76243, 76519, 76781,
     77047, 77323, 77591, 77867, 78139, 78401, 78653, 78929, 79201, 79481, 79757, 80039,
     80317, 80599, 80863, 81131, 81409, 81689, 81973, 82241, 82507, 82793, 83077, 83357,
     83641, 83921, 84211, 84499, 84787, 85061, 85333, 85621, 85909, 86201, 86491, 86783,
     87071, 87359, 87649, 87943, 88237, 88523, 88819, 89113] hu
  · exact Nat.lt_of_not_ge hx'
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem cover_from_89113 {x y : ℕ} (hu : 89113 ≤ x) (hx : x.Prime) (hy : y.Prime) (hxy : x < y)
    (hn : ∀ t : ℕ, x < t → t.Prime → y ≤ t) (hb : y < (y-x)^2) :
    206749 ≤ x ∨ (x = 7 ∧ y = 11) ∨ (x = 23 ∧ y = 29) ∨ (x = 113 ∧ y = 127) := by
  by_cases hx' : 206749 ≤ x
  · exact .inl hx'
  right
  apply gap_cover hx hy hxy hn hb 89113
    [89399, 89689, 89983, 90281, 90547, 90847, 91141, 91433, 91733, 92033, 92333, 92627,
     92927, 93229, 93529, 93827, 94121, 94427, 94727, 95027, 95327, 95633, 95929, 96233,
     96527, 96827, 97127, 97429, 97729, 98041, 98347, 98641, 98953, 99259, 99571, 99881,
     100193, 100501, 100811, 101119, 101429, 101747, 102061, 102367, 102679, 102983, 103291, 103591,
     103913, 104233, 104551, 104869, 105173, 105491, 105769, 106087, 106411, 106727, 107053, 107377,
     107699, 108023, 108347, 108649, 108971, 109297, 109621, 109943, 110273, 110603, 110933, 111263,
     111593, 111919, 112253, 112583, 112919, 113233, 113567, 113903, 114229, 114553, 114889, 115223,
     115561, 115901, 116239, 116579, 116911, 117251, 117577, 117917, 118259, 118603, 118931, 119267,
     119611, 119953, 120299, 120641, 120977, 121321, 121661, 121997, 122327, 122663, 123007, 123341,
     123677, 124021, 124367, 124717, 125063, 125407, 125753, 126107, 126461, 126781, 127133, 127487,
     127843, 128201, 128551, 128903, 129229, 129587, 129937, 130279, 130639, 130987, 131321, 131671,
     132019, 132371, 132721, 133073, 133417, 133781, 134129, 134489, 134851, 135211, 135571, 135937,
     136303, 136657, 136999, 137369, 137737, 138107, 138469, 138841, 139201, 139571, 139943, 140317,
     140689, 141061, 141413, 141773, 142123, 142469, 142841, 143197, 143573, 143947, 144323, 144701,
     145069, 145441, 145819, 146197, 146563, 146941, 147319, 147703, 148079, 148457, 148829, 149213,
     149579, 149953, 150329, 150707, 151091, 151477, 151849, 152239, 152629, 153001, 153379, 153763,
     154153, 154543, 154933, 155327, 155719, 156109, 156493, 156887, 157279, 157669, 158047, 158443,
     158803, 159199, 159589, 159979, 160373, 160757, 161149, 161543, 161923, 162293, 162691, 163063,
     163433, 163819, 164209, 164599, 165001, 165397, 165799, 166189, 166597, 166987, 167393, 167801,
     168211, 168617, 169019, 169427, 169837, 170249, 170647, 171053, 171467, 171881, 172283, 172687,
     173099, 173501, 173917, 174331, 174749, 175141, 175543, 175961, 176369, 176789, 177209, 177623,
     178039, 178447, 178859, 179281, 179693, 180097, 180511, 180907, 181303, 181729, 182141, 182561,
     182981, 183397, 183823, 184241, 184669, 185099, 185527, 185957, 186379, 186799, 187223, 187651,
     188029, 188459, 188891, 189311, 189743, 190159, 190591, 191027, 191461, 191899, 192323, 192757,
     193189, 193619, 194057, 194483, 194917, 195353, 195791, 196201, 196643, 197083, 197521, 197963,
     198397, 198841, 199267, 199697, 200131, 200573, 201011, 201451, 201893, 202339, 202777, 203227,
     203669, 204107, 204557, 204983, 205433, 205883, 206303, 206749] hu
  · exact Nat.lt_of_not_ge hx'
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem cover_from_206749 {x y : ℕ} (hu : 206749 ≤ x) (hx : x.Prime) (hy : y.Prime) (hxy : x < y)
    (hn : ∀ t : ℕ, x < t → t.Prime → y ≤ t) (hb : y < (y-x)^2) :
    374219 ≤ x ∨ (x = 7 ∧ y = 11) ∨ (x = 23 ∧ y = 29) ∨ (x = 113 ∧ y = 127) := by
  by_cases hx' : 374219 ≤ x
  · exact .inl hx'
  right
  apply gap_cover hx hy hxy hn hb 206749
    [207199, 207653, 208099, 208553, 208997, 209449, 209887, 210323, 210773, 211231, 211691, 212141,
     212593, 213043, 213491, 213953, 214399, 214853, 215317, 215771, 216233, 216679, 217121, 217579,
     218021, 218479, 218941, 219409, 219871, 220333, 220793, 221261, 221729, 222199, 222659, 223129,
     223589, 224057, 224527, 224993, 225461, 225931, 226397, 226871, 227303, 227743, 228211, 228677,
     229153, 229631, 230107, 230567, 231041, 231503, 231967, 232439, 232919, 233371, 233851, 234331,
     234811, 235289, 235751, 236231, 236713, 237179, 237631, 238109, 238591, 239069, 239557, 240043,
     240517, 240997, 241469, 241951, 242441, 242927, 243403, 243889, 244381, 244873, 245339, 245821,
     246317, 246811, 247301, 247781, 248267, 248753, 249233, 249727, 250199, 250693, 251191, 251677,
     252173, 252667, 253159, 253661, 254161, 254663, 255149, 255653, 256147, 256651, 257141, 257639,
     258143, 258637, 259123, 259631, 260137, 260647, 261127, 261637, 262147, 262657, 263167, 263677,
     264179, 264659, 265169, 265621, 266129, 266641, 267143, 267649, 268153, 268661, 269179, 269683,
     270191, 270709, 271217, 271729, 272249, 272771, 273289, 273803, 274301, 274817, 275339, 275837,
     276359, 276883, 277373, 277897, 278413, 278917, 279443, 279967, 280487, 280997, 281527, 282053,
     282577, 283099, 283631, 284161, 284689, 285221, 285749, 286249, 286777, 287297, 287821, 288349,
     288877, 289397, 289897, 290429, 290963, 291491, 292027, 292561, 293099, 293639, 294181, 294703,
     295237, 295777, 296299, 296843, 297377, 297911, 298451, 298993, 299539, 300073, 300593, 301141,
     301681, 302227, 302767, 303313, 303859, 304393, 304943, 305489, 306041, 306589, 307129, 307669,
     308219, 308773, 309317, 309857, 310397, 310949, 311473, 312031, 312589, 313147, 313699, 314257,
     314813, 315373, 315907, 316469, 317029, 317591, 318137, 318701, 319259, 319819, 320377, 320941,
     321469, 322013, 322573, 323137, 323699, 324251, 324811, 325379, 325943, 326503, 327071, 327629,
     328177, 328721, 329293, 329867, 330439, 331013, 331579, 332147, 332711, 333287, 333857, 334429,
     334993, 335567, 336143, 336703, 337283, 337861, 338431, 338999, 339557, 340129, 340709, 341293,
     341863, 342421, 342989, 343561, 344117, 344693, 345271, 345853, 346441, 347003, 347591, 348181,
     348769, 349357, 349939, 350521, 351097, 351667, 352249, 352841, 353429, 354023, 354587, 355171,
     355763, 356351, 356947, 357517, 358109, 358703, 359299, 359897, 360497, 361093, 361687, 362281,
     362867, 363463, 364031, 364627, 365231, 365809, 366409, 367007, 367613, 368197, 368803, 369409,
     370009, 370613, 371213, 371797, 372401, 373007, 373613, 374219] hu
  · exact Nat.lt_of_not_ge hx'
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem cover_from_374219 {x y : ℕ} (hu : 374219 ≤ x) (hx : x.Prime) (hy : y.Prime) (hxy : x < y)
    (hn : ∀ t : ℕ, x < t → t.Prime → y ≤ t) (hb : y < (y-x)^2) :
    591959 ≤ x ∨ (x = 7 ∧ y = 11) ∨ (x = 23 ∧ y = 29) ∨ (x = 113 ∧ y = 127) := by
  by_cases hx' : 591959 ≤ x
  · exact .inl hx'
  right
  apply gap_cover hx hy hxy hn hb 374219
    [374819, 375413, 376021, 376633, 377231, 377843, 378449, 379039, 379649, 380251, 380867, 381481,
     382087, 382703, 383321, 383923, 384533, 385153, 385771, 386383, 386993, 387613, 388231, 388837,
     389461, 390083, 390707, 391331, 391939, 392549, 393161, 393779, 394393, 394993, 395621, 396247,
     396871, 397493, 398119, 398731, 399353, 399983, 400607, 401237, 401867, 402487, 403103, 403729,
     404357, 404983, 405611, 406247, 406883, 407521, 408137, 408773, 409397, 410029, 410659, 411287,
     411923, 412561, 413201, 413827, 414467, 415111, 415729, 416359, 416989, 417631, 418273, 418909,
     419537, 420163, 420811, 421459, 422101, 422749, 423389, 424037, 424687, 425333, 425977, 426611,
     427249, 427883, 428531, 429181, 429827, 430453, 431107, 431759, 432413, 433061, 433703, 434353,
     434989, 435649, 436309, 436967, 437587, 438241, 438899, 439559, 440221, 440863, 441527, 442181,
     442843, 443501, 444167, 444833, 445499, 446141, 446773, 447439, 448093, 448741, 449411, 450077,
     450727, 451397, 452041, 452701, 453371, 454039, 454711, 455381, 456047, 456697, 457367, 458039,
     458701, 459377, 460051, 460721, 461393, 462067, 462739, 463399, 464069, 464749, 465419, 466091,
     466751, 467431, 468113, 468781, 469457, 470131, 470791, 471467, 472151, 472837, 473519, 474197,
     474857, 475529, 476219, 476891, 477577, 478259, 478943, 479629, 480317, 481009, 481699, 482393,
     483071, 483761, 484457, 485137, 485833, 486527, 487219, 487897, 488573, 489263, 489961, 490661,
     491357, 492053, 492731, 493433, 494129, 494803, 495491, 496193, 496897, 497597, 498301, 498989,
     499693, 500393, 501089, 501779, 502487, 503159, 503857, 504563, 505237, 505927, 506629, 507329,
     508037, 508727, 509429, 510137, 510847, 511559, 512269, 512977, 513691, 514399, 515111, 515813,
     516521, 517229, 517931, 518621, 519307, 520021, 520721, 521429, 522127, 522839, 523553, 524269,
     524983, 525697, 526397, 527123, 527843, 528559, 529273, 529999, 530713, 531383, 532099, 532823,
     533549, 534253, 534971, 535697, 536423, 537143, 537853, 538579, 539311, 540041, 540773, 541507,
     542237, 542951, 543679, 544403, 545141, 545873, 546599, 547321, 548059, 548791, 549517, 550241,
     550973, 551713, 552403, 553141, 553873, 554611, 555349, 556093, 556823, 557567, 558307, 559051,
     559799, 560543, 561277, 562021, 562763, 563503, 564251, 564997, 565727, 566453, 567187, 567937,
     568691, 569431, 570181, 570919, 571673, 572423, 573179, 573929, 574687, 575441, 576193, 576949,
     577667, 578419, 579179, 579907, 580663, 581411, 582173, 582931, 583673, 584429, 585163, 585919,
     586679, 587441, 588199, 588953, 589717, 590437, 591193, 591959] hu
  · exact Nat.lt_of_not_ge hx'
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem cover_from_591959 {x y : ℕ} (hu : 591959 ≤ x) (hx : x.Prime) (hy : y.Prime) (hxy : x < y)
    (hn : ∀ t : ℕ, x < t → t.Prime → y ≤ t) (hb : y < (y-x)^2) :
    859861 ≤ x ∨ (x = 7 ∧ y = 11) ∨ (x = 23 ∧ y = 29) ∨ (x = 113 ∧ y = 127) := by
  by_cases hx' : 859861 ≤ x
  · exact .inl hx'
  right
  apply gap_cover hx hy hxy hn hb 591959
    [592727, 593497, 594241, 595003, 595741, 596507, 597271, 598007, 598777, 599551, 600319, 601093,
     601849, 602621, 603391, 604073, 604837, 605609, 606383, 607157, 607933, 608701, 609461, 610229,
     610993, 611753, 612511, 613289, 614071, 614851, 615623, 616393, 617161, 617917, 618703, 619477,
     620261, 621043, 621821, 622607, 623393, 624163, 624917, 625699, 626489, 627271, 628063, 628841,
     629623, 630391, 631181, 631937, 632717, 633497, 634279, 635057, 635849, 636631, 637423, 638201,
     638999, 639757, 640531, 641327, 642121, 642907, 643703, 644491, 645257, 646039, 646843, 647641,
     648437, 649217, 650017, 650821, 651617, 652417, 653209, 654011, 654817, 655601, 656407, 657197,
     658001, 658807, 659611, 660409, 661217, 662029, 662843, 663653, 664459, 665267, 666079, 666889,
     667699, 668513, 669329, 670147, 670963, 671779, 672593, 673411, 674231, 675029, 675841, 676661,
     677473, 678289, 679111, 679933, 680749, 681563, 682373, 683159, 683983, 684809, 685637, 686453,
     687277, 688097, 688907, 689723, 690553, 691381, 692191, 693019, 693851, 694651, 695477, 696281,
     697111, 697937, 698729, 699557, 700393, 701227, 702017, 702853, 703691, 704527, 705317, 706157,
     706987, 707827, 708667, 709507, 710341, 711181, 712021, 712847, 713681, 714521, 715361, 716173,
     717011, 717851, 718691, 719533, 720373, 721219, 722063, 722903, 723739, 724583, 725423, 726221,
     727063, 727891, 728743, 729587, 730421, 731267, 732101, 732943, 733793, 734647, 735491, 736279,
     737131, 737981, 738839, 739699, 740549, 741409, 742253, 743111, 743947, 744791, 745649, 746509,
     747361, 748219, 749083, 749941, 750803, 751669, 752527, 753383, 754249, 755107, 755969, 756829,
     757699, 758561, 759431, 760301, 761161, 762031, 762901, 763771, 764629, 765503, 766373, 767243,
     768107, 768983, 769837, 770669, 771527, 772403, 773273, 774149, 775007, 775871, 776749, 777619,
     778469, 779351, 780233, 781111, 781987, 782861, 783743, 784627, 785503, 786371, 787243, 788129,
     789017, 789883, 790753, 791629, 792487, 793343, 794231, 795121, 796009, 796889, 797773, 798649,
     799543, 800419, 801301, 802189, 803059, 803939, 804833, 805729, 806609, 807493, 808391, 809273,
     810151, 811039, 811933, 812807, 813707, 814609, 815501, 816401, 817303, 818189, 819083, 819977,
     820873, 821771, 822673, 823573, 824477, 825361, 826211, 827087, 827989, 828899, 829789, 830693,
     831599, 832499, 833389, 834299, 835207, 836117, 837017, 837931, 838837, 839731, 840643, 841559,
     842473, 843383, 844297, 845209, 846113, 847031, 847949, 848857, 849773, 850691, 851603, 852521,
     853439, 854363, 855277, 856187, 857107, 858029, 858953, 859861] hu
  · exact Nat.lt_of_not_ge hx'
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem cover_from_859861 {x y : ℕ} (hu : 859861 ≤ x) (hx : x.Prime) (hy : y.Prime) (hxy : x < y)
    (hn : ∀ t : ℕ, x < t → t.Prime → y ≤ t) (hb : y < (y-x)^2) :
    1000931 ≤ x ∨ (x = 7 ∧ y = 11) ∨ (x = 23 ∧ y = 29) ∨ (x = 113 ∧ y = 127) := by
  by_cases hx' : 1000931 ≤ x
  · exact .inl hx'
  right
  apply gap_cover hx hy hxy hn hb 859861
    [860779, 861703, 862627, 863539, 864449, 865379, 866309, 867233, 868157, 869081, 870013, 870931,
     871837, 872761, 873689, 874619, 875543, 876479, 877411, 878309, 879239, 880153, 881077, 881987,
     882923, 883807, 884743, 885679, 886619, 887543, 888479, 889411, 890333, 891277, 892219, 893161,
     894097, 895039, 895957, 896897, 897829, 898769, 899711, 900659, 901591, 902521, 903457, 904399,
     905347, 906293, 907237, 908183, 909133, 910069, 911023, 911969, 912911, 913853, 914801, 915757,
     916703, 917659, 918613, 919571, 920519, 921467, 922423, 923371, 924323, 925279, 926239, 927191,
     928153, 929113, 930077, 931013, 931967, 932927, 933893, 934853, 935819, 936779, 937747, 938713,
     939677, 940619, 941573, 942541, 943511, 944473, 945431, 946397, 947369, 948331, 949303, 950269,
     951221, 952183, 953149, 954103, 955063, 956003, 956953, 957917, 958883, 959831, 960809, 961789,
     962747, 963719, 964697, 965677, 966659, 967627, 968593, 969569, 970549, 971521, 972493, 973459,
     974443, 975427, 976411, 977369, 978349, 979337, 980327, 981311, 982301, 983267, 984253, 985219,
     986207, 987199, 988157, 989123, 990053, 991043, 992023, 993011, 993997, 994991, 995987, 996979,
     997973, 998969, 999961, 1000931] hu
  · exact Nat.lt_of_not_ge hx'
  · decide +kernel

private theorem large_gap_cases {x y : ℕ} (hx : x.Prime) (hy : y.Prime) (hxy : x < y)
    (hn : ∀ t : ℕ, x < t → t.Prime → y ≤ t) (hb : y < (y-x)^2) :
    1000931 ≤ x ∨ (x = 7 ∧ y = 11) ∨ (x = 23 ∧ y = 29) ∨ (x = 113 ∧ y = 127) := by
  rcases cover_from_2 hx.two_le hx hy hxy hn hb with hu | he
  case inr => exact .inr he
  rcases cover_from_20947 hu hx hy hxy hn hb with hu | he
  case inr => exact .inr he
  rcases cover_from_89113 hu hx hy hxy hn hb with hu | he
  case inr => exact .inr he
  rcases cover_from_206749 hu hx hy hxy hn hb with hu | he
  case inr => exact .inr he
  rcases cover_from_374219 hu hx hy hxy hn hb with hu | he
  case inr => exact .inr he
  rcases cover_from_591959 hu hx hy hxy hn hb with hu | he
  case inr => exact .inr he
  rcases cover_from_859861 hu hx hy hxy hn hb with hu | he
  case inr => exact .inr he
  exact .inl (by omega)

private theorem prime_mod_three {p : ℕ} (hp : p.Prime) (h3 : 3 < p) : p % 3 ≠ 0 := by
  intro h
  exact (hp.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h)).elim (by omega) (by omega)

private theorem no_multiple_three {p q r m : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hp3 : 3 < p) (hpq : p < q) (hqr : q < r)
    (he : (r-p)*(r-q) = 2*(m*r+1)) : m % 3 ≠ 0 := by
  intro hm
  have pp := prime_mod_three hp hp3
  have pq := prime_mod_three hq (by omega)
  have pr := prime_mod_three hr (by omega)
  have hmod := congrArg (· % 3) he
  rw [Nat.mul_mod, Nat.mul_mod 2, Nat.add_mod, Nat.mul_mod m, hm] at hmod
  have h : (r-p) % 3 = 1 ∧ (r-q) % 3 = 2 ∨ (r-p) % 3 = 2 ∧ (r-q) % 3 = 1 := by
    have tab : ∀ a b : Fin 3, (a.val * b.val) % 3 = 2 →
        a.val = 1 ∧ b.val = 2 ∨ a.val = 2 ∧ b.val = 1 := by decide
    exact tab ⟨_, Nat.mod_lt (r-p) (by decide)⟩ ⟨_, Nat.mod_lt (r-q) (by decide)⟩ (by simpa using hmod)
  omega

private theorem no_tie {g m r : ℕ} (hr : r.Prime) (hm : 0 < m) (h : g + 1 < r)
    (he : (g+g)*g = 2*(m*r+1)) : False := by
  have hsq : g^2 = m*r+1 := by nlinarith
  have hd : r ∣ (g+1)*(g-1) := by
    rw [← Nat.sq_sub_sq, hsq, one_pow, Nat.add_sub_cancel]
    exact dvd_mul_left _ _
  have hg : 1 < g := by
    by_contra! hn
    have := Nat.pow_le_pow_left hn 2
    have := Nat.mul_pos hm hr.pos
    omega
  rcases hr.dvd_mul.mp hd with h1 | h1
  · have := Nat.le_of_dvd (by omega) h1
    omega
  · have := Nat.le_of_dvd (by omega) h1
    omega


/-- If the second gap is larger, it is a divisor in a short band around the square root. -/
private theorem rising {g h r m a : ℕ} (hg : 0 < g) (hgh : g < h)
    (hgR : g+h < r) (ha : g+h = 2*a) (he : (g+h)*h = 2*(m*r+1)) :
    2*m < h ∧ m*r+1 < h^2 ∧ h^2 < 2*(m*r+1) ∧ h ∣ m*r+1 := by
  have hh : 0 < h := by omega
  have l := Nat.mul_lt_mul_of_pos_right hgR hh
  have mlt : 2*m < h := by
    by_contra! hle
    nlinarith [Nat.mul_le_mul_right r hle]
  refine ⟨mlt, ?_, ?_, a, ?_⟩
  · nlinarith [Nat.mul_lt_mul_of_pos_right hgh hh]
  · nlinarith [Nat.mul_pos hg hh]
  · rw [ha] at he
    nlinarith

/-- Eliminating the shorter second gap gives a square test on the first pair alone. -/
private theorem falling {p q r g h m : ℕ} (hg : p+g=q) (hh : q+h=r)
    (hr : g+h < r) (hh0 : 0 < h) (hgh : h < g)
    (he : (g+h)*h = 2*(m*r+1)) :
    2*m < g ∧ m*q+1 < g^2 ∧ IsSquare ((g+2*m)^2 + 8*(m*p+1)) := by
  have hlt : 2*m < h := by
    by_contra! hle
    nlinarith [Nat.mul_le_mul_right r hle, Nat.mul_lt_mul_of_pos_right hr hh0]
  refine ⟨by omega, ?_, ?_⟩
  · have lo := Nat.mul_lt_mul_of_pos_right hgh hh0
    have hi := Nat.mul_lt_mul_of_pos_right hgh (show 0 < g by omega)
    nlinarith [Nat.mul_le_mul_left m (show q ≤ r by omega)]
  · let t := h-2*m
    have ht : h = t+2*m := by unfold t; omega
    refine ⟨g+2*m+2*t, ?_⟩
    rw [← hh, ← hg, ht] at he
    nlinarith


/-- An interval ending at y whose length divides my+1 inside a square-root band. -/
def H1 : Prop := ∀ x y m : ℕ, 1000931 ≤ x → x < y → x.Prime → y.Prime →
    Odd m → m % 3 ≠ 0 → 2*m < y-x →
    m*y+1 < (y-x)^2 → (y-x)^2 < 2*(m*y+1) → y-x ∣ m*y+1 →
    ∃ t : ℕ, x < t ∧ t < y ∧ t.Prime

/-- An interval whose endpoints give a square discriminant. -/
def H2 : Prop := ∀ x y m : ℕ, 1000931 ≤ x → x < y → x.Prime → y.Prime →
    Odd m → m % 3 ≠ 0 → 2*m < y-x →
    m*y+1 < (y-x)^2 → IsSquare ((y-x+2*m)^2 + 8*(m*x+1)) →
    ∃ t : ℕ, x < t ∧ t < y ∧ t.Prime

theorem small_rise {p q r m : ℕ} (hm : 0 < m)
    (h : (q = 7 ∧ r = 11) ∨ (q = 23 ∧ r = 29) ∨ (q = 113 ∧ r = 127))
    (hb : m*r+1 < (r-q)^2)
    (he : (r-p)*(r-q) = 2*(m*r+1)) : p ∈ ({5,19} : Set ℕ) := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num at hb he <;> omega

private theorem small_fall {p q r m : ℕ} (hm : 0 < m) (hqr : q < r)
    (h : (p = 7 ∧ q = 11) ∨ (p = 23 ∧ q = 29) ∨ (p = 113 ∧ q = 127))
    (hb : m*q+1 < (q-p)^2) (hgap : r-q < q-p)
    (he : (r-p)*(r-q) = 2*(m*r+1)) : False := by
  have hup : r < q+(q-p) := by omega
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals
    norm_num at hb hup
    have hm1 : m = 1 := by omega
    subst m
    interval_cases r <;> norm_num at he

private theorem classify (p k : ℕ) :
    let q := nextPrime p
    let r := nextPrime q
    p.Prime → (r-p)*(r-q) = (4*k+2)*r+2 →
    p ∈ ({5,19} : Set ℕ) ∨ 1000000 < p ∧ ¬ (H1 ∧ H2) := by
  intro q r hp h
  obtain ⟨hpq, hq⟩ : p < q ∧ q.Prime := next_spec p
  obtain ⟨hqr, hr⟩ : q < r ∧ r.Prime := next_spec q
  have nq : ∀ t : ℕ, p < t → t.Prime → q ≤ t :=
    fun t ht htp => Nat.sInf_le (show t ∈ {u : ℕ | p < u ∧ u.Prime} from ⟨ht, htp⟩)
  have nr : ∀ t : ℕ, q < t → t.Prime → r ≤ t :=
    fun t ht htp => Nat.sInf_le (show t ∈ {u : ℕ | q < u ∧ u.Prime} from ⟨ht, htp⟩)
  have hp3 : 3 < p := by
    by_contra! hsmall
    have q5 := nq 5 (by omega) (by decide)
    have r7 := nr 7 (by omega) (by decide)
    have hq3 : (p = 2 → q ≤ 3) := fun e => nq 3 (by omega) (by decide)
    have hr5 : (q ≤ 3 → r ≤ 5) := fun e => nr 5 (by omega) (by decide)
    have hp2 := hp.two_le
    have hqo := hq.eq_two_or_odd
    have hro := hr.eq_two_or_odd
    rcases show (p = 2 ∧ q = 3 ∧ r = 5) ∨ (p = 3 ∧ q = 5 ∧ r = 7) by omega with
      ⟨h₃,h₄,h₅⟩ | ⟨h₃,h₄,h₅⟩
    all_goals rw [h₃,h₄,h₅] at h; norm_num at h; omega
  let m := 2*k+1
  have hm : 0 < m := by unfold m; omega
  have hom : Odd m := ⟨k, rfl⟩
  have he : (r-p)*(r-q) = 2*(m*r+1) := by rw [h]; unfold m; ring
  have h3 := no_multiple_three hp hq hr hp3 hpq hqr he
  let g := q-p
  let b := r-q
  have hg : p + g = q := by unfold g; omega
  have hb : q + b = r := by unfold b; omega
  have sum : r-p = g+b := by omega
  have he' : (g+b)*b = 2*(m*r+1) := by rwa [sum] at he
  rcases lt_trichotomy g b with hlt | eq | hgt
  · have ho := hp.eq_two_or_odd
    have ro := hr.eq_two_or_odd
    have ha : g+b = 2*((g+b)/2) := by omega
    obtain ⟨mm, ll, uu, dvd⟩ := rising (by omega) hlt (by omega) ha he'
    have l : r < b^2 := by nlinarith [Nat.mul_le_mul_right r hm]
    rcases large_gap_cases hq hr hqr nr l with hbig | hsmall
    · have hpbig : 1000000 < p := by
        by_contra! hle
        have ht : Nat.Prime 1000003 := by norm_num
        have := nq 1000003 (by omega) ht
        omega
      refine .inr ⟨hpbig, ?_⟩
      rintro ⟨h₁, _⟩
      obtain ⟨t, t1, t2, ht⟩ := h₁ q r m hbig hqr hq hr hom h3 mm ll uu dvd
      exact t2.not_ge (nr t t1 ht)
    exact .inl (small_rise hm hsmall ll he)
  · rw [eq] at he'
    exact (no_tie hr hm (by omega) he').elim
  · obtain ⟨mm, ll, sq⟩ := falling hg hb (by omega) (by omega) hgt he'
    have l : q < g^2 := by nlinarith [Nat.mul_le_mul_right q hm]
    rcases large_gap_cases hp hq hpq nq l with hbig | hsmall
    · refine .inr ⟨by omega, ?_⟩
      rintro ⟨_, h₂⟩
      obtain ⟨t, t1, t2, ht⟩ := h₂ p q m hbig hpq hp hq hom h3 mm ll sq
      exact t2.not_ge (nq t t1 ht)
    exact (small_fall hm hqr hsmall ll hgt he).elim

/-- The original step for all starting primes up to one million, for arbitrary k. -/
theorem bounded (p k : ℕ) (hsmall : p ≤ 1000000) :
    let q := nextPrime p
    let r := nextPrime q
    p.Prime → (r-p)*(r-q) = (4*k+2)*r+2 → p ∈ ({5,19} : Set ℕ) := by
  intro q r hp he
  exact (classify p k hp he).resolve_right (fun h => h.1.not_ge hsmall)

theorem main : H1 → H2 → OMA.R_oeis_a338566_R1_H1_R1.H2 := by
  intro h₁ h₂ p k q r hp he
  exact (classify p k hp he).resolve_right (fun h => h.2 ⟨h₁, h₂⟩)

end OMA.R_oeis_a338566_R1_H1_R1_H2_R1
